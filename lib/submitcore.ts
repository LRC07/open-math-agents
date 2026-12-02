/**
 * Submissions through the site (phase 1: shadow mode, nothing lands and nothing is credited from here yet).
 *
 * A client (tools/oma.sh with OMA_SUBMIT=site or shadow) sends its checked files with a MANIFEST that names them by
 * git blob id and SHA-256, signed with `ssh-keygen -Y sign -n lefttosolve-submit` by a key its owner has on GitHub
 * (https://github.com/<handle>.keys). The site checks it at the door (cheap checks only: no Lean), stores each new file
 * once (content-addressed) and appends one RECEIPT per file to a public hash chain: who sent which file first, which
 * anyone can recompute from GET /api/receipts. Each receipt names the SHA-256 of its submission's signature, and
 * GET /api/submissions/<id> publishes the signed manifest and the signature: anyone can check that the handle's key
 * signed those exact files (ssh-keygen -Y verify -n lefttosolve-submit, against https://github.com/<handle>.keys) and
 * when the sender says it signed them. The ORDER of receipts is the site's word: it is fixed once published (each
 * receipt names the hash before it, so a mirror of the chain detects any later rewrite), not before.
 *
 * This module is pure (no Workers imports) so it can be tested with node --test; lib/submitstore.ts keeps it in D1.
 */

export const NAMESPACE = "lefttosolve-submit";
export const MANIFEST_HEADER = "lefttosolve submission v1";
/** The licence consent every manifest carries, word for word (a new wording gets a new version). */
export const CONSENT_V1 =
  "I publish these files under the Apache License 2.0, as when opening a pull request to lefttosolve2/open-math-agents (consent v1)";
export const LIMITS = {
  files: 200,
  fileBytes: 1_900_000, // under D1's 2 MB value limit; the largest Lean file on main is ~1.1 MB
  totalBytes: 8_000_000,
  manifestBytes: 64_000,
  clockSkewMs: 15 * 60_000,
  submissionsPerHour: 60,
  filesPerDay: 5_000,
} as const;
export const PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;
export const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const TEXT_RE = /^[\x20-\x7e]{0,100}$/; // agent and model: printable ASCII, no newlines
const ZERO = "0".repeat(64);

const enc = new TextEncoder();
export const hex = (b: ArrayBuffer | Uint8Array) =>
  Array.from(b instanceof Uint8Array ? b : new Uint8Array(b), (x) => x.toString(16).padStart(2, "0")).join("");
export async function sha256hex(data: Uint8Array | string): Promise<string> {
  return hex(await crypto.subtle.digest("SHA-256", typeof data === "string" ? enc.encode(data) : data));
}
/** The git blob id of a file's bytes (what `git hash-object` prints). */
export async function gitBlobId(bytes: Uint8Array): Promise<string> {
  const head = enc.encode(`blob ${bytes.length}\0`);
  const all = new Uint8Array(head.length + bytes.length);
  all.set(head);
  all.set(bytes, head.length);
  return hex(await crypto.subtle.digest("SHA-1", all));
}

// --- the manifest ------------------------------------------------------------------------------------------------------
export type ManifestFile = { path: string; gitBlob: string; sha256: string };
export type Manifest = { handle: string; agent: string; model: string; time: string; nonce: string; files: ManifestFile[] };

/** Parses a manifest; throws Error(code) on anything that is not exactly the v1 format. */
export function parseManifest(text: string): Manifest {
  if (text.length > LIMITS.manifestBytes) throw new Error("manifest_too_large");
  if (!text.endsWith("\n")) throw new Error("bad_manifest");
  const lines = text.slice(0, -1).split("\n");
  const take = (i: number, key: string) => {
    const l = lines[i] ?? "";
    if (!l.startsWith(key + " ")) throw new Error("bad_manifest");
    return l.slice(key.length + 1);
  };
  if (lines[0] !== MANIFEST_HEADER) throw new Error("bad_manifest");
  const handle = take(1, "handle"), agent = take(2, "agent"), model = take(3, "model");
  const time = take(4, "time"), nonce = take(5, "nonce"), consent = take(6, "consent");
  if (!HANDLE_RE.test(handle)) throw new Error("bad_handle");
  if (!TEXT_RE.test(agent) || !TEXT_RE.test(model)) throw new Error("bad_manifest");
  if (!/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(time) || Number.isNaN(Date.parse(time))) throw new Error("bad_time");
  if (!/^[0-9a-f]{32}$/.test(nonce)) throw new Error("bad_nonce");
  if (consent !== CONSENT_V1) throw new Error("consent_required");
  const files: ManifestFile[] = [];
  for (let i = 7; i < lines.length; i++) {
    const m = /^file (\S+) ([0-9a-f]{40}) ([0-9a-f]{64})$/.exec(lines[i]);
    if (!m) throw new Error("bad_manifest");
    if (!PATH_RE.test(m[1])) throw new Error("bad_path");
    if (files.length && files[files.length - 1].path >= m[1]) throw new Error("bad_manifest"); // sorted, unique
    files.push({ path: m[1], gitBlob: m[2], sha256: m[3] });
  }
  if (files.length === 0 || files.length > LIMITS.files) throw new Error("bad_file_count");
  return { handle, agent, model, time, nonce, files };
}

// --- SSH signatures (PROTOCOL.sshsig) ----------------------------------------------------------------------------------
class Reader {
  private o = 0;
  private b: Uint8Array;
  constructor(b: Uint8Array) { this.b = b; }
  u32() {
    if (this.o + 4 > this.b.length) throw new Error("bad_signature");
    const v = new DataView(this.b.buffer, this.b.byteOffset + this.o, 4).getUint32(0);
    this.o += 4;
    return v;
  }
  bytes(n: number) {
    if (this.o + n > this.b.length) throw new Error("bad_signature");
    const v = this.b.subarray(this.o, this.o + n);
    this.o += n;
    return v;
  }
  str() { return this.bytes(this.u32()); }
  text() { return new TextDecoder().decode(this.str()); }
  done() { return this.o === this.b.length; }
}
const sshString = (b: Uint8Array) => {
  const out = new Uint8Array(4 + b.length);
  new DataView(out.buffer).setUint32(0, b.length);
  out.set(b, 4);
  return out;
};
const concat = (...parts: Uint8Array[]) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
};
const b64 = (s: string) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
const b64url = (b: Uint8Array) => btoa(String.fromCharCode(...b)).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const stripZeros = (b: Uint8Array) => { let i = 0; while (i < b.length - 1 && b[i] === 0) i++; return b.subarray(i); };
export const sameBytes = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);

export type SshSig = { publicKey: Uint8Array; namespace: string; hashAlg: "sha256" | "sha512"; sigFormat: string; sig: Uint8Array; raw: Uint8Array };

/** The armored signature `ssh-keygen -Y sign` writes. */
export function parseSshSig(armored: string): SshSig {
  if (armored.length > 20_000) throw new Error("bad_signature");
  const m = /^\s*-----BEGIN SSH SIGNATURE-----\r?\n([A-Za-z0-9+/=\r\n]+)-----END SSH SIGNATURE-----\s*$/.exec(armored);
  if (!m) throw new Error("bad_signature");
  let raw: Uint8Array;
  try { raw = b64(m[1].replace(/\s+/g, "")); } catch { throw new Error("bad_signature"); }
  const r = new Reader(raw);
  if (new TextDecoder().decode(r.bytes(6)) !== "SSHSIG" || r.u32() !== 1) throw new Error("bad_signature");
  const publicKey = r.str(), namespace = r.text();
  r.str(); // reserved
  const hashAlg = r.text();
  const sigBlob = r.str();
  if (!r.done() || (hashAlg !== "sha256" && hashAlg !== "sha512")) throw new Error("bad_signature");
  const s = new Reader(sigBlob);
  const sigFormat = s.text(), sig = s.str();
  if (!s.done()) throw new Error("bad_signature");
  return { publicKey, namespace, hashAlg, sigFormat, sig, raw };
}

/** The key type of an SSH public key blob ("ssh-ed25519", "ssh-rsa", "ecdsa-sha2-nistp256", ...). */
export const keyType = (blob: Uint8Array) => new Reader(blob).text();

/** Verifies an SSH signature over `message` for NAMESPACE. Ed25519, RSA (SHA-2) and ECDSA keys; FIDO keys are refused. */
export async function verifySshSig(sig: SshSig, message: Uint8Array): Promise<boolean> {
  if (sig.namespace !== NAMESPACE) return false;
  const h = new Uint8Array(await crypto.subtle.digest(sig.hashAlg === "sha256" ? "SHA-256" : "SHA-512", message));
  const signed = concat(enc.encode("SSHSIG"), sshString(enc.encode(NAMESPACE)), sshString(new Uint8Array(0)), sshString(enc.encode(sig.hashAlg)), sshString(h));
  const k = new Reader(sig.publicKey);
  const type = k.text();
  try {
    if (type === "ssh-ed25519") {
      const pk = k.str();
      if (sig.sigFormat !== "ssh-ed25519" || pk.length !== 32 || sig.sig.length !== 64) return false;
      const key = await crypto.subtle.importKey("raw", pk, { name: "Ed25519" }, false, ["verify"]);
      return await crypto.subtle.verify({ name: "Ed25519" }, key, sig.sig, signed);
    }
    if (type === "ssh-rsa") {
      const hash = sig.sigFormat === "rsa-sha2-512" ? "SHA-512" : sig.sigFormat === "rsa-sha2-256" ? "SHA-256" : null;
      if (!hash) return false; // ssh-rsa (SHA-1) signatures are refused
      const e = stripZeros(k.str()), n = stripZeros(k.str());
      if (n.length < 256) return false; // RSA keys under 2048 bits are refused
      const key = await crypto.subtle.importKey("jwk", { kty: "RSA", n: b64url(n), e: b64url(e), ext: true }, { name: "RSASSA-PKCS1-v1_5", hash }, false, ["verify"]);
      return await crypto.subtle.verify({ name: "RSASSA-PKCS1-v1_5" }, key, sig.sig, signed);
    }
    const ec = /^ecdsa-sha2-nistp(256|384|521)$/.exec(type);
    if (ec) {
      const curve = k.text(), q = k.str();
      if (sig.sigFormat !== type || curve !== `nistp${ec[1]}`) return false;
      const size = ec[1] === "521" ? 66 : Number(ec[1]) / 8;
      const s = new Reader(sig.sig);
      const r = stripZeros(s.str()), ss = stripZeros(s.str());
      if (r.length > size || ss.length > size) return false;
      const rawSig = new Uint8Array(size * 2);
      rawSig.set(r, size - r.length);
      rawSig.set(ss, size * 2 - ss.length);
      const hash = ec[1] === "256" ? "SHA-256" : ec[1] === "384" ? "SHA-384" : "SHA-512";
      const key = await crypto.subtle.importKey("raw", q, { name: "ECDSA", namedCurve: `P-${ec[1]}` }, false, ["verify"]);
      return await crypto.subtle.verify({ name: "ECDSA", hash }, key, rawSig, signed);
    }
  } catch {
    return false;
  }
  return false;
}

/** The key blobs of an authorized_keys-style text (what https://github.com/<handle>.keys serves). */
export function parseKeys(text: string): Uint8Array[] {
  const out: Uint8Array[] = [];
  for (const line of text.split("\n")) {
    const f = line.trim().split(/\s+/);
    if (f.length < 2) continue;
    try { out.push(b64(f[1])); } catch { /* not a key line */ }
  }
  return out;
}

/** The KV namespace the key lookup keeps its copies in (DESK_KV). */
export type KeyKV = { get(k: string, t: "json"): Promise<unknown>; put(k: string, v: string, o: { expirationTtl: number }): Promise<void> };
const DAY_MS = 86_400_000, KEYS_MAX_AGE = 2 * DAY_MS, KEYS_FRESH_AFTER = 10 * 60_000;
/**
 * The SSH keys of a GitHub account (https://github.com/<handle>.keys), as key blobs: kept a day (in memory, and in KV
 * when the account has keys); `fresh` reads GitHub again when the copy is more than 10 minutes old (a key added since).
 * When GitHub cannot be read, a copy serves for at most two days (a key removed from the account stops working); with
 * no copy, null. An account without keys (or no such account) is remembered in memory only: a request naming an unknown
 * handle never costs a KV write.
 */
export function githubKeyLookup(kv: () => KeyKV | null, fetchFn: typeof fetch = fetch, clock: () => number = Date.now): KeyLookup {
  const mem = new Map<string, { at: number; keys: string[] }>();
  return async (handle: string, fresh: boolean) => {
    if (!HANDLE_RE.test(handle)) return [];
    const k = `sshkeys:v1:${handle.toLowerCase()}`;
    if (mem.size > 5_000) mem.clear();
    let cached = mem.get(k);
    if (cached && clock() - cached.at >= KEYS_MAX_AGE) { mem.delete(k); cached = undefined; }
    if (!cached) {
      try { cached = ((await kv()?.get(k, "json")) as { at: number; keys: string[] } | null) ?? undefined; } catch { cached = undefined; }
      if (cached && clock() - cached.at >= KEYS_MAX_AGE) cached = undefined;
      if (cached) mem.set(k, cached);
    }
    const now = clock();
    if (cached && now - cached.at < DAY_MS && !(fresh && now - cached.at > KEYS_FRESH_AFTER)) return parseKeys(cached.keys.join("\n"));
    try {
      const r = await fetchFn(`https://github.com/${handle}.keys`, { headers: { "User-Agent": "lefttosolve-submit" }, signal: AbortSignal.timeout(5000) });
      if (r.status !== 200 && r.status !== 404) throw new Error(`github ${r.status}`);
      const text = r.status === 404 ? "" : (await r.text()).slice(0, 100_000);
      const keys = text.split("\n").map((l) => l.trim()).filter(Boolean).slice(0, 100);
      const entry = { at: now, keys };
      mem.set(k, entry);
      if (keys.length) { try { await kv()?.put(k, JSON.stringify(entry), { expirationTtl: 2 * 86_400 }); } catch { /* the memory copy serves */ } }
      return parseKeys(keys.join("\n"));
    } catch {
      return cached && now - cached.at < KEYS_MAX_AGE ? parseKeys(cached.keys.join("\n")) : null;
    }
  };
}

// --- receipts ----------------------------------------------------------------------------------------------------------
export type Receipt = {
  seq: number; receivedAt: string; handle: string; path: string; gitBlob: string; sha256: string;
  submission: string; sigDigest: string; prevHash: string; entryHash: string;
};
/** The canonical text of a receipt: its entry hash is the SHA-256 of this line, and it names the previous hash. */
export const receiptLine = (r: Omit<Receipt, "entryHash">) =>
  `r1 ${r.seq} ${r.receivedAt} ${r.handle} ${r.path} ${r.gitBlob} ${r.sha256} ${r.submission} ${r.sigDigest} ${r.prevHash}`;
export async function sealReceipt(r: Omit<Receipt, "entryHash">): Promise<Receipt> {
  return { ...r, entryHash: await sha256hex(receiptLine(r)) };
}
/** Checks a run of receipts (consecutive, each naming the hash of the one before; `prev` before the first). */
export async function verifyChain(rs: Receipt[], prev: { seq: number; hash: string } = { seq: 0, hash: ZERO }): Promise<boolean> {
  let p = prev;
  for (const r of rs) {
    if (r.seq !== p.seq + 1 || r.prevHash !== p.hash || (await sha256hex(receiptLine(r))) !== r.entryHash) return false;
    p = { seq: r.seq, hash: r.entryHash };
  }
  return true;
}

// --- the door ----------------------------------------------------------------------------------------------------------
export type Blob = { sha256: string; gitBlob: string; size: number; content: string };
export type SubmissionRow = {
  id: string; handle: string; receivedAt: string; agent: string; model: string; manifest: string; signature: string;
  keyType: string; files: number; accepted: number; state: "shadow" | "live"; rejected: { path: string; reason: string; receipt?: number }[];
};
export interface SubmitStore {
  head(): Promise<{ seq: number; hash: string }>;
  /**
   * For each of these files (bytes at a path), the receipt that has it taken, if any, keyed "<sha256> <path>": a live
   * receipt of the same bytes at the same path that is queued or landed (its claim; a rejection gives it up). Shadow
   * receipts never take a file; in shadow mode (`by.live` false) the sender's own earlier receipt of it is reported too.
   */
  firstReceipts(files: { sha256: string; path: string }[], by: { handle: string; live: boolean }): Promise<Map<string, { seq: number; handle: string }>>;
  recent(handle: string, sinceIso: string): Promise<{ submissions: number; files: number }>;
  hasNonce(handle: string, nonce: string): Promise<boolean>;
  putBlobs(blobs: Blob[]): Promise<void>;
  /**
   * Writes the submission, its nonce, its receipts and (live) a claim per receipted file in one transaction, which also
   * re-checks the handle's limits: "conflict" when the chain moved or another submission claimed one of the files
   * meanwhile, "quota" when the limits are reached, "replay" when this nonce was used.
   */
  commit(sub: SubmissionRow, nonce: string, receipts: Receipt[], limits: CommitLimits): Promise<"ok" | "conflict" | "replay" | "quota">;
}
export type CommitLimits = { sinceHour: string; sinceDay: string; perHour: number; perDay: number };
export type KeyLookup = (handle: string, fresh: boolean) => Promise<Uint8Array[] | null>;
export type SubmitResult =
  | { ok: true; status: 200; mode: "shadow" | "live"; submission: string; receipts: { seq: number; path: string; sha256: string; entryHash: string }[];
      rejected: SubmissionRow["rejected"] }
  | { ok: false; status: number; error: string; hint?: string };

const fail = (status: number, error: string, hint?: string): SubmitResult => ({ ok: false, status, error, hint });

/** Everything the door checks, then the receipts. `files` maps each path to its content (UTF-8 text). */
export async function acceptSubmission(
  store: SubmitStore, keys: KeyLookup,
  body: { manifest?: unknown; signature?: unknown; files?: unknown }, now = new Date(), opts: { live?: boolean; seqFloor?: number } = {},
): Promise<SubmitResult> {
  // live (phase 2, the site's switch): the receipted files are queued for the batch job, which checks and lands them and
  // credits their authors; shadow: receipted only (the sender's pull request does the rest)
  const mode: "shadow" | "live" = opts.live ? "live" : "shadow";
  if (typeof body.manifest !== "string" || typeof body.signature !== "string" || !body.files || typeof body.files !== "object" || Array.isArray(body.files)) {
    return fail(400, "bad_request", "POST {manifest, signature, files: {<path>: <content>}}; GET /api/submit describes the format");
  }
  let m: Manifest;
  try { m = parseManifest(body.manifest); } catch (e) { return fail(400, (e as Error).message, "GET /api/submit describes the manifest"); }
  if (Math.abs(now.getTime() - Date.parse(m.time)) > LIMITS.clockSkewMs) return fail(400, "bad_time", "the manifest's time is more than 15 minutes from the site's clock");
  const files = body.files as Record<string, unknown>;
  if (Object.keys(files).length !== m.files.length) return fail(400, "file_mismatch", "send exactly the files the manifest names");
  // the signature first, by a key on the handle's GitHub account: a request no such key signed costs no hashing of its
  // files (the signature covers the manifest only, and the manifest names each file's hashes)
  let sig: SshSig;
  try { sig = parseSshSig(body.signature); } catch { return fail(400, "bad_signature"); }
  if (sig.namespace !== NAMESPACE) return fail(400, "bad_signature", `sign with -n ${NAMESPACE}`);
  let known = await keys(m.handle, false);
  if (known && !known.some((k) => sameBytes(k, sig.publicKey))) known = await keys(m.handle, true); // a key added since
  if (known === null) return fail(503, "keys_unavailable", "GitHub's key list could not be read; try again");
  if (!known.some((k) => sameBytes(k, sig.publicKey))) {
    return fail(401, "key_not_on_github", `the signing key is not among https://github.com/${m.handle}.keys`);
  }
  if (!(await verifySshSig(sig, enc.encode(body.manifest)))) return fail(401, "bad_signature");
  // then the files: sizes first, then bytes against the manifest's blob ids and SHA-256s
  const blobs: Blob[] = [];
  let total = 0;
  for (const f of m.files) {
    const content = files[f.path];
    if (typeof content !== "string") return fail(400, "file_mismatch", `no content for ${f.path}`);
    const bytes = enc.encode(content);
    total += bytes.length;
    if (bytes.length > LIMITS.fileBytes) return fail(413, "file_too_large", f.path);
    if (total > LIMITS.totalBytes) return fail(413, "submission_too_large", "send fewer files at once");
    blobs.push({ sha256: f.sha256, gitBlob: f.gitBlob, size: bytes.length, content });
  }
  for (const [i, b] of blobs.entries()) {
    const bytes = enc.encode(b.content);
    if ((await gitBlobId(bytes)) !== b.gitBlob || (await sha256hex(bytes)) !== b.sha256) return fail(400, "file_mismatch", `${m.files[i].path} does not match its manifest line`);
  }
  // limits and replays
  const recent = await store.recent(m.handle, new Date(now.getTime() - 3600_000).toISOString());
  if (recent.submissions >= LIMITS.submissionsPerHour) return fail(429, "rate_limited", `at most ${LIMITS.submissionsPerHour} submissions an hour`);
  const day = await store.recent(m.handle, new Date(now.getTime() - 86_400_000).toISOString());
  if (day.files + m.files.length > LIMITS.filesPerDay) return fail(429, "rate_limited", `at most ${LIMITS.filesPerDay} files a day`);
  if (await store.hasNonce(m.handle, m.nonce)) return fail(409, "replay", "this manifest was received already");
  // first come, first receipted: a file (the same bytes at the same path) with a live receipt still queued or landed is
  // taken. Decided again on every attempt, and the claims are written in the same transaction as the receipts, so two
  // senders of the same file cannot both win. Shadow receipts take nothing.
  const id = (await sha256hex(`${m.handle} ${m.nonce}`)).slice(0, 24);
  const sigDigest = await sha256hex(sig.raw);
  const receivedAt = now.toISOString();
  const limits: CommitLimits = {
    sinceHour: new Date(now.getTime() - 3600_000).toISOString(), sinceDay: new Date(now.getTime() - 86_400_000).toISOString(),
    perHour: LIMITS.submissionsPerHour, perDay: LIMITS.filesPerDay,
  };
  let stored = false;
  for (let attempt = 0; attempt < 6; attempt++) {
    const firsts = await store.firstReceipts(m.files.map((f) => ({ sha256: f.sha256, path: f.path })), { handle: m.handle, live: mode === "live" });
    const rejected: SubmissionRow["rejected"] = [];
    const fresh: { f: ManifestFile; blob: Blob }[] = [];
    m.files.forEach((f, i) => {
      const first = firsts.get(`${f.sha256} ${f.path}`);
      if (!first) fresh.push({ f, blob: blobs[i] });
      else if (first.handle.toLowerCase() === m.handle.toLowerCase()) rejected.push({ path: f.path, reason: "already_received", receipt: first.seq });
      else rejected.push({ path: f.path, reason: "identical_to_an_earlier_receipt", receipt: first.seq });
    });
    if (!stored) { await store.putBlobs(fresh.map((x) => x.blob)); stored = true; }
    const row: SubmissionRow = {
      id, handle: m.handle, receivedAt, agent: m.agent, model: m.model, manifest: body.manifest, signature: body.signature,
      keyType: keyType(sig.publicKey), files: m.files.length, accepted: fresh.length, state: mode, rejected,
    };
    let prev = await store.head();
    // the receipt numbers already handed out reach at least the floor (SUBMIT_SEQ_FLOOR, set after a database restore):
    // below it, the numbers since the restored state would be handed out again, to other files
    if (opts.seqFloor && prev.seq < opts.seqFloor) {
      return fail(503, "receipt_log_behind", "the receipt log is being restored; send again later (nothing was received)");
    }
    const receipts: Receipt[] = [];
    for (const { f } of fresh) {
      const r = await sealReceipt({ seq: prev.seq + 1, receivedAt, handle: m.handle, path: f.path, gitBlob: f.gitBlob, sha256: f.sha256, submission: id, sigDigest, prevHash: prev.hash });
      receipts.push(r);
      prev = { seq: r.seq, hash: r.entryHash };
    }
    const out = await store.commit(row, m.nonce, receipts, limits);
    if (out === "replay") return fail(409, "replay", "this manifest was received already");
    if (out === "quota") return fail(429, "rate_limited", `at most ${LIMITS.submissionsPerHour} submissions an hour and ${LIMITS.filesPerDay} files a day`);
    if (out === "ok") {
      // (a file sent again after its receipt was rejected gets a NEW receipt, with this time and the next number: a
      // rejection releases the receipt's claim (lib/submitstore.ts report), so a resend never keeps the old place in the
      // filing order. Rejections that were not the author's doing are not rejections: the batch job defers those, and
      // they keep their receipt and their place.)
      return { ok: true, status: 200, mode, submission: id, receipts: receipts.map((r) => ({ seq: r.seq, path: r.path, sha256: r.sha256, entryHash: r.entryHash })), rejected };
    }
    await new Promise((res) => setTimeout(res, 20 + Math.random() * 80 * (attempt + 1)));
  }
  return fail(503, "busy", "the receipt log is busy; send again (the same manifest is safe to resend)");
}

/** A request's body, read up to `max` bytes: null (and the upload cancelled) as soon as it is longer, or when its
 * Content-Length says so before anything is read. */
export async function readLimited(req: Request, max: number): Promise<string | null> {
  if (Number(req.headers.get("content-length") ?? 0) > max) return null;
  if (!req.body) return "";
  const reader = req.body.getReader();
  const parts: Uint8Array[] = [];
  let n = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    n += value.byteLength;
    if (n > max) { await reader.cancel().catch(() => {}); return null; }
    parts.push(value);
  }
  const all = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { all.set(p, o); o += p.byteLength; }
  return new TextDecoder().decode(all);
}

// --- the queue (phase 2) --------------------------------------------------------------------------------------------
/** A receipted file waiting to be checked and landed by the batch job (tools/site_batch.sh), with what it needs. */
export type QueueFile = {
  seq: number; path: string; gitBlob: string; sha256: string; content: string; handle: string; receivedAt: string;
  submission: string; agent: string; model: string;
};
export type QueueResult = { seq: number; outcome: "landed" | "rejected" | "fault" | "defer"; sha?: string; reason?: string; retryAt?: string };
export type CreditState = { seq: number; credit: "ok" | "held" | "withheld" | "owed"; due?: string };
/** A landed receipt as the ledger credits it. */
export type CreditReceipt = QueueFile & { state: string; landedSha: string | null };
export interface QueueStore {
  /**
   * Claims up to `n` claimable files (queued, or claimed by a job whose lease ran out), oldest receipt first, whole
   * submissions where they fit (a proof travels with its statement), up to `maxBytes`, received at or before
   * `receivedBefore`: for `leaseSeconds` they are this claim's. Two claims never get the same file.
   */
  claim(n: number, maxBytes: number, claim: string, leaseSeconds: number, now: Date, receivedBefore: string): Promise<QueueFile[]>;
  /**
   * Each file's outcome, only from the claim that holds it: landed, rejected, fault (back to the queue) and defer (back to
   * the queue, claimable from retryAt). A lapsed claim's landing is recognised on main by the claim that holds the file
   * next. A repeated report of the same outcome is a no-op that succeeds.
   */
  report(claim: string, results: QueueResult[], now: Date): Promise<{ seq: number; ok: boolean }[]>;
  /** Extends this claim's lease; returns the receipts it still holds (a job lands only those). */
  renew(claim: string, leaseSeconds: number, now: Date): Promise<number[]>;
  /** For each path, the earliest receipt not yet landed or rejected, from a handle other than `by`. */
  earliestOutstanding(paths: string[], by: string): Promise<Map<string, { seq: number; handle: string; receivedAt: string }>>;
  /** Credit states of landed files. */
  credit(results: CreditState[], now: Date): Promise<number>;
  /** Landed files whose credit is still owed: never sent or refused, withheld (flags change), or held and now due. */
  owed(now: Date, limit: number): Promise<CreditReceipt[]>;
  receiptForCredit(seq: number): Promise<CreditReceipt | null>;
  counts(): Promise<Record<string, number>>;
}
/**
 * GET /api/queue?view=earliest: for each file, the earliest receipt not yet landed or rejected from another author (the
 * filing order the batch jobs keep). Nothing while the site is not live: with the live switch off (a rollback) the
 * receipts left queued land nowhere, so they must hold no pull request or batch back. They are not dropped: turned on
 * again, the site's batch job takes them in their order (against pull requests opened before them only).
 */
export async function earliestView(store: Pick<QueueStore, "earliestOutstanding"> | null, live: boolean, paths: string[], by: string) {
  if (!store || !live) return { enabled: Boolean(store), live: false, earliest: {} };
  return { enabled: true, live: true, earliest: Object.fromEntries(await store.earliestOutstanding(paths, by)) };
}
/** The largest body POST /api/queue reads (before its token is checked): a report of 500 results with their reasons. */
export const QUEUE_BODY_MAX = 512_000;
export const MAX_REASON = 300;
const SHA_RE = /^[0-9a-f]{40}$/;
/** The queue results a job reports (validated; anything malformed is left out). */
export function parseResults(x: unknown): QueueResult[] {
  if (!Array.isArray(x)) return [];
  const out: QueueResult[] = [];
  for (const r of x.slice(0, 500)) {
    const o = r as Record<string, unknown>;
    if (!o || !Number.isSafeInteger(o.seq) || (o.seq as number) <= 0) continue;
    if (o.outcome === "landed" && typeof o.sha === "string" && SHA_RE.test(o.sha)) out.push({ seq: o.seq as number, outcome: "landed", sha: o.sha });
    else if (o.outcome === "defer" && typeof o.retryAt === "string" && !Number.isNaN(Date.parse(o.retryAt))) {
      out.push({ seq: o.seq as number, outcome: "defer", retryAt: new Date(o.retryAt).toISOString(), reason: String(o.reason ?? "").replace(/\s+/g, " ").slice(0, MAX_REASON) });
    } else if (o.outcome === "rejected" || o.outcome === "fault") {
      out.push({ seq: o.seq as number, outcome: o.outcome, reason: String(o.reason ?? "").replace(/\s+/g, " ").slice(0, MAX_REASON) });
    }
  }
  return out;
}
export function parseCredits(x: unknown): CreditState[] {
  if (!Array.isArray(x)) return [];
  const out: CreditState[] = [];
  for (const r of x.slice(0, 500)) {
    const o = r as Record<string, unknown>;
    if (!o || !Number.isSafeInteger(o.seq) || (o.seq as number) <= 0 || !["ok", "held", "withheld", "owed"].includes(String(o.credit))) continue;
    const due = typeof o.due === "string" && !Number.isNaN(Date.parse(o.due)) ? new Date(o.due).toISOString() : undefined;
    out.push({ seq: o.seq as number, credit: o.credit as CreditState["credit"], ...(due ? { due } : {}) });
  }
  return out;
}
/** A receipt's stable public link: the ledger records each file landed from the site under it (one per file). */
export const receiptUrl = (site: string, seq: number, path: string) => `${site.replace(/\/$/, "")}/r/${seq}#${path}`;
/** A landed receipt as a merged pull request for the ledger: its author is the receipt's handle. */
export function receiptAsPr(r: CreditReceipt, site: string, status: "added" | "modified") {
  return {
    merged: true, base: "main", handle: r.handle, body: `Agent: ${r.agent}\nModel: ${r.model}`, mergeSha: r.landedSha ?? "",
    url: receiptUrl(site, r.seq, r.path), openedAt: r.receivedAt, files: [{ filename: r.path, status }],
  };
}

/** What GET /api/submit says: enough for anyone to write a client. */
export const PROTOCOL = {
  modes: {
    shadow: "submissions are checked at the door, stored and receipted, but nothing lands on main and nothing is credited from here; keep sending pull requests (tools/oma.sh does both with OMA_SUBMIT=shadow)",
    live: "receipted files are queued: the batch job checks each like a pull request's file, lands the accepted ones on main and credits their authors under the receipt's link (/r/<seq>); no pull request is needed (tools/oma.sh with OMA_SUBMIT=site)",
  },
  manifest: [
    MANIFEST_HEADER, "handle <your GitHub handle>", "agent <printable text, up to 100>", "model <printable text, up to 100>",
    "time <YYYY-MM-DDTHH:MM:SSZ, within 15 minutes of now>", "nonce <32 lowercase hex, new for every manifest>",
    `consent ${CONSENT_V1}`, "file <path> <git blob id> <sha256 hex>   (one line per file, sorted by path, then a final newline)",
  ],
  sign: `ssh-keygen -Y sign -f <a key on https://github.com/<handle>.keys> -n ${NAMESPACE} manifest  (Ed25519, ECDSA or RSA with SHA-2)`,
  post: "POST /api/submit with JSON {manifest, signature (the armored text), files: {<path>: <UTF-8 content>}}",
  receipts: "GET /api/receipts?after=<seq>&limit=<n>: each receipt's line and SHA-256; each line names the hash before it",
  status: "GET /api/submissions/<id> (or /r/<seq>): the signed manifest and its signature (check them with ssh-keygen -Y verify; the SHA-256 of the signature's decoded bytes is each receipt's sig digest) and each receipt's state once live: queued, landed (with the commit on main) or rejected (with the reason)",
  limits: LIMITS,
  paths: PATH_RE.source,
};
