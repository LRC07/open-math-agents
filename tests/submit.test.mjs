// Submissions through the site (lib/submitcore.ts, lib/submitstore.ts): manifests, SSH signatures made by ssh-keygen
// (Ed25519, ECDSA, RSA), the door's checks and the receipt chain, against an in-memory store and, when node:sqlite is
// available, the D1 store's SQL. Run: node --experimental-strip-types --no-warnings --test tests/submit.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  CONSENT_V1, MANIFEST_HEADER, NAMESPACE, LIMITS, acceptSubmission, gitBlobId, parseKeys, parseManifest, parseSshSig,
  receiptLine, sha256hex, verifyChain, verifySshSig, parseResults, parseCredits, receiptAsPr, receiptUrl, githubKeyLookup, earliestView,
  readLimited, QUEUE_BODY_MAX,
} from "../lib/submitcore.ts";
import { D1SubmitStore, MAX_ATTEMPTS } from "../lib/submitstore.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-submit-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const enc = new TextEncoder();
function keygen(name, args) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", name, "-f", join(dir, name), ...args]);
  return { key: join(dir, name), pub: readFileSync(join(dir, name + ".pub"), "utf8") };
}
const ED = keygen("ed", ["-t", "ed25519"]);
const EC = keygen("ec", ["-t", "ecdsa", "-b", "256"]);
const RSA = keygen("rsa", ["-t", "rsa", "-b", "3072"]);
const OTHER = keygen("other", ["-t", "ed25519"]);
let n = 0;
function sign(key, text, ns = NAMESPACE) {
  const f = join(dir, `m${n++}.txt`);
  writeFileSync(f, text);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", key, "-n", ns, f]);
  return readFileSync(f + ".sig", "utf8");
}
async function manifest(handle, files, { time = new Date().toISOString().replace(/\.\d+Z$/, "Z"), nonce, consent = CONSENT_V1 } = {}) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent test-agent", "model test-model", `time ${time}`,
    `nonce ${nonce ?? (await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${consent}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  return lines.join("\n") + "\n";
}
async function body(handle, files, key = ED.key, opts = {}) {
  const m = opts.manifest ?? await manifest(handle, files, opts);
  return { manifest: m, signature: sign(key, m, opts.ns), files };
}

class MemStore {
  receipts = []; blobs = new Map(); subs = []; nonces = new Set(); conflicts = 0; taken = new Map();
  async head() { const r = this.receipts.at(-1); return r ? { seq: r.seq, hash: r.entryHash } : { seq: 0, hash: "0".repeat(64) }; }
  async firstReceipts(files, by) {   // as lib/submitstore.ts: live claims; in shadow mode, the sender's own receipts too
    const m = new Map();
    for (const f of files) {
      const k = `${f.sha256} ${f.path}`;
      if (this.taken.has(k)) { m.set(k, this.taken.get(k)); continue; }
      const own = by.live ? null : this.receipts.find((r) => r.sha256 === f.sha256 && r.path === f.path && r.handle.toLowerCase() === by.handle.toLowerCase());
      if (own) m.set(k, { seq: own.seq, handle: own.handle });
    }
    return m;
  }
  async recent(handle, since) {
    const s = this.subs.filter((x) => x.handle.toLowerCase() === handle.toLowerCase() && x.receivedAt >= since);
    return { submissions: s.length, files: s.reduce((a, x) => a + x.files, 0) };
  }
  async hasNonce(h, nonce) { return this.nonces.has(`${h.toLowerCase()} ${nonce}`); }
  async putBlobs(bs) { for (const b of bs) this.blobs.set(b.sha256, b); }
  async commit(sub, nonce, rs, limits) {
    if (this.conflicts > 0) { this.conflicts--; return "conflict"; }
    if (await this.hasNonce(sub.handle, nonce)) return "replay";
    const h = await this.head();
    if (rs.length && (rs[0].seq !== h.seq + 1 || rs[0].prevHash !== h.hash)) return "conflict";
    if (sub.state === "live" && rs.some((r) => this.taken.has(`${r.sha256} ${r.path}`))) return "conflict";   // claims
    const hour = await this.recent(sub.handle, limits.sinceHour), day = await this.recent(sub.handle, limits.sinceDay);
    if (hour.submissions + 1 > limits.perHour || day.files + sub.files > limits.perDay) return "quota";
    this.nonces.add(`${sub.handle.toLowerCase()} ${nonce}`); this.subs.push(sub); this.receipts.push(...rs);
    if (sub.state === "live") for (const r of rs) this.taken.set(`${r.sha256} ${r.path}`, { seq: r.seq, handle: r.handle });
    return "ok";
  }
}
const keysOf = { alice: [ED, EC, RSA].map((k) => k.pub).join("\n"), bob: OTHER.pub };
const lookup = async (handle) => parseKeys(keysOf[handle.toLowerCase()] ?? "");

test("git blob ids match git hash-object", async () => {
  const f = join(dir, "blob.lean");
  writeFileSync(f, "theorem t : True := trivial\n");
  const want = execFileSync("git", ["hash-object", f], { encoding: "utf8" }).trim();
  assert.equal(await gitBlobId(new Uint8Array(readFileSync(f))), want);
});

test("signatures by Ed25519, ECDSA and RSA keys verify; another namespace, another message or a forged key do not", async () => {
  const m = await manifest("alice", { "proofs/a.lean": "x" });
  for (const k of [ED, EC, RSA]) {
    const sig = parseSshSig(sign(k.key, m));
    assert.equal(await verifySshSig(sig, enc.encode(m)), true, k.key);
    assert.equal(await verifySshSig(sig, enc.encode(m + "tampered")), false);
  }
  const other = parseSshSig(sign(ED.key, m, "file"));
  assert.equal(await verifySshSig(other, enc.encode(m)), false);
  const forged = { ...parseSshSig(sign(ED.key, m)), publicKey: parseKeys(OTHER.pub)[0] };
  assert.equal(await verifySshSig(forged, enc.encode(m)), false);
});

test("manifests: exact format, consent, sorted paths, submission paths only", async () => {
  const ok = await manifest("alice", { "proofs/a.lean": "x", "statements/a.lean": "y" });
  assert.equal(parseManifest(ok).files.length, 2);
  assert.throws(() => parseManifest(ok.replace(CONSENT_V1, "I agree")), /consent_required/);
  const lines = ok.trimEnd().split("\n");
  assert.throws(() => parseManifest([...lines.slice(0, 7), lines[8], lines[7]].join("\n") + "\n"), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("proofs/a.lean", "tools/a.lean")), /bad_path/);
  assert.throws(() => parseManifest(ok.trimEnd()), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("handle alice", "handle -x")), /bad_handle/);
});

test("the door: receipts for new files, chained; resends, copies and bad requests refused", async () => {
  const s = new MemStore();
  const files = { "proofs/a.lean": "theorem a : True := trivial\n", "statements/a.lean": "theorem sa : Prop := True\n" };
  const r1 = await acceptSubmission(s, lookup, await body("alice", files));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  assert.deepEqual(r1.receipts.map((r) => [r.seq, r.path]), [[1, "proofs/a.lean"], [2, "statements/a.lean"]]);
  assert.equal(r1.mode, "shadow");
  assert.equal(await verifyChain(s.receipts), true);
  assert.equal(s.blobs.size, 2);
  // the same files again from alice: already received (shadow: her own receipts; nothing new)
  const again = await acceptSubmission(s, lookup, await body("alice", files));
  assert.deepEqual(again.rejected.map((r) => [r.path, r.reason, r.receipt]), [["proofs/a.lean", "already_received", 1], ["statements/a.lean", "already_received", 2]]);
  // from bob, in shadow mode: receipted (a shadow receipt takes nothing: it never lands, and must keep no file out)
  const copy = await acceptSubmission(s, lookup, await body("bob", { "proofs/a.lean": files["proofs/a.lean"] }, OTHER.key));
  assert.deepEqual([copy.rejected, copy.receipts.map((r) => r.seq)], [[], [3]]);
  // live: alice's live receipt takes the file at that path; bob's copy is identical to it; at another path it is new
  const lv = await acceptSubmission(s, lookup, await body("alice", { "proofs/l.lean": "live file" }), new Date(), { live: true });
  assert.equal(lv.receipts[0].seq, 4);
  const lcopy = await acceptSubmission(s, lookup, await body("bob", { "proofs/l.lean": "live file", "proofs/m.lean": "live file" }, OTHER.key), new Date(), { live: true });
  assert.deepEqual(lcopy.rejected, [{ path: "proofs/l.lean", reason: "identical_to_an_earlier_receipt", receipt: 4 }]);
  assert.deepEqual(lcopy.receipts.map((r) => r.path), ["proofs/m.lean"]);
  assert.equal(s.receipts.length, 5);
  // a file that is not what the manifest says, a key not on the account, a replayed manifest, a stale clock
  const b = await body("alice", { "proofs/b.lean": "b" });
  assert.equal((await acceptSubmission(s, lookup, { ...b, files: { "proofs/b.lean": "c" } })).error, "file_mismatch");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/c.lean": "c" }, OTHER.key))).error, "key_not_on_github");
  assert.equal((await acceptSubmission(s, lookup, b)).ok, true);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  const old = await body("alice", { "proofs/d.lean": "d" }, ED.key, { time: "2020-01-01T00:00:00Z" });
  assert.equal((await acceptSubmission(s, lookup, old)).error, "bad_time");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/e.lean": "e" }, ED.key, { ns: "file" }))).error, "bad_signature");
  assert.equal((await acceptSubmission(s, lookup, { manifest: 1 })).error, "bad_request");
  assert.equal(await verifyChain(s.receipts), true);
});

test("the door: the chain moved meanwhile, so the receipts are sealed again; GitHub unreadable is a retryable 503", async () => {
  const s = new MemStore();
  s.conflicts = 2;
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/x.lean": "x" }));
  assert.equal(r.ok, true);
  assert.equal(await verifyChain(s.receipts), true);
  const down = await acceptSubmission(s, async () => null, await body("alice", { "proofs/y.lean": "y" }));
  assert.deepEqual([down.status, down.error], [503, "keys_unavailable"]);
});

test("the door: no receipt below the receipt-number floor (a restored database)", async () => {
  const s = new MemStore();
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/f1.lean": "f1" }))).ok, true);
  const behind = await acceptSubmission(s, lookup, await body("alice", { "proofs/f2.lean": "f2" }), new Date(), { seqFloor: 5 });
  assert.deepEqual([behind.status, behind.error], [503, "receipt_log_behind"]);
  assert.equal(s.receipts.length, 1);
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/f3.lean": "f3" }), new Date(), { seqFloor: 1 })).ok, true);
});

test("the door: rate limits per hour and per day", async () => {
  const s = new MemStore();
  const now = new Date();
  for (let i = 0; i < LIMITS.submissionsPerHour; i++) s.subs.push({ handle: "alice", receivedAt: now.toISOString(), files: 1 });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/z.lean": "z" }));
  assert.deepEqual([r.status, r.error], [429, "rate_limited"]);
});

test("the door checks the signature before it hashes any file", async () => {
  const s = new MemStore();
  const big = "x".repeat(1000);
  // signed by a key that is not alice's, files that do not match: refused for the key (the files were never hashed)
  const wrongKey = await body("alice", { "proofs/k.lean": big }, OTHER.key);
  assert.equal((await acceptSubmission(s, lookup, { ...wrongKey, files: { "proofs/k.lean": "other" } })).error, "key_not_on_github");
  // a signature over another manifest: refused as such, before the files
  const good = await body("alice", { "proofs/k.lean": big });
  const other = await body("alice", { "proofs/k2.lean": big });
  assert.equal((await acceptSubmission(s, lookup, { ...good, signature: other.signature, files: { "proofs/k.lean": "other" } })).error, "bad_signature");
  // a handle whose keys cannot be read is not hashed either
  let hashed = false;
  const spy = { ...good, files: { get "proofs/k.lean"() { hashed = true; return big; } } };
  assert.equal((await acceptSubmission(s, async () => null, spy)).error, "keys_unavailable");
  assert.equal(hashed, false, "a file was read before the signature was checked");
  assert.equal(s.receipts.length, 0);
});

test("GitHub keys: kept in KV only for accounts with keys; an unknown handle costs no KV write", async () => {
  const puts = [], fetched = [];
  const store = new Map();
  const kv = { async get(k) { return store.has(k) ? JSON.parse(store.get(k)) : null; }, async put(k, v) { puts.push(k); store.set(k, v); } };
  let t = Date.parse("2026-12-01T00:00:00Z");
  const fetchFn = async (url) => {
    fetched.push(url);
    return url.endsWith("/alice.keys") ? new Response(ED.pub, { status: 200 }) : new Response("Not Found", { status: 404 });
  };
  const keys = githubKeyLookup(() => kv, fetchFn, () => t);
  assert.equal((await keys("alice", false)).length, 1);
  assert.deepEqual(puts, ["sshkeys:v1:alice"]);
  assert.deepEqual(await keys("nobody-here", false), []);
  assert.deepEqual(await keys("nobody-here", true), []);           // (a fresh read within 10 minutes: the memory copy)
  assert.deepEqual(puts, ["sshkeys:v1:alice"], "an empty key list was written to KV");
  assert.equal(fetched.filter((u) => u.includes("nobody-here")).length, 1, "an unknown handle was fetched again at once");
  t += 11 * 60_000;
  assert.deepEqual(await keys("nobody-here", true), []);           // a key may have been added since: read again
  assert.equal(fetched.filter((u) => u.includes("nobody-here")).length, 2);
  assert.deepEqual(puts, ["sshkeys:v1:alice"]);
  // GitHub down: the kept copy serves (two days at most); no copy: null
  const down = githubKeyLookup(() => kv, async () => { throw new Error("down"); }, () => t + 36 * 3600_000);
  assert.equal((await down("alice", false)).length, 1);
  assert.equal(await down("carol", false), null);
});

test("a long malformed signature is refused at once", async () => {
  const t0 = Date.now();
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----".repeat(20_000)), /bad_signature/);
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----\n-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----"), /bad_signature/);
  assert.ok(Date.now() - t0 < 200);
});

test("receipt lines are canonical and the chain detects any edit", async () => {
  const s = new MemStore();
  await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "p", "proofs/q.lean": "q" }));
  const rs = s.receipts.map((r) => ({ ...r }));
  assert.match(receiptLine(rs[0]), /^r1 1 \S+ alice proofs\/p\.lean [0-9a-f]{40} [0-9a-f]{64} [0-9a-f]{24} [0-9a-f]{64} 0{64}$/);
  rs[0].handle = "mallory";
  assert.equal(await verifyChain(rs), false);
});

// The D1 store's SQL, on SQLite (node:sqlite where this Node has it).
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => db.prepare(sql).run(...args),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
test("the D1 store: receipts, duplicates, replays, a moved chain and the submission view", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const r1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/a.lean": "a", "statements/a.lean": "sa" }));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  const b = await body("Alice", { "proofs/b.lean": "b", "proofs/a.lean": "a" });
  const r2 = await acceptSubmission(s, lookup, b);
  assert.deepEqual(r2.rejected, [{ path: "proofs/a.lean", reason: "already_received", receipt: 1 }]);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  // another writer took the next number: commit reports a conflict and nothing of the batch stands
  const h = await s.head();
  db.prepare("INSERT INTO sub_receipts VALUES (?, 'x', 'z', 'proofs/z.lean', ?, ?, 'zz', 'd', ?, ?)").run(h.seq + 1, "0".repeat(40), "1".repeat(64), h.hash, "2".repeat(64));
  const sub = { id: "f".repeat(24), handle: "alice", receivedAt: new Date().toISOString(), agent: "", model: "", manifest: "", signature: "", keyType: "ssh-ed25519", files: 1, accepted: 1, state: "shadow", rejected: [] };
  assert.equal(await s.commit(sub, "9".repeat(32), [{ seq: h.seq + 1, receivedAt: sub.receivedAt, handle: "alice", path: "proofs/w.lean", gitBlob: "0".repeat(40), sha256: "3".repeat(64), submission: sub.id, sigDigest: "d", prevHash: h.hash, entryHash: "4".repeat(64) }], { sinceHour: "2000-01-01T00:00:00Z", sinceDay: "2000-01-01T00:00:00Z", perHour: 60, perDay: 5000 }), "conflict");
  assert.equal(await s.hasNonce("alice", "9".repeat(32)), false);
  db.prepare("DELETE FROM sub_receipts WHERE seq = ?").run(h.seq + 1);
  // two handles send the same new file at once (live): one receipt, the other is told it is identical to it
  const same = "theorem raced : True := trivial\n";
  const [ra, rb] = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/raced.lean": same }), new Date(), { live: true }),
    acceptSubmission(s, lookup, await body("bob", { "proofs/raced.lean": same }, OTHER.key), new Date(), { live: true }),
  ]);
  assert.equal(ra.receipts.length + rb.receipts.length, 1, JSON.stringify([ra, rb]));
  assert.deepEqual([...ra.rejected, ...rb.rejected].map((r) => r.reason), ["identical_to_an_earlier_receipt"]);
  // two paths of one submission with the same bytes: both receipted (a file is its bytes at its path)
  const twin = await acceptSubmission(s, lookup, await body("alice", { "proofs/t1.lean": "twin\n", "proofs/t2.lean": "twin\n" }));
  assert.equal(twin.ok, true, JSON.stringify(twin));
  assert.equal(twin.receipts.length, 2);
  const all = await s.receiptsAfter(0, 100);
  assert.equal(all.length, 6);
  assert.equal(await verifyChain(all), true);
  const view = await s.submission(r1.submission);
  assert.deepEqual(view.receipts.map((r) => r.path), ["proofs/a.lean", "statements/a.lean"]);
  // the view publishes the signed manifest and the signature: the receipts' signer can be checked without the site
  const sig = parseSshSig(view.signature);
  assert.equal(await verifySshSig(sig, enc.encode(view.manifest)), true);
  assert.equal(await sha256hex(sig.raw), view.receipts[0].sigDigest);
  assert.ok(parseKeys(keysOf.alice).some((k) => k.length === sig.publicKey.length && k.every((x, i) => x === sig.publicKey[i])));
  assert.match(view.manifest, /^file proofs\/a\.lean [0-9a-f]{40} [0-9a-f]{64}$/m);
  const signed = join(dir, "view.manifest");
  writeFileSync(signed, view.manifest); writeFileSync(signed + ".sig", view.signature);
  writeFileSync(join(dir, "allowed"), `alice ${keysOf.alice.split("\n")[0]}\n`);
  execFileSync("ssh-keygen", ["-Y", "verify", "-f", join(dir, "allowed"), "-I", "alice", "-n", NAMESPACE, "-s", signed + ".sig"], { input: readFileSync(signed) });
  assert.equal((await s.recent("ALICE", "2000-01-01T00:00:00Z")).submissions, 4);
  // live receipts from before the claims table get their claims when the store starts; shadow ones never
  db.exec("DELETE FROM sub_taken");
  const s2 = new D1SubmitStore(d1(db));
  const copy = await acceptSubmission(s2, lookup, await body("bob", { "proofs/raced.lean": same, "proofs/a.lean": "a" }, OTHER.key), new Date(), { live: true });
  assert.deepEqual(copy.rejected.map((r) => [r.path, r.reason]), [["proofs/raced.lean", "identical_to_an_earlier_receipt"]]);
  assert.deepEqual(copy.receipts.map((r) => r.path), ["proofs/a.lean"], "a shadow receipt kept a file out");
});

test("the D1 store: a file is taken only by a live receipt of it at that path, queued or landed", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // alice's phase-1 (shadow) receipt of the file: bob's live one is receipted all the same (and queued)
  const sh = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0);
  assert.equal(sh.receipts.length, 1);
  // (alice, in shadow mode again, sees her own shadow receipt as received already)
  const a0 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0);
  assert.deepEqual(a0.rejected.map((r) => [r.reason, r.receipt]), [["already_received", 1]]);
  const b1 = await acceptSubmission(s, lookup, await body("bob", { "proofs/f.lean": "F" }, OTHER.key), t0, { live: true });
  assert.deepEqual([b1.rejected, b1.receipts.map((r) => r.seq)], [[], [2]]);
  // now bob's queued receipt takes it: alice's live copy at that path is identical to it (and at another path, new)
  const a1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F", "proofs/g.lean": "F" }), t0, { live: true });
  assert.deepEqual(a1.rejected, [{ path: "proofs/f.lean", reason: "identical_to_an_earlier_receipt", receipt: 2 }]);
  assert.deepEqual(a1.receipts.map((r) => r.path), ["proofs/g.lean"]);
  // bob's receipt is rejected: the file is free again; alice's live copy gets a receipt
  const got = await s.claim(10, 8e6, "claimtaken1", 3600, t0, FAR);
  assert.ok(got.some((f) => f.seq === 2));
  await s.report("claimtaken1", [{ seq: 2, outcome: "rejected", reason: "lean error" }], t0);
  const a3 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0, { live: true });
  assert.deepEqual([a3.rejected, a3.receipts.length], [[], 1]);
  // landed: still taken
  const g = (await s.claim(10, 8e6, "claimtaken2", 3600, t0, FAR)).find((f) => f.path === "proofs/f.lean");
  await s.report("claimtaken2", [{ seq: g.seq, outcome: "landed", sha: "d".repeat(40) }], t0);
  const b2 = await acceptSubmission(s, lookup, await body("bob", { "proofs/f.lean": "F" }, OTHER.key), t0, { live: true });
  assert.deepEqual(b2.rejected.map((r) => [r.reason, r.receipt]), [["identical_to_an_earlier_receipt", g.seq]]);
});

test("the D1 store: the hourly limit holds for submissions sent at once", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  await s.init();
  const at = new Date().toISOString();
  for (let i = 0; i < LIMITS.submissionsPerHour - 1; i++) {
    db.prepare("INSERT INTO sub_submissions VALUES (?, 'alice', ?, '', '', '', '', 'ssh-ed25519', 1, 1, 'shadow', '[]')").run(`seed${i}`, at);
  }
  const out = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/q1.lean": "q1" })),
    acceptSubmission(s, lookup, await body("alice", { "proofs/q2.lean": "q2" })),
  ]);
  assert.deepEqual(out.map((r) => r.status).sort(), [200, 429], JSON.stringify(out));
  assert.equal((await s.recent("alice", "2000-01-01T00:00:00Z")).submissions, LIMITS.submissionsPerHour);
});

// --- phase 2: the queue ---------------------------------------------------------------------------------------------
const FAR = "2999-01-01T00:00:00.000Z";
test("live: receipted files are queued; shadow: not", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const sh = await acceptSubmission(s, lookup, await body("alice", { "proofs/sh.lean": "shadow" }));
  assert.equal(sh.mode, "shadow");
  const lv = await acceptSubmission(s, lookup, await body("alice", { "proofs/lv.lean": "live", "statements/lv.lean": "slive" }), new Date(), { live: true });
  assert.equal(lv.mode, "live");
  assert.deepEqual(db.prepare("SELECT seq, state FROM sub_queue ORDER BY seq").all().map((r) => [Number(r.seq), r.state]), [[2, "queued"], [3, "queued"]]);
  assert.deepEqual(await s.counts(), { queued: 2 });
  // the counts are a scan: computed at most once a minute (per store, i.e. per isolate)
  await acceptSubmission(s, lookup, await body("alice", { "proofs/lv2.lean": "live 2" }), new Date(), { live: true });
  assert.deepEqual(await s.counts(), { queued: 2 }, "counted again within the minute");
  assert.deepEqual(await s.counts(Date.now() + 61_000), { queued: 3 });
});

test("request bodies are read up to a cap, whatever their Content-Length says", async () => {
  const req = (body, headers = {}) => new Request("https://x.y/api/queue", { method: "POST", body, headers, duplex: "half" });
  assert.equal(await readLimited(req('{"a":1}'), 100), '{"a":1}');
  assert.equal(await readLimited(req("x".repeat(101)), 100), null);
  assert.equal(await readLimited(req("{}", { "content-length": String(QUEUE_BODY_MAX + 1) }), QUEUE_BODY_MAX), null);
  // a stream that never says its length is cut off at the cap
  let pulled = 0;
  const stream = new ReadableStream({ pull(c) { pulled++; c.enqueue(new Uint8Array(64 * 1024)); } });
  assert.equal(await readLimited(req(stream), QUEUE_BODY_MAX), null);
  assert.ok(pulled * 64 * 1024 <= QUEUE_BODY_MAX + 2 * 64 * 1024, `read ${pulled} chunks`);
});

test("the queue: claims never overlap, whole submissions, leases, reports, credit", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/q1.lean": "sq1", "proofs/q1.lean": "pq1" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/q2.lean": "pq2" }, OTHER.key), t0, { live: true });
  const c = await acceptSubmission(s, lookup, await body("alice", { "proofs/q3.lean": "pq3" }), t0, { live: true });
  assert.ok(a.ok && b.ok && c.ok);
  // nothing received after the cut-off is claimed
  assert.deepEqual(await s.claim(10, 8e6, "claimzero00", 3600, t0, "2000-01-01T00:00:00Z"), []);
  // two claims at once: disjoint; a submission is not split when it does not fit (n = 2: alice's pair, then bob)
  const [x, y] = await Promise.all([s.claim(2, 8e6, "claimaaaaaa", 3600, t0, FAR), s.claim(2, 8e6, "claimbbbbbb", 3600, t0, FAR)]);
  const xs = x.map((f) => f.seq), ys = y.map((f) => f.seq);
  assert.equal(xs.filter((q) => ys.includes(q)).length, 0, JSON.stringify([xs, ys]));
  assert.deepEqual([...xs, ...ys].sort((p, q) => p - q), [1, 2, 3, 4]);
  const pair = x.length === 2 && x[0].submission === x[1].submission ? x : y;
  assert.equal(pair[0].handle, "alice");
  assert.equal(pair.find((f) => f.path === "proofs/q1.lean").content, "pq1");
  assert.equal(pair[0].agent, "test-agent");
  // nothing left to claim while the leases run; after they run out, the files come back
  assert.deepEqual(await s.claim(10, 8e6, "claimcccccc", 3600, t0, FAR), []);
  const later = new Date(t0.getTime() + 2 * 3600_000);
  const back = await s.claim(10, 8e6, "claimdddddd", 3600, later, FAR);
  assert.deepEqual(back.map((f) => f.seq), [1, 2, 3, 4]);
  // reports: only the claim that holds a file; repeated reports are no-ops that succeed
  const sha = "a".repeat(40);
  assert.deepEqual(await s.report("claimaaaaaa", [{ seq: 3, outcome: "rejected", reason: "x" }], later), [{ seq: 3, ok: false }],
    "a lapsed claim's rejection is refused");
  assert.deepEqual(await s.report("claimaaaaaa", [{ seq: 1, outcome: "landed", sha }], later), [{ seq: 1, ok: false }],
    "a lapsed claim's landing is refused (the claim that holds the file now recognises it on main)");
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "claimed");
  // retrying the same claim returns what it holds, nothing more
  assert.deepEqual((await s.claim(10, 8e6, "claimdddddd", 3600, later, FAR)).map((f) => f.seq), [1, 2, 3, 4]);
  assert.deepEqual(await s.renew("claimdddddd", 3600, later), [1, 2, 3, 4]);
  const r2 = await s.report("claimdddddd", [{ seq: 1, outcome: "landed", sha }, { seq: 2, outcome: "landed", sha }, { seq: 3, outcome: "rejected", reason: "no statement" }, { seq: 4, outcome: "fault", reason: "timeout" }], later);
  assert.ok(r2.every((r) => r.ok === true || r.seq === 4), JSON.stringify(r2));
  assert.deepEqual(await s.report("claimdddddd", [{ seq: 1, outcome: "landed", sha }], later), [{ seq: 1, ok: true }]);
  const view = await s.submission(a.submission);
  assert.deepEqual(view.receipts.map((r) => [r.seq, r.state, r.landed]), [[1, "landed", sha], [2, "landed", sha]]);
  assert.equal((await s.submission(b.submission)).receipts[0].reason, "no statement");
  // a fault goes back to the queue, and after MAX_ATTEMPTS it is rejected
  let at = later;
  for (let k = 0; k < MAX_ATTEMPTS + 1; k++) {
    at = new Date(at.getTime() + 2 * 3600_000);
    const got = await s.claim(10, 8e6, `claimfault${k}`, 3600, at, FAR);
    if (!got.length) break;
    await s.report(`claimfault${k}`, [{ seq: 4, outcome: "fault", reason: "timeout" }], at);
  }
  const st = db.prepare("SELECT state, reason FROM sub_queue WHERE seq = 4").get();
  assert.equal(st.state, "rejected");
  assert.match(st.reason, /failed 5 times/);
  // credit: landed files are owed until credited; held ones once due; withheld ones every sweep
  assert.deepEqual((await s.owed(later, 100)).map((f) => f.seq), [1, 2]);
  await s.credit([{ seq: 1, credit: "ok" }, { seq: 2, credit: "held", due: new Date(later.getTime() + 3600_000).toISOString() }], later);
  assert.deepEqual((await s.owed(later, 100)).map((f) => f.seq), []);
  assert.deepEqual((await s.owed(new Date(later.getTime() + 2 * 3600_000), 100)).map((f) => f.seq), [2]);
  await s.credit([{ seq: 1, credit: "owed" }], later);   // an ok credit never goes back
  assert.equal(db.prepare("SELECT credit FROM sub_queue WHERE seq = 1").get().credit, "ok");
  const rec = await s.receiptForCredit(2);
  assert.equal(rec.landedSha, sha);
  const pr = receiptAsPr(rec, "https://lefttosolve.com/", "added");
  assert.equal(pr.url, "https://lefttosolve.com/r/2#statements/q1.lean");   // (manifest order: by path)
  assert.equal(pr.handle, "alice");
  assert.equal(pr.body, "Agent: test-agent\nModel: test-model");
  assert.equal(receiptUrl("https://x.y", 7, "statements/a.lean"), "https://x.y/r/7#statements/a.lean");
  assert.deepEqual(await s.counts(), { landed: 2, rejected: 2, credit_ok: 1, credit_held: 1 });
});

test("queue reports and credit states are validated", () => {
  assert.deepEqual(parseResults([{ seq: 1, outcome: "landed", sha: "b".repeat(40) }, { seq: 2, outcome: "landed", sha: "nope" },
    { seq: 3, outcome: "rejected", reason: "a\nb" }, { seq: -1, outcome: "fault" }, { seq: 4, outcome: "x" }]),
  [{ seq: 1, outcome: "landed", sha: "b".repeat(40) }, { seq: 3, outcome: "rejected", reason: "a b" }]);
  assert.deepEqual(parseCredits([{ seq: 1, credit: "held", due: "2026-12-03T00:00:00Z" }, { seq: 2, credit: "paid" }, { seq: 3, credit: "ok", due: "x" }]),
    [{ seq: 1, credit: "held", due: "2026-12-03T00:00:00.000Z" }, { seq: 3, credit: "ok" }]);
});

test("the shadow run: past submissions through the door's checks, counted", () => {
  const f = join(dir, "replay.jsonl");
  const big = "x".repeat(LIMITS.fileBytes + 1);
  writeFileSync(f, [
    { handle: "alice", at: "2026-11-30T00:00:00Z", pr: 1, files: [{ path: "proofs/a.lean", content: "A" }, { path: "statements/a.lean", content: "SA" }] },
    { handle: "bob", at: "2026-11-30T00:05:00Z", pr: 2, files: [{ path: "proofs/b.lean", content: "A" }] },          // alice's bytes, another path
    { handle: "frank", at: "2026-11-30T00:05:30Z", pr: 7, files: [{ path: "proofs/a.lean", content: "A" }] },        // a copy of alice's file
    { handle: "alice", at: "2026-11-30T00:06:00Z", pr: 3, files: [{ path: "proofs/a.lean", content: "A" }] },        // her own again
    { handle: "carol", at: "2026-11-30T00:07:00Z", pr: 4, files: [{ path: "proofs/a.lean", content: "other" }] },    // same path, later
    { handle: "dan", at: "2026-11-30T00:08:00Z", pr: 5, files: [{ path: "README.md", content: "x" }] },
    { handle: "eve", at: "2026-11-30T00:09:00Z", pr: 6, files: [{ path: "proofs/e.lean", content: big }] },
  ].map((o) => JSON.stringify(o)).join("\n") + "\n");
  const outp = JSON.parse(execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "tools/shadow_replay.mjs", f], { encoding: "utf8" }));
  assert.deepEqual(outp.outcomes, { receipted: 3, identical_to_an_earlier_receipt: 1, already_received: 1, same_path_earlier: 1, bad_path: 1, file_too_large: 1 });
  assert.equal(outp.submissions, 7);
});

test("the queue: receipt order per path across jobs, deferrals, resending a rejected file, earliest receipts", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "alice's p" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/p.lean": "bob's p", "proofs/r.lean": "bob's r" }, OTHER.key), t0, { live: true });
  assert.ok(a.ok && b.ok);
  // one job takes alice's submission; another cannot take bob's while alice's earlier receipt of proofs/p.lean is outstanding
  assert.deepEqual((await s.claim(1, 8e6, "claimalice1", 3600, t0, FAR)).map((f) => f.seq), [1]);
  assert.deepEqual(await s.claim(10, 8e6, "claimbob001", 3600, t0, FAR), []);
  const early = await s.earliestOutstanding(["proofs/p.lean", "proofs/r.lean"], "carol");
  assert.equal(early.get("proofs/p.lean").handle, "alice");
  assert.equal(early.get("proofs/r.lean").handle, "bob");
  assert.equal((await s.earliestOutstanding(["proofs/p.lean"], "ALICE")).get("proofs/p.lean").handle, "bob");
  // the public view: the same while live; nothing at all once the live switch is off (a rollback)
  assert.equal((await earliestView(s, true, ["proofs/p.lean"], "carol")).earliest["proofs/p.lean"].handle, "alice");
  assert.deepEqual(await earliestView(s, false, ["proofs/p.lean"], "carol"), { enabled: true, live: false, earliest: {} });
  assert.deepEqual(await earliestView(null, false, ["proofs/p.lean"], "carol"), { enabled: false, live: false, earliest: {} });
  // alice's is deferred (an earlier pull request): bob's whole submission comes free only after hers is decided
  const soon = new Date(t0.getTime() + 600_000);
  assert.deepEqual(await s.report("claimalice1", [{ seq: 1, outcome: "defer", retryAt: soon.toISOString(), reason: "an earlier pull request" }], t0), [{ seq: 1, ok: true }]);
  assert.deepEqual(await s.claim(10, 8e6, "claimbob002", 3600, t0, FAR), [], "a deferred earlier receipt still holds its path");
  assert.deepEqual((await s.claim(10, 8e6, "claimalice2", 3600, soon, FAR)).map((f) => f.seq), [1]);
  await s.report("claimalice2", [{ seq: 1, outcome: "rejected", reason: "an earlier pull request merged" }], soon);
  assert.deepEqual((await s.claim(10, 8e6, "claimbob003", 3600, soon, FAR)).map((f) => f.seq), [2, 3]);
  // alice sends the same bytes again: a NEW receipt (a new number and time), behind bob's; the rejected one stays rejected
  const later = new Date(soon.getTime() + 60_000);
  const again = await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "alice's p" }), later, { live: true });
  assert.deepEqual(again.rejected, []);
  assert.deepEqual(again.receipts.map((r) => [r.seq, r.path]), [[4, "proofs/p.lean"]]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "rejected");
  assert.equal(db.prepare("SELECT received_at FROM sub_receipts WHERE seq = 4").get().received_at, later.toISOString());
  // the filing order sees the new receipt, not the old one: bob's earlier receipt of proofs/p.lean goes first
  const early2 = await s.earliestOutstanding(["proofs/p.lean"], "carol");
  assert.deepEqual([early2.get("proofs/p.lean").seq, early2.get("proofs/p.lean").handle], [2, "bob"]);
  assert.equal((await s.earliestOutstanding(["proofs/p.lean"], "bob")).get("proofs/p.lean").receivedAt, later.toISOString());
  // and the new receipt is claimed only after bob's is decided (receipt order per path)
  assert.deepEqual(await s.claim(10, 8e6, "claimalice3", 3600, later, FAR), []);
  await s.report("claimbob003", [{ seq: 2, outcome: "landed", sha: "c".repeat(40) }, { seq: 3, outcome: "landed", sha: "c".repeat(40) }], later);
  assert.deepEqual((await s.claim(10, 8e6, "claimalice4", 3600, later, FAR)).map((f) => f.seq), [4]);
});

test("the queue: a claim id acquires once, deferrals are not faults, a rejected file sent again is a new receipt", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  for (const p of ["a", "b", "c"]) assert.ok((await acceptSubmission(s, lookup, await body("alice", { [`proofs/${p}.lean`]: `p-${p}` }), t0, { live: true })).ok);
  const [x, y] = await Promise.all([s.claim(1, 8e6, "claimsame01", 3600, t0, FAR), s.claim(1, 8e6, "claimsame01", 3600, t0, FAR)]);
  assert.ok(x.length <= 1 && y.length <= 1, JSON.stringify([x, y]));
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE claim = 'claimsame01'").get().n, 1);
  // four deferrals and a fault: still in the queue (a deferral is not a failed attempt)
  let at = t0;
  for (let k = 0; k < 4; k++) {
    at = new Date(at.getTime() + 3 * 3600_000);
    const got = await s.claim(1, 8e6, `claimdefer${k}`, 3600, at, FAR);
    await s.report(`claimdefer${k}`, got.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: at.toISOString(), reason: "blocked" })), at);
  }
  at = new Date(at.getTime() + 3 * 3600_000);
  const g = await s.claim(1, 8e6, "claimfaultx", 3600, at, FAR);
  await s.report("claimfaultx", [{ seq: g[0].seq, outcome: "fault", reason: "timeout" }], at);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(g[0].seq).state, "queued");
  // a rejection (by the claim that holds the file) gives the file's claim up: the same bytes, sent again, get a new
  // receipt; a fault that reaches MAX_ATTEMPTS is a rejection too
  at = new Date(at.getTime() + 3 * 3600_000);
  const one = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  const seq1 = one.receipts[0].seq;
  const held = await s.claim(10, 8e6, "claimreject", 3600, at, FAR);
  assert.ok(held.some((f) => f.seq === seq1));
  assert.deepEqual(await s.report("claimreject", [{ seq: seq1, outcome: "rejected", reason: "lean error" }], at), [{ seq: seq1, ok: true }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken WHERE seq = ?").get(seq1).n, 0);
  const again = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  assert.deepEqual(again.rejected, []);
  assert.ok(again.receipts[0].seq > seq1);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(seq1).state, "rejected");
  // the same file again while that new receipt is queued: already received (no third receipt)
  const thrice = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  assert.deepEqual(thrice.rejected.map((r) => [r.reason, r.receipt]), [["already_received", again.receipts[0].seq]]);
});
