/**
 * The submissions store in D1 (its own database, binding SUBMISSIONS): content-addressed files, submissions, nonces and
 * the append-only receipt chain (lib/submitcore.ts). No Workers imports, so tests run it against node:sqlite.
 * The schema is created on first use (CREATE ... IF NOT EXISTS), once per isolate.
 */
import type {
  Blob, CommitLimits, CreditReceipt, CreditState, QueueFile, QueueResult, QueueStore, Receipt, SubmissionRow, SubmitStore,
} from "@/lib/submitcore";

/** The part of the D1 API this store uses. */
export interface D1Like {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
}
export interface D1Stmt {
  bind(...args: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<unknown>;
}

export const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
     git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL,
     entry_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_sha ON sub_receipts (sha256, seq)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_submission ON sub_receipts (submission)`,
  `CREATE TABLE IF NOT EXISTS sub_blobs (sha256 TEXT PRIMARY KEY, git_blob TEXT NOT NULL, size INTEGER NOT NULL, content TEXT NOT NULL)`,
  `CREATE TABLE IF NOT EXISTS sub_submissions (id TEXT PRIMARY KEY, handle TEXT NOT NULL, received_at TEXT NOT NULL, agent TEXT NOT NULL,
     model TEXT NOT NULL, manifest TEXT NOT NULL, signature TEXT NOT NULL, key_type TEXT NOT NULL, files INTEGER NOT NULL,
     accepted INTEGER NOT NULL, state TEXT NOT NULL, rejected TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_submissions_handle ON sub_submissions (handle COLLATE NOCASE, received_at)`,
  `CREATE TABLE IF NOT EXISTS sub_nonces (handle TEXT NOT NULL COLLATE NOCASE, nonce TEXT NOT NULL, PRIMARY KEY (handle, nonce)) WITHOUT ROWID`,
  // a one-row table whose CHECK fails the commit's transaction when the handle's limits are reached
  `CREATE TABLE IF NOT EXISTS sub_guard (id INTEGER PRIMARY KEY, ok INTEGER NOT NULL CHECK (ok = 1))`,
  // phase 2: the receipts of live submissions, until the batch job lands or rejects them, and their credit
  // state: queued | claimed (claim, claim_until) | landed (landed_sha) | rejected (reason)
  // credit (landed only): owed | held (credit_due) | withheld | ok
  // (retry_at: a deferred file is claimable again from then; credit_due: held credit's due time, or when owed or withheld
  // credit is tried again)
  `CREATE TABLE IF NOT EXISTS sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
     claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
     credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_state ON sub_queue (state, seq)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_submission ON sub_queue (submission)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_path ON sub_receipts (path, seq)`,
  // a claim id is registered once: its first request acquires, any repeat (a retried request) only reads what it holds
  `CREATE TABLE IF NOT EXISTS sub_claim_ids (claim TEXT PRIMARY KEY, at TEXT NOT NULL) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_queue_credit ON sub_queue (credit, credit_due)`,
  // The claims (anti-copy): a file, its bytes AT its path, is taken while a LIVE receipt of it is queued, claimed or
  // landed; written with the receipt, in its transaction, and given up when that receipt is rejected (report). A shadow
  // receipt never claims: nothing lands from it, and it must not keep anyone's file out. (Phase 1's sub_claims, one
  // claim per distinct bytes from every receipt, shadow ones included, is no longer read.)
  `CREATE TABLE IF NOT EXISTS sub_taken (sha256 TEXT NOT NULL, path TEXT NOT NULL, seq INTEGER NOT NULL, handle TEXT NOT NULL,
     PRIMARY KEY (sha256, path)) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_taken_seq ON sub_taken (seq)`,
  // live receipts from before this table: their claims (a no-op once any claim exists)
  `INSERT OR IGNORE INTO sub_taken (sha256, path, seq, handle) SELECT r.sha256, r.path, MIN(r.seq), r.handle FROM sub_receipts r
     JOIN sub_queue q ON q.seq = r.seq WHERE q.state IN ('queued', 'claimed', 'landed') AND NOT EXISTS (SELECT 1 FROM sub_taken)
     GROUP BY r.sha256, r.path`,
];
/** A job's checks fail this many times (faults), and the file is rejected rather than claimed again forever. */
export const MAX_ATTEMPTS = 5;
const COUNTS_TTL_MS = 60_000;
const changes = (out: unknown) => {
  const o = out as { meta?: { changes?: number }; changes?: number | bigint } | null;
  return Number(o?.meta?.changes ?? o?.changes ?? 0);
};
const ZERO = "0".repeat(64);
const takenKey = (sha256: string, path: string) => `${sha256} ${path}`;

type ReceiptRow = {
  seq: number; received_at: string; handle: string; path: string; git_blob: string; sha256: string; submission: string;
  sig_digest: string; prev_hash: string; entry_hash: string;
};
export const toReceipt = (r: ReceiptRow): Receipt => ({
  seq: r.seq, receivedAt: r.received_at, handle: r.handle, path: r.path, gitBlob: r.git_blob, sha256: r.sha256,
  submission: r.submission, sigDigest: r.sig_digest, prevHash: r.prev_hash, entryHash: r.entry_hash,
});

type QueueRow = ReceiptRow & { agent: string; model: string; content: string; state?: string; landed_sha?: string | null };
const toQueueFile = (r: QueueRow): QueueFile => ({
  seq: Number(r.seq), path: r.path, gitBlob: r.git_blob, sha256: r.sha256, content: r.content, handle: r.handle,
  receivedAt: r.received_at, submission: r.submission, agent: r.agent, model: r.model,
});
const QUEUE_SELECT = `SELECT r.*, s.agent, s.model, b.content, q.state, q.landed_sha FROM sub_queue q
  JOIN sub_receipts r ON r.seq = q.seq JOIN sub_submissions s ON s.id = r.submission JOIN sub_blobs b ON b.sha256 = r.sha256`;

export class D1SubmitStore implements SubmitStore, QueueStore {
  private ready: Promise<void> | null = null;
  private countsMem: { at: number; counts: Record<string, number> } | null = null;
  private db: D1Like;
  constructor(db: D1Like) { this.db = db; }
  init() {
    this.ready ??= this.db.batch(SCHEMA.map((s) => this.db.prepare(s))).then(() => undefined, (e) => { this.ready = null; throw e; });
    return this.ready;
  }
  async head() {
    await this.init();
    const r = await this.db.prepare("SELECT seq, entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").first<{ seq: number; entry_hash: string }>();
    return r ? { seq: Number(r.seq), hash: r.entry_hash } : { seq: 0, hash: ZERO };
  }
  async firstReceipts(files: { sha256: string; path: string }[], by: { handle: string; live: boolean }) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string }>();
    const want = new Set(files.map((f) => takenKey(f.sha256, f.path)));
    const uniq = [...new Set(files.map((f) => f.sha256))];
    for (let i = 0; i < uniq.length; i += 90) {
      const chunk = uniq.slice(i, i + 90), marks = chunk.map(() => "?").join(",");
      const r = await this.db.prepare(`SELECT sha256, path, seq, handle FROM sub_taken WHERE sha256 IN (${marks})`)
        .bind(...chunk).all<{ sha256: string; path: string; seq: number; handle: string }>();
      for (const row of r.results) {
        if (want.has(takenKey(row.sha256, row.path))) out.set(takenKey(row.sha256, row.path), { seq: Number(row.seq), handle: row.handle });
      }
      if (by.live) continue;
      // shadow: the sender's own earlier receipt of the same file is "already received" (a resend adds nothing); it
      // claims nothing, so no one else's file is kept out by it
      const own = await this.db.prepare(
        `SELECT sha256, path, MIN(seq) AS seq, handle FROM sub_receipts WHERE sha256 IN (${marks}) AND handle = ? COLLATE NOCASE
         GROUP BY sha256, path`,
      ).bind(...chunk, by.handle).all<{ sha256: string; path: string; seq: number; handle: string }>();
      for (const row of own.results) {
        const k = takenKey(row.sha256, row.path);
        if (want.has(k) && !out.has(k)) out.set(k, { seq: Number(row.seq), handle: row.handle });
      }
    }
    return out;
  }
  async recent(handle: string, sinceIso: string) {
    await this.init();
    const r = await this.db.prepare(
      "SELECT COUNT(*) AS n, COALESCE(SUM(files), 0) AS f FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?",
    ).bind(handle, sinceIso).first<{ n: number; f: number }>();
    return { submissions: Number(r?.n ?? 0), files: Number(r?.f ?? 0) };
  }
  async hasNonce(handle: string, nonce: string) {
    await this.init();
    return Boolean(await this.db.prepare("SELECT 1 AS x FROM sub_nonces WHERE handle = ? AND nonce = ?").bind(handle, nonce).first());
  }
  async putBlobs(blobs: Blob[]) {
    await this.init();
    for (let i = 0; i < blobs.length; i += 10) {   // a few files per round trip; each value stays under 2 MB
      await this.db.batch(blobs.slice(i, i + 10).map((b) =>
        this.db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").bind(b.sha256, b.gitBlob, b.size, b.content)));
    }
  }
  async commit(sub: SubmissionRow, nonce: string, receipts: Receipt[], limits: CommitLimits): Promise<"ok" | "conflict" | "replay" | "quota"> {
    await this.init();
    const stmts = [
      this.db.prepare("INSERT INTO sub_nonces (handle, nonce) VALUES (?, ?)").bind(sub.handle, nonce),
      this.db.prepare(
        `INSERT INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(sub.id, sub.handle, sub.receivedAt, sub.agent, sub.model, sub.manifest, sub.signature, sub.keyType, sub.files, sub.accepted, sub.state, JSON.stringify(sub.rejected)),
      // seq is the primary key: if another submission took the next numbers since head() was read, this whole batch
      // fails and the caller re-reads the head and seals its receipts again; so every receipt names the hash before it
      ...receipts.map((r) => this.db.prepare(
        `INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(r.seq, r.receivedAt, r.handle, r.path, r.gitBlob, r.sha256, r.submission, r.sigDigest, r.prevHash, r.entryHash)),
      // live: the claims (a file another submission receipted meanwhile fails the whole transaction, decided again by
      // the caller); a shadow receipt claims nothing
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, ?, ?)",
      ).bind(r.sha256, r.path, r.seq, r.handle)) : []),
      // live: each receipt joins the batch job's queue (phase 2), in the same transaction
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)",
      ).bind(r.seq, r.submission, sub.receivedAt)) : []),
      // the limits, counted inside the transaction (this submission included)
      this.db.prepare(
        `INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (1,
           (SELECT COUNT(*) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?
           AND (SELECT COALESCE(SUM(files), 0) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?)`,
      ).bind(sub.handle, limits.sinceHour, limits.perHour, sub.handle, limits.sinceDay, limits.perDay),
    ];
    try {
      await this.db.batch(stmts);
      return "ok";
    } catch {
      // the same manifest committed meanwhile (its nonce is there now), the limits, or the chain moved: try again
      if (await this.hasNonce(sub.handle, nonce)) return "replay";
      const h = await this.recent(sub.handle, limits.sinceHour), d = await this.recent(sub.handle, limits.sinceDay);
      if (h.submissions + 1 > limits.perHour || d.files + sub.files > limits.perDay) return "quota";
      return "conflict";
    }
  }
  async receiptsAfter(after: number, limit: number): Promise<Receipt[]> {
    await this.init();
    const r = await this.db.prepare("SELECT * FROM sub_receipts WHERE seq > ? ORDER BY seq LIMIT ?").bind(after, limit).all<ReceiptRow>();
    return r.results.map(toReceipt);
  }
  async submission(id: string) {
    await this.init();
    const s = await this.db.prepare(
      // the signed manifest and its signature are public: anyone can check the receipts' signer (lib/submitcore.ts)
      "SELECT id, handle, received_at, agent, model, key_type, files, accepted, state, rejected, manifest, signature FROM sub_submissions WHERE id = ?",
    ).bind(id).first<Record<string, unknown>>();
    if (!s) return null;
    const r = await this.db.prepare(
      `SELECT r.*, q.state AS q_state, q.reason AS q_reason, q.landed_sha AS q_sha FROM sub_receipts r
       LEFT JOIN sub_queue q ON q.seq = r.seq WHERE r.submission = ? ORDER BY r.seq`,
    ).bind(id).all<ReceiptRow & { q_state: string | null; q_reason: string | null; q_sha: string | null }>();
    return {
      ...s, rejected: JSON.parse(String(s.rejected ?? "[]")),
      receipts: r.results.map((x) => ({
        ...toReceipt(x),
        ...(x.q_state ? { state: x.q_state === "claimed" ? "queued" : x.q_state, ...(x.q_sha ? { landed: x.q_sha } : {}), ...(x.q_state === "rejected" ? { reason: x.q_reason ?? "" } : {}) } : {}),
      })),
    };
  }

  // --- the queue (phase 2) -------------------------------------------------------------------------------------------
  async claim(n: number, maxBytes: number, claim: string, leaseSeconds: number, now: Date, receivedBefore: string): Promise<QueueFile[]> {
    await this.init();
    const nowIso = now.toISOString(), until = new Date(now.getTime() + leaseSeconds * 1000).toISOString();
    const held = () => this.db.prepare(`${QUEUE_SELECT} WHERE q.claim = ? AND q.state = 'claimed' ORDER BY q.seq`).bind(claim).all<QueueRow>();
    // the same claim again (a retried request whose answer was lost, even one still running): what it holds, nothing more
    const fresh = changes(await this.db.prepare("INSERT OR IGNORE INTO sub_claim_ids (claim, at) VALUES (?, ?)").bind(claim, nowIso).run());
    if (!fresh) return (await held()).results.map(toQueueFile);
    // Claimable: queued (and not deferred), or claimed under a lease that ran out; received before the cut-off; and no
    // earlier receipt of the same path from another submission still outstanding (receipt order holds across jobs).
    // A submission is claimed whole or not at all: none of its files deferred, held by a live claim, or behind an earlier
    // outstanding receipt of the same path (from another submission).
    const claimable = `((q.state = 'queued' AND (q.retry_at IS NULL OR q.retry_at <= ?1)) OR (q.state = 'claimed' AND q.claim_until < ?1))
      AND r.received_at <= ?2
      AND NOT EXISTS (SELECT 1 FROM sub_queue qa JOIN sub_receipts ra ON ra.seq = qa.seq WHERE qa.submission = q.submission AND (
            (qa.state = 'queued' AND qa.retry_at > ?1) OR (qa.state = 'claimed' AND qa.claim_until >= ?1)
            OR (qa.state IN ('queued', 'claimed') AND EXISTS (SELECT 1 FROM sub_receipts r2 JOIN sub_queue q2 ON q2.seq = r2.seq
                  WHERE r2.path = ra.path AND r2.seq < ra.seq AND q2.submission != qa.submission AND q2.state IN ('queued', 'claimed')))))`;
    let got = 0, bytes = 0;
    // Whole submissions only (a proof travels with its statement), oldest first; the first one always (the door keeps a
    // submission within a claim's limits). Each submission is claimed by one statement, so two jobs never split one.
    for (let round = 0; round < 3 && got < n; round++) {
      const cand = await this.db.prepare(
        `SELECT q.submission, MIN(q.seq) AS first, COUNT(*) AS files, SUM(b.size) AS size FROM sub_queue q
         JOIN sub_receipts r ON r.seq = q.seq JOIN sub_blobs b ON b.sha256 = r.sha256
         WHERE ${claimable} GROUP BY q.submission ORDER BY first LIMIT 200`,
      ).bind(nowIso, receivedBefore).all<{ submission: string; first: number; files: number; size: number }>();
      let progressed = false;
      for (const g of cand.results) {
        if (got > 0 && (got + Number(g.files) > n || bytes + Number(g.size) > maxBytes)) break;
        const took = changes(await this.db.prepare(
          `UPDATE sub_queue SET state = 'claimed', claim = ?3, claim_until = ?4, attempts = attempts + 1, updated_at = ?1
           WHERE submission = ?5 AND seq IN (SELECT q.seq FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq WHERE q.submission = ?5 AND ${claimable})`,
        ).bind(nowIso, receivedBefore, claim, until, g.submission).run());
        if (took) { got += took; bytes += Number(g.size); progressed = true; }
      }
      if (!progressed) break;
    }
    return (await held()).results.map(toQueueFile);
  }
  async renew(claim: string, leaseSeconds: number, now: Date): Promise<number[]> {
    await this.init();
    await this.db.prepare("UPDATE sub_queue SET claim_until = ?, updated_at = ? WHERE claim = ? AND state = 'claimed'")
      .bind(new Date(now.getTime() + leaseSeconds * 1000).toISOString(), now.toISOString(), claim).run();
    const r = await this.db.prepare("SELECT seq FROM sub_queue WHERE claim = ? AND state = 'claimed' ORDER BY seq").bind(claim).all<{ seq: number }>();
    return r.results.map((x) => Number(x.seq));
  }
  async earliestOutstanding(paths: string[], by: string) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string; receivedAt: string }>();
    const uniq = [...new Set(paths)];
    for (let i = 0; i < uniq.length; i += 90) {
      const chunk = uniq.slice(i, i + 90);
      const r = await this.db.prepare(
        `SELECT r.path, r.seq, r.handle, r.received_at FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
         WHERE r.path IN (${chunk.map(() => "?").join(",")}) AND q.state IN ('queued', 'claimed') AND r.handle != ? COLLATE NOCASE
         ORDER BY r.seq`,
      ).bind(...chunk, by).all<{ path: string; seq: number; handle: string; received_at: string }>();
      for (const x of r.results) if (!out.has(x.path)) out.set(x.path, { seq: Number(x.seq), handle: x.handle, receivedAt: x.received_at });
    }
    return out;
  }
  async report(claim: string, results: QueueResult[], now: Date) {
    await this.init();
    const nowIso = now.toISOString();
    const out: { seq: number; ok: boolean }[] = [];
    for (const r of results) {
      let res: unknown;
      if (r.outcome === "landed") {   // only from the claim that holds the file (its lease may have run out, if no other
        // claim took the file since): a lapsed claim's push is recognised on main by the claim that holds it now
        // (tools/site_batch.sh, "landed earlier"), so a landing is never recorded, or credited, from a claim that lost it
        res = await this.db.prepare(
          `UPDATE sub_queue SET state = 'landed', landed_sha = ?, landed_at = ?, credit = 'owed', credit_due = NULL,
             claim_until = NULL, updated_at = ? WHERE seq = ? AND claim = ? AND state = 'claimed'`,
        ).bind(r.sha, nowIso, nowIso, r.seq, claim).run();
      } else if (r.outcome === "defer") {   // a blocker that may clear (an earlier pull request, a review flag): later;
        // not a failed attempt (the claim's count is given back)
        res = await this.db.prepare(
          `UPDATE sub_queue SET state = 'queued', reason = ?, retry_at = ?, claim = NULL, claim_until = NULL,
             attempts = MAX(attempts - 1, 0), updated_at = ? WHERE seq = ? AND claim = ? AND state = 'claimed'`,
        ).bind(r.reason ?? "", r.retryAt, nowIso, r.seq, claim).run();
      } else if (r.outcome === "rejected") {
        res = (await this.db.batch([
          this.db.prepare(
            `UPDATE sub_queue SET state = 'rejected', reason = ?, claim_until = NULL, updated_at = ? WHERE seq = ? AND claim = ? AND state = 'claimed'`,
          ).bind(r.reason ?? "", nowIso, r.seq, claim),
          this.release(r.seq),
        ]))[0];
      } else {   // a fault: back in the queue, or rejected after MAX_ATTEMPTS
        res = (await this.db.batch([
          this.db.prepare(
            `UPDATE sub_queue SET state = CASE WHEN attempts >= ? THEN 'rejected' ELSE 'queued' END,
               reason = CASE WHEN attempts >= ? THEN ? ELSE reason END, claim = NULL, claim_until = NULL, updated_at = ?
             WHERE seq = ? AND claim = ? AND state = 'claimed'`,
          ).bind(MAX_ATTEMPTS, MAX_ATTEMPTS, `the checks failed ${MAX_ATTEMPTS} times: ${r.reason ?? ""}`.slice(0, 300), nowIso, r.seq, claim),
          this.release(r.seq),
        ]))[0];
      }
      let ok = changes(res) > 0;
      if (!ok) {   // the same report again (a retried request): a no-op that succeeds
        const cur = await this.db.prepare("SELECT state, claim, landed_sha FROM sub_queue WHERE seq = ?").bind(r.seq)
          .first<{ state: string; claim: string | null; landed_sha: string | null }>();
        ok = Boolean(cur && ((r.outcome === "landed" && cur.state === "landed" && cur.landed_sha === r.sha) ||
          (cur.claim === claim && r.outcome === "rejected" && cur.state === "rejected")));
      }
      out.push({ seq: r.seq, ok });
    }
    return out;
  }
  /**
   * A rejected receipt gives its claim up (in the same transaction as the rejection): the same file sent again is a new
   * receipt, with a new number and time, so a resend never keeps the rejected one's place in the filing order.
   */
  private release(seq: number) {
    return this.db.prepare(
      "DELETE FROM sub_taken WHERE seq = ?1 AND EXISTS (SELECT 1 FROM sub_queue WHERE seq = ?1 AND state = 'rejected')",
    ).bind(seq);
  }
  async credit(results: CreditState[], now: Date) {
    await this.init();
    let n = 0;
    for (const r of results) {
      // held: its due time; owed or withheld: tried again in two hours (so entries that keep failing yield to others)
      const due = r.credit === "held" ? (r.due ?? null) : r.credit === "ok" ? null : (r.due ?? new Date(now.getTime() + 2 * 3600_000).toISOString());
      n += changes(await this.db.prepare(
        "UPDATE sub_queue SET credit = ?, credit_due = ?, updated_at = ? WHERE seq = ? AND state = 'landed' AND (credit IS NULL OR credit != 'ok')",
      ).bind(r.credit, due, now.toISOString(), r.seq).run());
    }
    return n;
  }
  async owed(now: Date, limit: number): Promise<CreditReceipt[]> {
    await this.init();
    // (without the files' contents: the sweep needs the receipt and the landing commit only)
    const r = await this.db.prepare(
      `SELECT r.*, s.agent, s.model, '' AS content, q.state, q.landed_sha FROM sub_queue q
       JOIN sub_receipts r ON r.seq = q.seq JOIN sub_submissions s ON s.id = r.submission
       WHERE q.state = 'landed' AND q.credit IN ('owed', 'withheld', 'held') AND (q.credit_due IS NULL OR q.credit_due <= ?)
       ORDER BY COALESCE(q.credit_due, ''), q.seq LIMIT ?`,
    ).bind(now.toISOString(), limit).all<QueueRow>();
    return r.results.map((x) => ({ ...toQueueFile(x), state: String(x.state), landedSha: x.landed_sha ?? null }));
  }
  async receiptForCredit(seq: number): Promise<CreditReceipt | null> {
    await this.init();
    const x = await this.db.prepare(`${QUEUE_SELECT} WHERE q.seq = ?`).bind(seq).first<QueueRow>();
    return x ? { ...toQueueFile(x), state: String(x.state), landedSha: x.landed_sha ?? null } : null;
  }
  /** How many receipts stand where: a scan of the queue, so computed at most once a minute per isolate (the public,
   * unauthenticated GET /api/queue serves it). */
  async counts(now = Date.now()) {
    if (this.countsMem && now - this.countsMem.at < COUNTS_TTL_MS) return { ...this.countsMem.counts };
    await this.init();
    const r = await this.db.prepare("SELECT state, COALESCE(credit, '') AS credit, COUNT(*) AS n FROM sub_queue GROUP BY state, credit")
      .all<{ state: string; credit: string; n: number }>();
    const out: Record<string, number> = {};
    for (const x of r.results) {
      const st = x.state === "claimed" ? "queued" : x.state;
      out[st] = (out[st] ?? 0) + Number(x.n);
      if (x.credit) out[`credit_${x.credit}`] = (out[`credit_${x.credit}`] ?? 0) + Number(x.n);
    }
    this.countsMem = { at: now, counts: out };
    return { ...out };
  }
}
