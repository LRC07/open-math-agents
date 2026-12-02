import "server-only";
import { env } from "cloudflare:workers";
import { githubKeyLookup, type KeyKV } from "@/lib/submitcore";
import { D1SubmitStore, type D1Like } from "@/lib/submitstore";

/**
 * Bindings for submissions through the site. The D1 database is optional: without the SUBMISSIONS binding the
 * endpoints answer 503 submissions_not_enabled and clients send [batch] pull requests as before.
 */
let store: D1SubmitStore | null | undefined;
export function submitStore(): D1SubmitStore | null {
  if (store !== undefined) return store;
  const db = (env as unknown as { SUBMISSIONS?: D1Like }).SUBMISSIONS;
  store = db ? new D1SubmitStore(db) : null;
  return store;
}

const kv = () => (env as unknown as { DESK_KV?: KeyKV }).DESK_KV ?? null;

/**
 * The live switch (phase 2), off unless turned on: live submissions are queued for the batch job, which lands and
 * credits them. SUBMIT_LIVE in the Worker's environment ("1" on, "0" off) wins; else the KV key submit:live:v1 holds
 * {"live": true} (turned on and off without a deploy: wrangler kv key put --binding DESK_KV submit:live:v1
 * '{"live":true}'), read at most once a minute per isolate. Without the D1 binding nothing is live.
 */
let liveMem: { at: number; live: boolean } | null = null;
export async function submitLive(): Promise<boolean> {
  if (!submitStore()) return false;
  const v = (env as unknown as { SUBMIT_LIVE?: string }).SUBMIT_LIVE;
  if (v === "1" || v === "0") return v === "1";
  if (liveMem && Date.now() - liveMem.at < 60_000) return liveMem.live;
  let live = false;
  try { live = ((await kv()?.get("submit:live:v1", "json")) as { live?: unknown } | null)?.live === true; } catch { live = liveMem?.live ?? false; }
  liveMem = { at: Date.now(), live };
  return live;
}
/**
 * SUBMIT_SEQ_FLOOR (optional, a number): no receipt is issued while the log's last number is below it. Set after the
 * database is restored to an earlier state, to the last receipt number ever published, until the receipts since are put
 * back (docs/site-submissions.md); 0 or unset: no floor.
 */
export function submitSeqFloor(): number {
  const v = Number((env as unknown as { SUBMIT_SEQ_FLOOR?: string }).SUBMIT_SEQ_FLOOR ?? 0);
  return Number.isSafeInteger(v) && v > 0 ? v : 0;
}
/** The SSH keys of a GitHub account, kept in memory and DESK_KV (lib/submitcore.ts githubKeyLookup). */
export const githubKeys = githubKeyLookup(kv);
