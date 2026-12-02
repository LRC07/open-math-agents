import { guarded, json } from "@/lib/desk";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { getPrList } from "@/lib/submissions";
import { PATH_RE, HANDLE_RE, QUEUE_BODY_MAX, earliestView, parseCredits, parseResults, readLimited } from "@/lib/submitcore";
import { submitLive, submitStore } from "@/lib/submitenv";

/** A receipt is claimed only once the merger's list of open pull requests is this much newer than it: the batch job then
 * sees every pull request opened before the receipt (the filing order between the two; the listing takes minutes). */
const ORDER_MARGIN_MS = 30 * 60_000;
const LEASE_SECONDS = 3600;     // a claim's files return to the queue if the job neither lands nor rejects them by then
const MAX_FILES = 200, MAX_BYTES = 8_000_000;

/**
 * GET /api/queue: whether the site is live and how many receipts stand where (public; the counts are at most a minute
 * old, per isolate: D1SubmitStore.counts).
 * GET /api/queue?view=earliest&paths=<file>,...&by=<author>: for each file, the earliest receipt not yet landed or
 * rejected from another author (the batch job's filing order: an earlier receipt goes before a later pull request);
 * nothing while the site is not live (lib/submitcore.ts earliestView).
 */
async function get(req: Request) {
  const store = submitStore();
  const sp = new URL(req.url).searchParams;
  if (sp.get("view") === "earliest") {
    const paths = (sp.get("paths") ?? "").split(",").filter(Boolean), by = sp.get("by") ?? "";
    if (!paths.length || paths.length > 200 || !paths.every((p) => PATH_RE.test(p)) || !HANDLE_RE.test(by)) return json({ error: "bad_request" }, 400);
    return json(await earliestView(store, store ? await submitLive() : false, paths, by));
  }
  if (!store) return json({ enabled: false, live: false });
  return json({ enabled: true, live: await submitLive(), counts: await store.counts() });
}

/**
 * The batch job's side of the queue (tools/site_batch.sh), only from .github/workflows/batch-pr.yml on main, proved by
 * its GitHub OIDC token: {oidc, action, ...}
 *   claim  {n, claim}: up to n files (oldest receipt first, whole submissions), this claim's for an hour
 *   renew  {claim}: the claim's lease extended; the receipts it still holds (only those may be landed)
 *   report {claim, results: [{seq, outcome: landed|rejected|fault|defer, sha?, reason?, retryAt?}]}
 *   credit {results: [{seq, credit: ok|held|withheld|owed, due?}]}
 *   owed   {limit}: landed files whose credit is still owed (the sweep)
 */
async function post(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  // (read before the token can be checked, which it carries: so no more than a report's worth)
  const text = await readLimited(req, QUEUE_BODY_MAX);
  if (text === null) return json({ error: "too_large" }, 413);
  let b: Record<string, unknown> | null = null;
  try { b = JSON.parse(text) as Record<string, unknown> | null; } catch { b = null; }
  if (!b || typeof b !== "object" || Array.isArray(b)) return json({ error: "bad_request" }, 400);
  const claims = await verifyWorkflowToken(b.oidc);
  if (!claims || claims.workflow_ref !== `${claims.repository}/.github/workflows/batch-pr.yml@refs/heads/main`) {
    return json({ error: "unauthorized" }, 401);
  }
  const now = new Date();
  switch (b.action) {
    case "claim": {
      if (!(await submitLive())) return json({ live: false, files: [] });
      if (typeof b.claim !== "string" || !/^[A-Za-z0-9_-]{8,64}$/.test(b.claim)) return json({ error: "bad_request", hint: "claim: 8-64 [A-Za-z0-9_-]" }, 400);
      const list = await getPrList().catch(() => null);
      const at = list ? Date.parse(list.at) : NaN;
      if (!Number.isFinite(at)) return json({ live: true, files: [], note: "no list of open pull requests: nothing is claimed (filing order)" });
      const n = Math.min(MAX_FILES, Math.max(1, Math.floor(Number(b.n) || 100)));
      // receipts received before the listing began (when the merger says), else 30 minutes before it was published
      const from = list?.listedFrom ? Date.parse(list.listedFrom) : NaN;
      const cutoff = Number.isFinite(from) && from <= at ? from : at - ORDER_MARGIN_MS;
      const files = await store.claim(n, MAX_BYTES, b.claim, LEASE_SECONDS, now, new Date(cutoff).toISOString());
      return json({ live: true, claim: b.claim, leaseSeconds: LEASE_SECONDS, listAt: list!.at, files });
    }
    case "renew": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      return json({ ok: true, held: await store.renew(b.claim, LEASE_SECONDS, now) });
    }
    case "report": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      return json({ ok: true, results: await store.report(b.claim, parseResults(b.results), now) });
    }
    case "credit":
      return json({ ok: true, updated: await store.credit(parseCredits(b.results), now) });
    case "owed":
      return json({ ok: true, files: await store.owed(now, Math.min(200, Math.max(1, Math.floor(Number(b.limit) || 100)))) });
    default:
      return json({ error: "bad_request", hint: "action: claim | report | credit | owed" }, 400);
  }
}
export const GET = guarded(get);
export const POST = guarded(post);
