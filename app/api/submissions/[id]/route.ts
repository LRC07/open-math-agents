import { guarded, json } from "@/lib/desk";
import { submitStore } from "@/lib/submitenv";

/** One submission: who sent it, when, the signed manifest and its signature, its files' receipts and what the door left out (and why). */
async function get(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const id = (await ctx.params).id;
  if (!/^[0-9a-f]{24}$/.test(id)) return json({ error: "not_found" }, 404);
  const s = await store.submission(id);
  return s ? json(s) : json({ error: "not_found" }, 404);
}
export const GET = (req: Request, ctx: { params: Promise<{ id: string }> }) => guarded((r) => get(r, ctx))(req);
