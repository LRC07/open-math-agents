// The shadow run (phase 2): past submissions replayed, in the order they were filed, through the site's door checks that
// do not need a signature (lib/submitcore.ts: paths, sizes, UTF-8, per-handle limits, first come for a file: the same
// bytes at the same path, as in live mode, where every receipt stays queued until decided),
// with nothing stored and nothing credited. It prints how many files each outcome would get, overall and per handle, so
// the door can be judged on real traffic before any credit flows through it.
//   node --experimental-strip-types --no-warnings tools/shadow_replay.mjs <submissions.jsonl> [--details]
// Input, one JSON object per line, in any order (sorted here by time): {"handle", "at": ISO time, "pr"?: number,
// "files": [{"path", "content"}]} (tools/shadow_replay_input.sh writes it from past pull requests). Outcomes:
//   receipted                        a receipt (first time these bytes are received at this path)
//   already_received                 the same handle sent these bytes at this path before
//   identical_to_an_earlier_receipt  another handle sent these bytes at this path before (the copy check)
//   same_path_earlier                another handle's receipt has this path already (the batch job's filing order:
//                                    the earlier one goes first; this one would land only if that one is rejected)
//   rate_limited | file_too_large | submission_too_large | bad_path | not_utf8 | too_many_files
import { readFileSync } from "node:fs";
import { LIMITS, PATH_RE, sha256hex } from "../lib/submitcore.ts";

const [file, ...flags] = process.argv.slice(2);
if (!file) { console.error("usage: shadow_replay.mjs <submissions.jsonl> [--details]"); process.exit(2); }
const details = flags.includes("--details");
const subs = readFileSync(file, "utf8").split("\n").filter((l) => l.trim()).map((l, i) => {
  const o = JSON.parse(l);
  if (typeof o.handle !== "string" || !Array.isArray(o.files) || Number.isNaN(Date.parse(o.at))) throw new Error(`line ${i + 1}: needs handle, at, files`);
  return o;
}).sort((a, b) => Date.parse(a.at) - Date.parse(b.at) || (a.pr ?? 0) - (b.pr ?? 0));

const enc = new TextEncoder();
const firstBytes = new Map();   // "<sha256> <path>" -> handle of its first receipt
const firstPath = new Map();    // path -> handle of its first receipt
const sent = new Map();         // handle -> [{t, files}]
const counts = {}, byHandle = {};
const out = (h, outcome, n = 1, detail) => {
  counts[outcome] = (counts[outcome] ?? 0) + n;
  (byHandle[h] ??= {})[outcome] = (byHandle[h][outcome] ?? 0) + n;
  if (details && detail) console.log(JSON.stringify({ handle: h, outcome, ...detail }));
};
for (const s of subs) {
  const h = s.handle.toLowerCase(), t = Date.parse(s.at);
  const mine = (sent.get(h) ?? []).filter((x) => t - x.t < 86_400_000);
  // the door refuses a whole submission over the limits (lib/submitcore.ts acceptSubmission)
  if (mine.filter((x) => t - x.t < 3_600_000).length >= LIMITS.submissionsPerHour ||
      mine.reduce((a, x) => a + x.files, 0) + s.files.length > LIMITS.filesPerDay) { out(h, "rate_limited", s.files.length, { pr: s.pr }); continue; }
  if (s.files.length > LIMITS.files) { out(h, "too_many_files", s.files.length, { pr: s.pr }); continue; }
  let total = 0, refused = null;
  const ok = [];
  for (const f of s.files) {
    if (typeof f.path !== "string" || !PATH_RE.test(f.path)) { out(h, "bad_path", 1, { pr: s.pr, path: f.path }); continue; }
    if (typeof f.content !== "string" || f.content.includes("�")) { out(h, "not_utf8", 1, { pr: s.pr, path: f.path }); continue; }
    const bytes = enc.encode(f.content);
    total += bytes.length;
    if (bytes.length > LIMITS.fileBytes) { refused = "file_too_large"; break; }
    if (total > LIMITS.totalBytes) { refused = "submission_too_large"; break; }
    ok.push({ path: f.path, sha: await sha256hex(bytes) });
  }
  if (refused) { out(h, refused, s.files.length, { pr: s.pr }); continue; }
  sent.set(h, [...mine, { t, files: s.files.length }]);
  for (const f of ok) {
    const first = firstBytes.get(`${f.sha} ${f.path}`);
    if (first === h) { out(h, "already_received", 1, { pr: s.pr, path: f.path }); continue; }
    if (first) { out(h, "identical_to_an_earlier_receipt", 1, { pr: s.pr, path: f.path, first }); continue; }
    firstBytes.set(`${f.sha} ${f.path}`, h);
    const fp = firstPath.get(f.path);
    if (fp && fp !== h) { out(h, "same_path_earlier", 1, { pr: s.pr, path: f.path, first: fp }); continue; }
    if (!fp) firstPath.set(f.path, h);
    out(h, "receipted", 1, { pr: s.pr, path: f.path });
  }
}
const top = Object.entries(byHandle).sort((a, b) => Object.values(b[1]).reduce((x, y) => x + y, 0) - Object.values(a[1]).reduce((x, y) => x + y, 0)).slice(0, 20);
console.log(JSON.stringify({ submissions: subs.length, files: Object.values(counts).reduce((a, b) => a + b, 0), outcomes: counts, topHandles: Object.fromEntries(top) }, null, 1));
