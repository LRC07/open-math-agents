# Site submissions: operating notes

The site takes signed submissions at `POST /api/submit` and, while its live switch is on, queues them for the batch
job (`tools/site_batch.sh`), which talks to `POST /api/queue`. The code (lib/submitcore.ts) limits each GitHub handle:
60 submissions an hour, 5,000 files a day, 8 MB per submission. It does not limit an IP address: a per-IP counter in the
Worker would cost a KV or D1 write per request, which is what it is meant to prevent. That limit is a Cloudflare rule.

## Per-IP rate limiting (a Cloudflare rule)

In the Cloudflare dashboard: the lefttosolve.com zone, Security, WAF, Rate limiting rules, Create rule.

- **Name:** site submissions per IP
- **If incoming requests match** (expression editor):
  `(http.request.uri.path eq "/api/submit" and http.request.method eq "POST") or (http.request.uri.path eq "/api/queue")`
- **With the same characteristics:** IP
- **When rate exceeds:** 20 requests per 10 seconds
- **Then take action:** Block, for 10 seconds (longer where the plan allows: 10 minutes is a good value)

Why these numbers: a contributor's client sends one submission per batch, minutes apart; the batch job makes a few calls
per claim (claim, renew per phase, report, credit) from one GitHub Actions runner. Twenty requests in ten seconds is far
above both and far below what it takes to make the site hash and store gigabytes. The Free plan allows one rate limiting
rule, with a 10-second period and a 10-second block; paid plans allow longer periods, longer blocks and more rules (then
split it: `/api/submit` at 10 per minute, `/api/queue` at 60 per minute).

What the code does without the rule, so a burst stays cheap: the signature is checked before any file is hashed (a
request not signed by a key on the handle's GitHub account hashes nothing); an unknown handle costs one GitHub read per
isolate a day (or ten minutes, for a key added since) and never a KV write; `POST /api/queue` reads at most 512 KB before
it checks the batch job's token; the public counts on `GET /api/queue` are computed at most once a minute per isolate.

## Receipt numbers after a database restore

Receipt numbers are assigned by the Worker (the last number plus one, each receipt naming the hash of the one before),
not by SQLite: `AUTOINCREMENT` would not apply, and a D1 Time Travel restore rolls back its counter too. So a restore
to an earlier state would hand the numbers issued since out again, to other files, while the old receipts are already
public (`/api/receipts`, `/r/<seq>`, mirrors) and some may be on main under `Receipt:` lines.

Two guards:

- The batch job (`tools/site_batch.sh`) stops (exit 5, nothing landed, nothing reported) when a claimed receipt's number
  already landed on main for another file or other bytes.
- `SUBMIT_SEQ_FLOOR` (a Worker variable): no receipt is issued while the log's last number is below it.

After a restore: set `SUBMIT_SEQ_FLOOR` to the last receipt number ever published (the highest of a mirror of
`/api/receipts`, and of the `Receipt:` lines on main), put the receipts since the restored state back into
`sub_receipts`, `sub_submissions`, `sub_blobs` and `sub_queue` from that mirror and the published submissions (each
receipt line is canonical, and its chain checks), then remove the variable.
