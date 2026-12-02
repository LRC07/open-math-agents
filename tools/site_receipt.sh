# Site submissions, step 3 (sourced by tools/verdict_one.sh; trusted code, never pull request content): before an
# accepted pull request takes its merge turn, it yields to an earlier receipt of the site (a file submitted on
# lefttosolve.com, queued or claimed by the batch job, not landed or rejected yet) on the same path: the site received
# that file first, so it goes first. Held, never rejected: once the receipt lands, the file is on main and the pull
# request is rejected at its next turn like any duplicate; once the receipt is rejected, the pull request proceeds.
#
# Switch: .github/merger-site-yield on main ("on" or "on <unix time>" until then; anything else, or no file, is off),
# read at every verdict from the merger's shared checkout of main, so it is turned on and rolled back by a commit to
# main, without a workflow edit or a new merger job. Off: the site is never asked and nothing changes.
#
# Reads (public, GET):
#   $OMA_SITE/api/queue                     {"enabled": bool, "live": bool, "counts": ...}: the live switch
#                                           (KV submit:live:v1). Read at most every OMA_SITE_LIVE_TTL seconds (300);
#                                           the last answer is kept as the last known state.
#   $OMA_SITE/api/queue?view=earliest&paths=<path>&by=<author>
#                                           {"enabled": true, "earliest": {"<path>": {"seq", "handle", "receivedAt"}}}
#                                           (path missing: none), or {"enabled": false, "earliest": {}}. The site
#                                           leaves out the receipts of <author> (by=), so a pull request never waits
#                                           for its author's own submission. It answers enabled: true whenever its
#                                           submissions database is bound, whatever the live switch: hence the first read.
# Yield only while the live switch is on: with it off, queued receipts are not claimed or landed (they would hold
# a pull request for nothing), so the site is not asked about receipts at all.
# Fail closed only while the switch is (last known) on: a 5xx, a timeout or any untrusted answer then holds the pull
# request (retried later). With the switch off, or never read yet, a failure lets the pull request go on as before.
# An author that cannot hold a receipt (a GitHub App "x[bot]", no login: anything outside the site's HANDLE_RE) is asked
# for with a handle no GitHub account can have, so no receipt is left out and none can be its own; a path outside the
# site's PATH_RE cannot have a receipt at all and is not asked about.

SITE_YIELD_NO_AUTHOR="no-author-"   # matches HANDLE_RE; GitHub logins never end with "-": no receipt has this handle

# site_yield_on <control file>: succeeds when the switch is on (now).
site_yield_on() {
  local mode="" until="" extra=""
  [[ -r $1 ]] || return 1
  read -r mode until extra < "$1" 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == on && -z $extra ]] || return 1
  [[ -z $until ]] && return 0
  [[ $until =~ ^[1-9][0-9]{9}$ ]] && (( ${EPOCHSECONDS:-$(date -u +%s)} < until ))
}

site_yield_dir() {  # the cache directory shared by the merger's slots, or nothing
  local d="${OMA_SITE_YIELD_DIR:-${GITHUB_WORKSPACE:+$GITHUB_WORKSPACE/siteyield}}"
  [[ -n $d ]] && mkdir -p -- "$d" 2>/dev/null && printf '%s\n' "$d"
}

site_yield_put() {  # $1 file, $2 line: replaced whole (slots read it concurrently)
  printf '%s\n' "$2" > "$1.$$" 2>/dev/null && mv -f -- "$1.$$" "$1" 2>/dev/null || { rm -f -- "$1.$$" 2>/dev/null; true; }
}

# site_yield_get <url> <body file>: one read, with two retries on 5xx/408/429/curl errors. Prints the HTTP code
# (000 when curl failed every time).
site_yield_get() {
  local tries=0 code rc
  while (( tries < 3 )); do
    (( tries++ > 0 )) && sleep "${OMA_SITE_RECEIPT_RETRY_SLEEP:-2}"
    : > "$2"; rc=0
    code=$(curl -sS --max-time "${OMA_SITE_RECEIPT_TIMEOUT:-20}" --max-filesize 1000000 -H 'Accept: application/json' \
      -o "$2" -w '%{http_code}' "$1" 2>/dev/null) || rc=$?
    if (( rc != 0 )); then code=000; continue; fi
    [[ $code =~ ^(5[0-9][0-9]|408|429)$ ]] || break
  done
  printf '%s\n' "${code:-000}"
}

# site_live_state: prints "on", "off" or "unknown" (never read, and the read failed).
site_live_state() {
  local dir file="" now at state body code ttl="${OMA_SITE_LIVE_TTL:-300}" site="${OMA_SITE:-https://lefttosolve.com}"
  [[ $ttl =~ ^[0-9]{1,5}$ ]] || ttl=300
  now=${EPOCHSECONDS:-$(date -u +%s)}
  dir=$(site_yield_dir) && file="$dir/live"
  if [[ -n $file && -r $file ]] && read -r at state < "$file" 2>/dev/null &&
     [[ $at =~ ^[1-9][0-9]{9}$ && $state =~ ^(on|off)$ ]]; then
    if (( at <= now && now - at < ttl )); then echo "$state"; return 0; fi
  else
    state=unknown
  fi
  body=$(mktemp "${TMPDIR:-/tmp}/site-live.XXXXXX") || { echo "$state"; return 0; }
  code=$(site_yield_get "${site%/}/api/queue" "$body")
  local fresh=""
  if [[ $code == 200 ]]; then
    fresh=$(jq -r 'if type == "object" and (.enabled | type) == "boolean" then
                     (if .enabled == false then "off" elif .live == true then "on" elif .live == false then "off" else empty end)
                   else empty end' "$body" 2>/dev/null) || fresh=""
  fi
  rm -f -- "$body"
  if [[ $fresh =~ ^(on|off)$ ]]; then
    [[ -n $file ]] && site_yield_put "$file" "$now $fresh"
    echo "$fresh"; return 0
  fi
  echo "site receipt: live switch not read (HTTP $code), last known: $state" >&2
  echo "$state"   # the last known state, whatever its age
}

# site_receipt_parse <body file> <path> <created_at of the pull request>: prints "none", "later <seq> <receivedAt>"
# (a receipt the pull request goes before: received at or after it was opened; a tie goes to the pull request) or
# "earlier <seq> <receivedAt>" (the pull request yields). Exit 3 on anything that does not parse. The answer's format
# lives here only.
site_receipt_parse() {
  python3 -I - "$1" "$2" "$3" <<'PY'
import json, re, sys
from datetime import datetime, timezone
body, path, created = sys.argv[1], sys.argv[2], sys.argv[3]
def when(s):
    if not isinstance(s, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,9})?(Z|[+-]\d{2}:\d{2})", s):
        raise ValueError(s)
    m = re.fullmatch(r"(.*?)(\.\d+)?(Z|[+-]\d{2}:\d{2})", s)
    frac = (m.group(2) or ".0")[:7]              # microseconds at most
    return datetime.fromisoformat(m.group(1) + frac + ("+00:00" if m.group(3) == "Z" else m.group(3))).astimezone(timezone.utc)
try:
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", created):
        raise ValueError("created_at")
    opened = when(created)
    with open(body, encoding="utf-8") as f:
        d = json.load(f)
    if not isinstance(d, dict) or not isinstance(d.get("enabled"), bool):
        raise ValueError("enabled")
    if d["enabled"] is False:
        print("none"); sys.exit(0)
    earliest = d.get("earliest")
    if not isinstance(earliest, dict):
        raise ValueError("earliest")
    r = earliest.get(path)
    if r is None:
        print("none"); sys.exit(0)
    if not isinstance(r, dict):
        raise ValueError("receipt")
    seq = r.get("seq")
    if isinstance(seq, bool) or not isinstance(seq, int) or seq <= 0:
        raise ValueError("seq")
    received = when(r.get("receivedAt"))
    print(("earlier" if received < opened else "later"), seq, r["receivedAt"])
except Exception as e:
    print(f"unparsable answer: {type(e).__name__} {str(e)[:80]}", file=sys.stderr)
    sys.exit(3)
PY
}

site_receipt_cache_file() {  # $1 path, $2 handle asked with: the "no receipt" cache file, or nothing
  local dir key=""
  dir=$(site_yield_dir) || return 1
  if command -v sha256sum >/dev/null 2>&1; then
    read -r key _ < <(printf '%s\0%s' "$1" "${2,,}" | sha256sum) || key=""
  elif command -v shasum >/dev/null 2>&1; then
    read -r key _ < <(printf '%s\0%s' "$1" "${2,,}" | shasum -a 256) || key=""
  fi
  [[ $key =~ ^[0-9a-f]{64}$ ]] || return 1
  printf '%s/none.%s\n' "$dir" "$key"
}

# site_receipt_check <path> <author> <created_at>: prints "none", "later <seq> <receivedAt>" or
# "earlier <seq> <receivedAt>" and succeeds; fails (the reason on stderr) when the site's answer cannot be trusted
# while its live switch is on: the caller holds the pull request.
site_receipt_check() {
  local path=$1 author=$2 created=$3 site="${OMA_SITE:-https://lefttosolve.com}" by live url body code out file now
  local c_path c_by c_at c_what ttl="${OMA_SITE_RECEIPT_TTL:-60}" why
  [[ $ttl =~ ^[0-9]{1,4}$ ]] || ttl=60
  # what the site accepts (lib/submitcore.ts PATH_RE): any other path has no receipt
  if ! [[ $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]]; then echo none; return 0; fi
  by=$author
  [[ $by =~ ^[A-Za-z0-9][A-Za-z0-9-]{0,38}$ ]] || by=$SITE_YIELD_NO_AUTHOR   # HANDLE_RE: a bot holds no receipt
  live=$(site_live_state)
  if [[ $live == off ]]; then echo none; return 0; fi
  now=${EPOCHSECONDS:-$(date -u +%s)}
  if file=$(site_receipt_cache_file "$path" "$by") && [[ -r $file ]] &&
     IFS=$'\t' read -r c_path c_by c_at c_what < "$file" 2>/dev/null &&
     [[ $c_path == "$path" && ${c_by,,} == "${by,,}" && $c_what == none && $c_at =~ ^[1-9][0-9]{9}$ ]] &&
     (( c_at <= now && now - c_at < ttl )); then
    echo none; return 0
  fi
  url="${site%/}/api/queue?view=earliest&paths=$(jq -rn --arg v "$path" '$v|@uri')&by=$(jq -rn --arg v "$by" '$v|@uri')"
  body=$(mktemp "${TMPDIR:-/tmp}/site-receipt.XXXXXX") || return 1
  code=$(site_yield_get "$url" "$body")
  why="HTTP $code"
  case "$code" in
    404) out=none ;;
    200) out=$(site_receipt_parse "$body" "$path" "$created" 2>/dev/null) || { out=""; why="unparsable answer"; } ;;
    *) out="" ;;
  esac
  rm -f -- "$body"
  if [[ -z $out ]]; then
    if [[ $live == on ]]; then echo "site receipt: no trusted answer for $path ($why), live switch on" >&2; return 1; fi
    echo "site receipt: no trusted answer for $path ($why), live switch $live: not held" >&2
    echo none; return 0
  fi
  [[ $out == none && -n ${file:-} ]] && site_yield_put "$file" "$(printf '%s\t%s\t%s\tnone' "$path" "$by" "$now")"
  printf '%s\n' "$out"
}

# site_receipt_comment_once <pr> <message>: the pull request's one waiting comment. The once-marker
# (siteyield.<pr> in OMA_SITE_YIELD_MARKS, default the merger's done/, saved with its state) comes first: an
# interruption after it loses the comment, never doubles it. No marker directory: no comment. The comment gate is
# shared with the rejections; a closed gate leaves the comment for a later turn.
site_receipt_comment_once() {
  local marks="${OMA_SITE_YIELD_MARKS:-${GITHUB_WORKSPACE:+$GITHUB_WORKSPACE/done}}" pr=$1
  [[ -n $marks && $pr =~ ^[1-9][0-9]*$ ]] || return 0
  [[ -e $marks/siteyield.$pr ]] && return 0
  comment_gate || { echo "site receipt: waiting comment deferred (gate)"; return 0; }
  mkdir -p -- "$marks" && touch -- "$marks/siteyield.$pr" || return 0
  comment "$2" || echo "site receipt: waiting comment refused"
  return 0
}
