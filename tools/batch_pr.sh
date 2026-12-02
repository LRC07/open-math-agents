#!/usr/bin/env bash
# Batch pull requests (#164313, CydeWeys's follow-up): anyone may send many files in ONE pull request titled
# "[batch] ...", instead of one pull request per file. The regular pipeline skips such pull requests (check-proof.yml,
# verdict_one.sh, backlog_pass.sh, sweep_dead.py); this job (.github/workflows/batch-pr.yml) takes them:
#   - each file is checked on its own with the batch checker's own check (tools/batch_check.sh commit: the one-file
#     rules, the shortest-proof rule, the trusted lint and the Lean check in the sandbox), as a commit of main plus that
#     one file;
#   - statements first, then reductions, then proofs, each phase on top of main plus the files of the batch already
#     accepted, so a proof may travel with its own statement or reduction;
#   - every accepted file lands in ONE commit on main, with the pull request's head as second parent (GitHub marks the
#     pull request merged); a file whose prerequisite changed on main meanwhile, or that someone else landed first, is
#     left out;
#   - each landed file is credited as if it had been filed alone (tools/credit.sh, one file at a time), under its own
#     link. A proof or reduction whose statement (or reduction) came in the same batch is HELD: credited only once the
#     batch is HOLD_HOURS old (48) and its statement is not flagged in content/open_review.json or
#     content/community_review.json on main, so an easy statement and its own proof earn nothing until the statement
#     has stood review (CydeWeys, part 2). The scheduled sweep sends held credit when it becomes due;
#   - one comment lists every file with its verdict. Rejected files are not merged; they may be sent again.
# Usage: batch_pr.sh <pull request number> | --queue (every open [batch] pull request, oldest first, at most
# BATCH_QUEUE_MAX = 3) | --sweep (held credit of recent batches that became due) | --loop (open batches as they come,
# the site's queue (tools/site_batch.sh, while the site is live) and the sweeps, for BATCH_LOOP_MINUTES).
# Needs: REPO GH_TOKEN, WS (a sparse checkout of main with tools data reductions statements and full history, which this
# job moves), BC (work dir), and for the Lean check OMA_FC ELAN_HOME (as the batch checker). Optional: LANES (checks run
# at once, 2), BATCH_MAX (files, 200), HOLD_HOURS (48), DRY_RUN=1 (check and report only), CREDIT_ONLY=1 (send the
# credit of a batch already on main again; the site records each file under its own link, so sending again is safe),
# CHECK (the checker, default this checkout's tools/batch_check.sh).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
LANES="${LANES:-2}"; BATCH_MAX="${BATCH_MAX:-200}"; DRY_RUN="${DRY_RUN:-0}"; CREDIT_ONLY="${CREDIT_ONLY:-0}"
HOLD_HOURS="${HOLD_HOURS:-48}"; SWEEP="${SWEEP:-0}"
case "${1:-}" in
  --queue)  # every open [batch] pull request, oldest first (one search call), each in its own run of this script
    timeout 60 gh api -X GET search/issues -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\"" -f sort=created \
      -f order=asc -f per_page=30 --jq '.items[] | select(.title | test("^\\s*\\[batch\\]"; "i")) | .number' > "$BC.queue" 2>/dev/null ||
      { echo "cannot list open batches" >&2; exit 1; }
    head -n "${BATCH_QUEUE_MAX:-3}" "$BC.queue" | while read -r n; do BC="$BC.$n" bash "$0" "$n" || true; done
    exit 0 ;;
  --loop)  # batches as they come (tools/oma.sh sends them by itself): every open batch, oldest first, for
           # BATCH_LOOP_MINUTES, then the workflow starts itself again; the held credit that became due every
           # BATCH_SWEEP_MINUTES (that became due in the last day). A batch left open (a fault, a push GitHub refused, an updated head) is tried again after
           # BATCH_RETRY_MINUTES. Landings are at least BATCH_PUSH_GAP seconds apart, across jobs too (the last batch
           # commit on main): every push to main costs GitHub work on every open pull request. With BATCH_SHARDS jobs at
           # once, this one takes the batches whose number modulo BATCH_SHARDS is BATCH_SHARD; shard 0 also sweeps.
    end=$(( $(date +%s) + ${BATCH_LOOP_SECONDS:-$(( ${BATCH_LOOP_MINUTES:-200} * 60 ))} ))
    export BATCH_PUSH_GAP="${BATCH_PUSH_GAP:-150}" BATCH_PUSH_STAMP="$BC.last-push" BATCH_MOVED_DIR="$BC.moved"
    # the sweep (credit still owed, see --sweep) at the start and then every BATCH_SWEEP_MINUTES, in shard 0
    last_sweep=0
    maybe_sweep() {
      (( shard == 0 && $(date +%s) < end && $(date +%s) - last_sweep >= ${BATCH_SWEEP_MINUTES:-120} * 60 )) || return 0
      last_sweep=$(date +%s)
      SWEEP_DEADLINE=$end bash "$0" --sweep || true
      [[ ! -f $ROOT/tools/site_batch.sh ]] || BC="$BC.site-sweep" bash "$ROOT/tools/site_batch.sh" --sweep || true   # the site's receipts (nothing unless live)
    }
    declare -A tried=()
    # Checked batches land together: one push for up to BATCH_GROUP_MAX of them, at the latest BATCH_GROUP_WAIT seconds
    # after the first was checked, and at the end of every pass.
    group=(); group_since=0
    land_group() {
      (( ${#group[@]} )) || return 0
      bash "$0" --land-group "${group[@]}" || true
      group=(); group_since=0
    }
    shards=${BATCH_SHARDS:-1} shard=${BATCH_SHARD:-0}
    [[ $shards =~ ^[1-9][0-9]*$ && $shard =~ ^[0-9]+$ ]] && (( shard < shards )) || { echo "bad BATCH_SHARD/BATCH_SHARDS" >&2; exit 2; }
    while (( $(date +%s) < end )); do
      maybe_sweep
      list_open_batches "$BC.queue" 2>/dev/null || : > "$BC.queue"
      # every open batch's files (one git fetch), for the filing order between batches: an earlier batch from someone
      # else with the same file goes first. Unreadable: the batches of this pass wait (BATCH_OPEN_PATHS=unavailable).
      export BATCH_OPEN_PATHS="$BC.open-paths"
      build_open_paths "$BC.queue" "$BC.open-paths" || BATCH_OPEN_PATHS=unavailable
      did=0; declare -A this_pass=()
      while read -r n author _opened; do
        [[ $n =~ ^[1-9][0-9]*$ ]] && (( n % shards == shard )) || continue
        (( $(date +%s) - ${tried[$n]:-0} >= ${BATCH_RETRY_MINUTES:-20} * 60 )) || continue
        # one batch per author per pass: many batches from one author cannot hold up everyone else's
        [[ -z ${author:-} || -z ${this_pass[${author,,}]:-} ]] || continue
        [[ -z ${author:-} ]] || this_pass[${author,,}]=1
        (( $(date +%s) < end )) || break
        maybe_sweep   # between batches too: a busy shard 0 still sweeps
        tried[$n]=$(date +%s); did=1
        rm -rf "$BC.$n"; rc=0; BC="$BC.$n" BATCH_DEFER=1 bash "$0" "$n" || rc=$?
        if (( rc == 10 )); then group+=("$n"); (( group_since )) || group_since=$(date +%s); fi   # checked: lands with the group
        if (( ${#group[@]} >= ${BATCH_GROUP_MAX:-8} )) || { (( ${#group[@]} )) && (( $(date +%s) - group_since >= ${BATCH_GROUP_WAIT:-300} )); }; then
          land_group
        fi
      done < "$BC.queue"
      land_group
      # the site's queue (submissions received by the site, tools/site_batch.sh): one claim per pass in every shard
      # (claims never overlap); a quick no when the site is not live
      if (( $(date +%s) < end )) && [[ -f $ROOT/tools/site_batch.sh ]]; then
        rm -rf "$BC.site"; BC="$BC.site" bash "$ROOT/tools/site_batch.sh" 2> "$BC.site.log"; src=$?
        grep -q 'landed [1-9]' "$BC.site.log" 2>/dev/null && did=1
        cat "$BC.site.log" >&2; (( src == 0 )) || true
      fi
      (( did )) || sleep "${BATCH_IDLE_SLEEP:-120}"
    done
    land_group
    exit 0 ;;
  --land-group)  # batches the loop checked (their saved state in $BC.<n>) land in ONE push: each one's commit (the head
                 # as second parent, as alone) on top of the one before; then each is credited and reported as alone
    shift; (( $# )) || exit 0
    members=(); merged=0; attempts=0; gap_waits=0; tried_tip=""; nothing=0
    : > "$BC.group.log"
    while (( attempts < 20 )); do
      attempts=$(( attempts + 1 ))
      git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
      live=$(git -C "$WS" rev-parse refs/batch/main)
      # a push GitHub took without answering: the last attempt's chain is on main already
      if [[ -n $tried_tip ]] && git -C "$WS" merge-base --is-ancestor "$tried_tip" "$live"; then merged=1; break; fi
      w=$(gap_wait_for "$live")
      if (( w > 0 && gap_waits < 40 )); then
        echo "$(date -u +%H:%M:%S) push gap: the group lands in ${w}s" >&2; gap_waits=$(( gap_waits + 1 )); attempts=$(( attempts - 1 )); sleep "$w"; continue
      fi
      tip=$live; members=(); chainf="$BC.group.paths"; : > "$chainf"
      for n in "$@"; do
        out=$(BATCH_LAND_ONE="$live $tip $chainf" BC="$BC.$n" bash "$0" "$n" 2>> "$BC.group.log") || { echo "#$n: not planned" >&2; continue; }
        if [[ $out =~ ^[0-9a-f]{40}$ ]]; then tip=$out; members+=("$n:$out"); else echo "#$n: nothing lands (${out:0:80})" >&2; fi
      done
      (( ${#members[@]} )) || { nothing=1; break; }   # nothing of the group lands (no chain: every reason is the member's own)
      tried_tip=$tip
      auth=()
      [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
      if out=$(timeout -k 5 150 git -C "$WS" "${auth[@]}" push -q origin "$tip:refs/heads/main" 2>&1) ||
         [[ $(timeout 15 git -C "$WS" ls-remote --refs origin refs/heads/main 2>/dev/null | cut -f1) == "$tip" ]]; then
        merged=1; break
      fi
      echo "$(date -u +%H:%M:%S) group push $attempts refused: $(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | cut -c1-200)" >&2
      if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then
        sleep $(( 1 + RANDOM % 3 ))   # another push landed first: again at once on the new main
      else
        sleep $(( 5 + 5 * (attempts % 4) ))   # GitHub failing: a little longer
      fi
    done
    (( merged )) && [[ -n ${BATCH_PUSH_STAMP:-} ]] && date +%s > "$BATCH_PUSH_STAMP"
    echo "$(date -u +%H:%M:%S) group of ${#@}: ${#members[@]} landed in one push (merged=$merged)" >&2
    for n in "$@"; do
      d="$BC.$n"; c=""
      for m in "${members[@]}"; do [[ ${m%%:*} == "$n" ]] && c=${m#*:}; done
      if [[ -s $d/land.try.sh ]]; then cp "$d/land.try.sh" "$d/land.sh"; else : > "$d/land.sh"; fi
      if (( merged )) && [[ -n $c ]]; then echo "MERGED=$c" >> "$d/land.sh"
      elif grep -qx 'HEAD_MOVED=1' "$d/land.sh"; then :   # left open: its head moved, or it was closed
      elif (( nothing )) && grep -qx 'NOTHING_LEFT=1' "$d/land.sh"; then :   # nothing of it can land: reported, closed
      else echo "PUSH_FAILED=1" >> "$d/land.sh"; fi   # not landed (the push failed): left open, tried again later
      BC="$d" BATCH_RESUME=1 bash "$0" "$n" || true
    done
    exit 0 ;;
  --sweep)  # credit still owed: every batch of the last week (HOLD_HOURS + 7 days) without its "paid" marker
            # (refs/batch-credit/paid/<PR>, written once all its credit went through). A batch marked
            # refs/batch-credit/ok/<PR>/<due> (credited at merge but for held files) is visited once that time has come,
            # for the held files only.
    git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { echo "cannot fetch main" >&2; exit 1; }
    markers=$(timeout 60 git -C "$WS" ls-remote origin 'refs/batch-credit/*') || { echo "cannot read the credit markers" >&2; exit 1; }
    now=$(date +%s)
    git -C "$WS" log --first-parent --since="$(( HOLD_HOURS + 168 )) hours ago" --format='%ct %s' refs/batch/main |
      while read -r ct subject; do
        n=$(sed -nE 's/^\[batch\] [0-9]+ files from @[^ ]+ \(#([0-9]+)\)$/\1/p' <<< "$subject")
        [[ $n =~ ^[1-9][0-9]*$ ]] || continue
        grep -qE "[[:space:]]refs/batch-credit/paid/$n\$" <<< "$markers" && continue
        # ok/<PR>/<due>: credited at merge but for held files, the earliest due then (the latest marker counts)
        due=$(sed -nE "s#.*[[:space:]]refs/batch-credit/ok/$n/([0-9]+)\$#\1#p" <<< "$markers" | sort -n | tail -1)
        ok=0; [[ -n $due ]] && ok=1
        (( ok && due > now )) && continue   # nothing of it is due yet
        printf '%s %s\n' "$n" "$ok"
      done | sort -un -k1,1 |
      while read -r n ok; do
        (( $(date +%s) < ${SWEEP_DEADLINE:-9999999999} )) || break   # the loop's end
        BC="$BC.$n" CREDIT_ONLY=1 SWEEP=1 SWEEP_SKIP_NONHELD=$ok bash "$0" "$n" || true
      done
    exit 0 ;;
esac
PR="${1:?pull request number, --queue or --sweep}"
[[ $PR =~ ^[1-9][0-9]*$ ]] || { echo "bad pull request number" >&2; exit 2; }
CHECK="${CHECK:-$ROOT/tools/batch_check.sh}"
G=(git -C "$WS")
mkdir -p "$BC" || exit 1
log() { echo "$(date -u +%H:%M:%S) $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
# In the loop a batch is checked and its state saved (BATCH_DEFER: exit 10), planned onto its group's chain
# (BATCH_LAND_ONE="<main> <parent> <paths file>": prints its commit), then credited and reported (BATCH_RESUME).
DEFER=${BATCH_DEFER:-0}; LAND_ONE=${BATCH_LAND_ONE:-}; RESUME=${BATCH_RESUME:-0}
SAVED=0; [[ -z $LAND_ONE && $RESUME == 0 ]] || SAVED=1

# --- who and what ----------------------------------------------------------------------------------------------------
source "$ROOT/tools/gh_get.sh" || die "cannot load gh_get.sh"
if (( SAVED )); then
  source "$BC/state.sh" || die "no saved checks for #$PR"
else
gh_get "repos/$REPO/pulls/$PR" "$BC/pr.json" '
  type == "object" and (.state | type == "string") and (.title | type == "string") and
  (.user.login | type == "string") and (.base.ref | type == "string") and
  (.head.sha | type == "string" and test("^[0-9a-f]{40}$"))' || die "cannot read pull request #$PR"
STATE=$(jq -r .state "$BC/pr.json"); BASE=$(jq -r .base.ref "$BC/pr.json"); HEAD_SHA=$(jq -r .head.sha "$BC/pr.json")
AUTHOR=$(jq -r .user.login "$BC/pr.json"); TITLE=$(jq -r .title "$BC/pr.json")
[[ $BASE == main && ( $STATE == open || $CREDIT_ONLY == 1 ) ]] || die "#$PR is not an open pull request into main" 3
[[ $TITLE =~ ^[[:space:]]*\[[Bb][Aa][Tt][Cc][Hh]\] ]] || die "#$PR is not titled [batch] ..." 3

# --- the files -------------------------------------------------------------------------------------------------------
"${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" "+refs/pull/$PR/head:refs/batch/head" ||
  die "cannot fetch main and the pull request's head"
[[ $("${G[@]}" rev-parse refs/batch/head) == "$HEAD_SHA" ]] || die "the pull request's head moved while it was read" 3
START=$("${G[@]}" rev-parse refs/batch/main)
MB=$("${G[@]}" merge-base "$START" "$HEAD_SHA") || die "the pull request shares no history with main"
declare -a PATHS=() STATUS=() KIND=() VERDICT=() REASON=() BLOB=()
while IFS= read -r -d '' st && IFS= read -r -d '' path; do
  PATHS+=("$path"); STATUS+=("$st"); BLOB+=(""); KIND+=(""); VERDICT+=(""); REASON+=("")
done < <("${G[@]}" diff --name-status --no-renames -z "$MB" "$HEAD_SHA")
N=${#PATHS[@]}
(( N > 0 || CREDIT_ONLY )) || die "#$PR changes no file" 3   # a credit-only run reads the batch commit on main instead
if (( N > BATCH_MAX )); then
  TOO_MANY=1
else
  TOO_MANY=0
  for (( i = 0; i < N; i++ )); do
    p=${PATHS[$i]} s=${STATUS[$i]}
    if [[ $p =~ $SUB_RE ]] && { [[ $s == A ]] || [[ $s == M && $p == proofs/* ]]; }; then
      KIND[$i]=${p%%/*}
      BLOB[$i]=$("${G[@]}" rev-parse "$HEAD_SHA:$p") || { VERDICT[$i]=rejected; REASON[$i]="could not read the file"; }
    else
      VERDICT[$i]=rejected
      REASON[$i]="not a submission: only new files under proofs/, reductions/ or statements/ (letters, digits, _ . - only), or a shorter version of a proof on main"
    fi
  done
fi

# --- filing order (as the merger: the oldest open pull request for a problem goes first) ------------------------------
# A file of this batch whose problem an EARLIER open pull request from another author is waiting with (not rejected)
# is not merged from this batch: single pull requests from the site's list of open pull requests (the merger publishes
# it every 15 minutes; /api/pending?view=earliest), other batches from the loop's map (BATCH_OPEN_PATHS). If either
# cannot be read, nothing is checked now: the batch is tried again later. (Otherwise a copy of someone's open pull
# request sent in a batch would land first and take its credit.)
if (( ! TOO_MANY && ! CREDIT_ONLY )); then
  # the open batches: the loop's map, or built here (a maintainer's run of one batch)
  if [[ -z ${BATCH_OPEN_PATHS:-} ]]; then
    list_open_batches "$BC/open-queue" && build_open_paths "$BC/open-queue" "$BC/open-paths" ||
      die "cannot read the open batches (filing order): tried again later" 4
    BATCH_OPEN_PATHS="$BC/open-paths"
  fi
  [[ $BATCH_OPEN_PATHS != unavailable && -r $BATCH_OPEN_PATHS ]] || die "cannot read the open batches (filing order): tried again later" 4
  # the single pull requests: the site's list, taken after this batch was opened (a pull request opened before the batch
  # is then on it); older, and the batch waits for the next one (the merger publishes it every 15 minutes)
  : > "$BC/earliest.tsv"
  # The list is published when the merger's listing ends, which takes minutes: it must be ORDER_MARGIN (30 min) newer
  # than the batch, so that its listing began after the batch was opened.
  t=$(jq -r '.created_at // empty' "$BC/pr.json"); [[ -n $t ]] && opened=$(date -u -d "$t" +%s 2>/dev/null) || die "cannot read when #$PR was opened" 4
  by_q=$(jq -rn --arg a "$AUTHOR" '$a | @uri')
  ask_site() {  # $1: paths, comma-joined and encoded
    local json as_of t
    if [[ -n ${BATCH_ORDER_FILE:-} ]]; then json=$(cat "$BATCH_ORDER_FILE") || die "cannot read BATCH_ORDER_FILE" 4
    else
      json=$(curl -sS -m 30 --fail "${OMA_SITE:-https://lefttosolve.com}/api/pending?view=earliest&paths=$1&by=$by_q") ||
        die "cannot read the site's list of open pull requests (filing order): tried again later" 4
    fi
    t=$(jq -r '.asOf // empty' <<< "$json"); [[ -n $t ]] && as_of=$(date -u -d "$t" +%s 2>/dev/null) ||
      die "the site's list of open pull requests has no time (filing order): tried again later" 4
    # listedFrom (when the merger says when its listing began): every pull request opened before then is listed
    t=$(jq -r '.listedFrom // empty' <<< "$json")
    if [[ -n $t ]] && from=$(date -u -d "$t" +%s 2>/dev/null) && (( from <= as_of )); then   # (never later than the list)
      (( from >= opened )) || die "the site's list of open pull requests began before #$PR was opened: tried again later" 4
    else
      (( as_of >= opened + ${ORDER_MARGIN:-1800} )) || die "the site's list of open pull requests is not yet newer than #$PR: tried again later" 4
    fi
    jq -r '.earliest | to_entries[] | [.key, (.value.pr | tostring), .value.by] | @tsv' <<< "$json" >> "$BC/earliest.tsv" ||
      die "the site's list of open pull requests is unreadable (filing order): tried again later" 4
    # submissions received by the site and still in its queue (phase 2): an earlier receipt from another author goes
    # first. A site without the queue (404) has none.
    if [[ -n ${BATCH_RECEIPTS_FILE:-} ]]; then cp "$BATCH_RECEIPTS_FILE" "$BC/receipts.json" || die "cannot read BATCH_RECEIPTS_FILE" 4
    else
      code=$(curl -sS -m 30 -o "$BC/receipts.json" -w '%{http_code}' "${OMA_SITE:-https://lefttosolve.com}/api/queue?view=earliest&paths=$1&by=$by_q" 2>/dev/null) || code=000
      [[ $code == 404 ]] && echo '{"earliest": {}}' > "$BC/receipts.json"
      [[ $code == 200 || $code == 404 ]] || die "cannot read the site's queue (filing order): tried again later" 4
    fi
    # (a site that is not live has no queue that lands anything: its receipts hold nothing back, whatever it lists)
    jq -r 'if .live == false then empty else ((.earliest // {}) | to_entries[] | [.key, (.value.seq | tostring), .value.handle, .value.receivedAt] | @tsv) end' "$BC/receipts.json" >> "$BC/receipts.tsv" ||
      die "the site's queue is unreadable (filing order): tried again later" 4
  }
  : > "$BC/receipts.tsv"
  q=""; nq=0
  for (( i = 0; i < N; i++ )); do   # queries of at most ~6,000 characters (Cloudflare refuses URLs over 16 KB)
    [[ -n ${KIND[$i]} && -z ${VERDICT[$i]} ]] || continue
    enc=$(jq -rn --arg p "${PATHS[$i]}" '$p | @uri')
    if (( nq > 0 && ( ${#q} + ${#enc} > 6000 || nq >= 200 ) )); then ask_site "$q"; q=""; nq=0; fi
    q="${q:+$q,}$enc"; nq=$(( nq + 1 ))
  done
  (( nq == 0 )) || ask_site "$q"
  me=${AUTHOR,,}
  for (( i = 0; i < N; i++ )); do
    [[ -n ${KIND[$i]} && -z ${VERDICT[$i]} ]] || continue
    p=${PATHS[$i]}; e_pr=""; b_pr=""
    read -r e_pr e_by < <(awk -F'\t' -v p="$p" '$1 == p { print $2, $3; exit }' "$BC/earliest.tsv") || true
    if [[ $e_pr =~ ^[0-9]+$ ]] && (( e_pr < PR )); then
      VERDICT[$i]=rejected; REASON[$i]="an earlier open pull request from another author (#$e_pr) is waiting with this problem: it goes first. Send this file again if that one is not merged"
      continue
    fi
    read -r r_seq r_at < <(awk -F'\t' -v p="$p" -v me="$me" '$1 == p && tolower($3) != me { print $2, $4; exit }' "$BC/receipts.tsv") || true
    if [[ ${r_seq:-} =~ ^[0-9]+$ ]] && r_t=$(date -u -d "$r_at" +%s 2>/dev/null) && (( r_t < opened )); then
      VERDICT[$i]=rejected; REASON[$i]="an earlier submission received by the site (receipt $r_seq) has this file: it goes first. Send this file again if that one is not merged"
      unset r_seq r_at; continue
    fi
    unset r_seq r_at
    b_pr=$(awk -F'\t' -v p="$p" -v pr="$PR" -v me="$me" '$1 == p && $2 + 0 < pr + 0 && tolower($3) != me { print $2; exit }' "$BATCH_OPEN_PATHS") ||
      die "cannot read the open batches (filing order): tried again later" 4
    if [[ $b_pr =~ ^[0-9]+$ ]]; then
      VERDICT[$i]=rejected; REASON[$i]="an earlier open batch from another author (#$b_pr) has this file: it goes first. Send this file again if that one does not merge it"
    fi
  done
fi
fi   # (not SAVED)

# --- checks, one phase per kind --------------------------------------------------------------------------------------
# A commit of $1 plus the files whose indexes follow (their blobs at the paths they have in the pull request).
with_files() {
  local base=$1; shift
  local idx tree
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$base" || { rm -f "$idx"; return 1; }
  for i in "$@"; do
    GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "100644,${BLOB[$i]},${PATHS[$i]}" || { rm -f "$idx"; return 1; }
  done
  tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"
  printf '%s\n' "$tree"
}
check_one() {  # $1 index, $2 phase tip; writes $BC/v.<index>.json
  local i=$1 tip=$2 tree commit out
  tree=$(with_files "$tip" "$i") &&
    commit=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$tip" \
      -m "batch #$PR: ${PATHS[$i]}") || { echo '{"verdict":"fault","reason":"could not build the check commit"}' > "$BC/v.$i.json"; return; }
  out=$(BC="$BC" WS="$WS" bash "$CHECK" commit "$BC/w.$i" "$PR" "$commit" 2> "$BC/check.$i.log" | tail -n 1)
  [[ -n $out ]] || out='{"verdict":"fault","reason":"the checker printed no verdict"}'
  printf '%s\n' "$out" > "$BC/v.$i.json"
  rm -rf "$BC/w.$i"
}
TIP=$START
if (( ! TOO_MANY && ! CREDIT_ONLY && ! SAVED )); then
  for kind in statements reductions proofs; do
    todo=()
    for (( i = 0; i < N; i++ )); do [[ ${KIND[$i]} == "$kind" && -z ${VERDICT[$i]} ]] && todo+=("$i"); done
    (( ${#todo[@]} )) || continue
    # The checker reads main from $WS (its HEAD and its tools, data, reductions, statements): main plus this batch so far.
    "${G[@]}" checkout -q -f --detach "$TIP" || die "cannot check out $TIP in $WS"
    log "$kind: ${#todo[@]} files on $TIP"
    running=0
    for i in "${todo[@]}"; do
      check_one "$i" "$TIP" &
      running=$(( running + 1 ))
      if (( running >= LANES )); then wait -n; running=$(( running - 1 )); fi
    done
    wait
    # A fault, a timeout or a memory failure may come from the checks sharing the runner: once more, alone.
    for i in "${todo[@]}"; do
      if jq -e '.verdict == "fault" or ((.reason // "") | test("timed? ?out|time limit|memory|resources|killed"; "i"))' \
          "$BC/v.$i.json" >/dev/null 2>&1; then
        log "${PATHS[$i]}: again, alone"; check_one "$i" "$TIP"
      fi
    done
    accepted=()
    for i in "${todo[@]}"; do
      VERDICT[$i]=$(jq -r '.verdict // "fault"' "$BC/v.$i.json" 2>/dev/null || echo fault)
      REASON[$i]=$(jq -r '.reason // ""' "$BC/v.$i.json" 2>/dev/null | tr '\n' ' ' | cut -c1-300)
      [[ ${VERDICT[$i]} == accepted ]] && accepted+=("$i")
      log "${PATHS[$i]}: ${VERDICT[$i]} ${REASON[$i]}"
    done
    if (( ${#accepted[@]} )); then
      tree=$(with_files "$TIP" "${accepted[@]}") &&
        TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$TIP" -m "batch #$PR: $kind") ||
        die "cannot build the $kind phase"
    fi
  done
fi



# --- land the accepted files -----------------------------------------------------------------------------------------
index_of() { local q=$1 j; for (( j = 0; j < N; j++ )); do [[ ${PATHS[$j]} == "$q" ]] && { echo "$j"; return 0; }; done; return 1; }
MERGED=""; PUSH_FAILED=0; HEAD_MOVED=0; NOTHING_LEFT=0; declare -a LANDED=() NEWPRE=()
accepted_any=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted ]] && accepted_any=1; done
# The pull request must still be open at the head that was checked (a contributor may update it meanwhile): read once
# before landing (and again after ten attempts), not on every attempt; main moves every minute or two here, and each
# attempt is kept short so it lands between other pushes.
head_still_checked() {
  local t
  for t in 1 2 3; do
    if gh_get "repos/$REPO/pulls/$PR" "$BC/pr.now.json" 'type == "object" and (.head.sha | type == "string")'; then
      jq -e --arg h "$HEAD_SHA" '.state == "open" and .head.sha == $h' "$BC/pr.now.json" >/dev/null && return 0
      HEAD_MOVED=1; return 1
    fi
    sleep 10
  done
  return 2   # unreadable: not landed without seeing the head
}
# Which accepted files land on main as fetched ($1), in phase order: a file lands only if its statement or reduction is
# on main unchanged since the checks, or lands with it in this batch (so leaving out a reduction leaves out the proofs
# of its steps too); with $2, a file listing what earlier batches of the same push land, those paths are left out.
declare -A LAND=(); FLAGS_UNKNOWN=0
plan_landing() {
  local live=$1 chain=${2:-/dev/null} changed kind i p pre j
  changed=$("${G[@]}" diff --name-only "$START" "$live")
  LANDED=(); NEWPRE=(); LAND=()
  for kind in statements reductions proofs; do
    for (( i = 0; i < N; i++ )); do
      [[ ${KIND[$i]} == "$kind" && ${VERDICT[$i]} == accepted ]] || continue
      p=${PATHS[$i]}
      if grep -qxF -- "$p" <<< "$changed"; then
        VERDICT[$i]=rejected; REASON[$i]="landed on main from another pull request while this batch was checked"; continue
      fi
      if grep -qxF -- "$p" "$chain" 2>/dev/null; then
        VERDICT[$i]=rejected; REASON[$i]="another batch landing in the same push has this file"; continue
      fi
      # As the merger: a new proof of a statement flagged in review is not merged while the flag stands. Flags that
      # cannot be read: nothing of this batch lands now (FLAGS_UNKNOWN), it is tried again.
      if [[ $p == proofs/* && ${STATUS[$i]} == A ]]; then
        flagged_on "$live" "$(basename "$p" .lean)"; fr=$?
        if (( fr == 2 )); then FLAGS_UNKNOWN=1; LANDED=(); return 0; fi
        if (( fr == 0 )); then
          VERDICT[$i]=rejected; REASON[$i]="its statement is flagged in review (content/open_review.json or community_review.json): send it again once the flag is resolved"; continue
        fi
      fi
      if pre=$(prerequisite_of "$p"); then
        if [[ -n ${LAND[$pre]:-} ]]; then NEWPRE[$i]=1
        elif j=$(index_of "$pre"); then
          VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this batch was not merged"; continue
        elif "${G[@]}" cat-file -e "$START:$pre" 2>/dev/null; then
          if grep -qxF -- "$pre" <<< "$changed" || ! "${G[@]}" cat-file -e "$live:$pre" 2>/dev/null; then
            VERDICT[$i]=rejected; REASON[$i]="$pre changed on main while this batch was checked: send this file again"; continue
          fi
        fi   # no such file: a statement of the imported catalogue (FormalConjectures), which the lint checked
      fi
      LANDED+=("$i"); LAND[$p]=1
    done
  done
}
batch_commit() {  # $1 parent: the commit of the landed files on it, the pull request's head as second parent
  local tree msg
  tree=$(with_files "$1" "${LANDED[@]}") || return 1
  msg=$(printf '[batch] %d files from @%s (#%s)\n\n' "${#LANDED[@]}" "$AUTHOR" "$PR"; for i in "${LANDED[@]}"; do printf '%s\n' "${PATHS[$i]}"; done)
  "${G[@]}" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
    commit-tree "$tree" -p "$1" -p "$HEAD_SHA" -m "$msg"
}
if (( DEFER && accepted_any && ! DRY_RUN && ! CREDIT_ONLY && ! SAVED )); then
  declare -p PATHS STATUS KIND VERDICT REASON BLOB N TOO_MANY START HEAD_SHA AUTHOR TITLE MB > "$BC/state.sh" || die "cannot save the checks"
  log "#$PR checked: it lands with the loop's next group"
  exit 10
fi
if [[ -n $LAND_ONE ]]; then   # one member of a group: its commit on the chain so far, for --land-group
  read -r L_LIVE L_PARENT L_CHAIN <<< "$LAND_ONE"
  rm -f "$BC/land.try.sh"
  C=""
  head_still_checked; hs=$?   # still open, at the head that was checked
  if (( hs == 2 )); then log "#$PR: could not be read"; echo none; exit 0; fi   # not landed this time: left open
  if (( hs == 1 )); then log "#$PR: closed, or its head moved since the checks"
  else
    plan_landing "$L_LIVE" "$L_CHAIN"
    if (( FLAGS_UNKNOWN )); then log "#$PR: the review flags could not be read: not landed this time"; echo none; exit 0; fi
    if (( ${#LANDED[@]} )); then
      C=$(batch_commit "$L_PARENT") || die "cannot commit the batch"
      for i in "${LANDED[@]}"; do printf '%s\n' "${PATHS[$i]}" >> "$L_CHAIN"; done
    else NOTHING_LEFT=1; fi
  fi
  { declare -p VERDICT REASON LANDED NEWPRE; printf 'NOTHING_LEFT=%s\nHEAD_MOVED=%s\n' "$NOTHING_LEFT" "$HEAD_MOVED"; } > "$BC/land.try.sh"
  echo "${C:-none}"
  exit 0
fi
if (( RESUME )); then source "$BC/land.sh" || die "no landing record for #$PR"; fi
if (( accepted_any && ! DRY_RUN && ! CREDIT_ONLY && ! SAVED )); then
  head_still_checked; hs=$?
  for (( try = 1; try <= 20 && hs == 0; try++ )); do
    if (( try == 11 )); then head_still_checked || break; fi
    # The head again before every attempt, through git (fast here, unlike the API): a pull request updated meanwhile
    # is neither landed nor closed on the old verdicts.
    cur=$(timeout 20 "${G[@]}" ls-remote origin "refs/pull/$PR/head" 2>/dev/null | cut -f1)
    if [[ -z $cur ]]; then sleep 5; continue; fi
    if [[ $cur != "$HEAD_SHA" ]]; then HEAD_MOVED=1; break; fi
    "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
    LIVE=$("${G[@]}" rev-parse refs/batch/main)
    # --loop: landings at least BATCH_PUSH_GAP apart, across jobs too (main's last batch commit), checked again before
    # every attempt (a waiting attempt is not counted)
    gap_wait=$(gap_wait_for "$LIVE")
    if (( gap_wait > 0 && ${gap_waits:-0} < 40 )); then
      log "push gap: landing in ${gap_wait}s"; gap_waits=$(( ${gap_waits:-0} + 1 )); try=$(( try - 1 ))
      sleep "$gap_wait"; continue
    fi
    plan_landing "$LIVE"
    if (( FLAGS_UNKNOWN )); then
      FLAGS_UNKNOWN=0; log "the review flags could not be read: again"; sleep $(( 5 + 5 * (try % 4) )); continue
    fi
    (( ${#LANDED[@]} )) || { NOTHING_LEFT=1; break; }
    C=$(batch_commit "$LIVE") || die "cannot commit the batch"
    auth=()
    [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
    if out=$(timeout -k 5 150 "${G[@]}" "${auth[@]}" push -q origin "$C:refs/heads/main" 2>&1); then MERGED=$C; break; fi
    if [[ $(timeout 15 "${G[@]}" ls-remote --refs origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then MERGED=$C; break; fi
    log "push $try refused: $(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | cut -c1-200)"
    if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then
      sleep $(( 1 + RANDOM % 3 ))   # another push landed first: again at once on the new main
    else
      sleep $(( 5 + 5 * (try % 4) ))   # GitHub failing: a little longer
    fi
  done
  # Not merged for a reason outside the files (GitHub unreadable, push refused): left open for a retry.
  [[ -n $MERGED || $HEAD_MOVED == 1 || $NOTHING_LEFT == 1 ]] || PUSH_FAILED=1
  [[ -z $MERGED || -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
fi

# --- credit ----------------------------------------------------------------------------------------------------------
# Each landed file under its own link (the pull request's URL with "#<path>": the site keeps one solution or reduction
# per link, and batch-pr.yml may send such links, app/api/verdict). Recorded only when the site answers ok; a proof
# whose statement came in this batch is refused until the site's catalogue has the statement (CREDIT_ONLY run later).
declare -a CREDIT=()
credit_file() {  # $1 index, $2 merge commit; sets CREDIT[$1] to ok or the site's answer
  local i=$1 c=$2 d="$BC/credit.$1" st=added out=""
  mkdir -p "$d"; [[ ${STATUS[$i]} == M ]] && st=modified
  jq -n --arg f "${PATHS[$i]}" --arg s "$st" '[{filename: $f, status: $s}]' > "$d/files.json"
  jq --arg u "https://github.com/$REPO/pull/$PR#${PATHS[$i]}" '.html_url = $u' "$BC/pr.json" > "$d/pr.json"
  for t in 1 2 3; do
    (cd "$d" && CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$c" bash "$WS/tools/credit.sh" "$PR" > out.txt 2>&1) || true
    out=$(tail -c 300 "$d/out.txt" | tr '\n' ' ')
    if grep -q '"ok":true' "$d/out.txt"; then CREDIT[$i]=ok; return; fi
    grep -qE '"error":"[a-z_]+"' "$d/out.txt" && break   # a refusal: retrying now changes nothing
    sleep $(( 5 * t ))
  done
  CREDIT[$i]=$(grep -oE '"error":"[a-z_]+"' "$d/out.txt" | head -1 | cut -d'"' -f4); CREDIT[$i]=${CREDIT[$i]:-no answer}
}
if (( CREDIT_ONLY )); then
  # The batch's own commit on main: its subject ends with (#PR), its second parent is the head.
  MERGED=$("${G[@]}" log --first-parent --format='%H %P %s' refs/batch/main |
           awk -v h="$HEAD_SHA" -v pr="(#$PR)" '$3 == h && $4 == "[batch]" && $NF == pr {print $1; exit}')
  [[ -n $MERGED ]] || die "no batch commit of #$PR on main" 3
  LANDED=()
  while IFS=$'\t' read -r st p; do
    i=$(index_of "$p") || { PATHS+=("$p"); STATUS+=("$st"); KIND+=("${p%%/*}"); VERDICT+=(accepted); REASON+=(""); i=$(( ${#PATHS[@]} - 1 )); N=${#PATHS[@]}; }
    VERDICT[$i]=accepted; LANDED+=("$i")
  done < <("${G[@]}" diff --name-status --no-renames "$MERGED^1" "$MERGED")
fi
flagged() { flagged_on refs/batch/main "$1"; }
if [[ -n $MERGED ]]; then
  # Held: a proof or reduction whose statement (or reduction) reached main less than HOLD_HOURS before it, in this same
  # batch or any other way (an earlier batch, a single pull request): credited once that statement is HOLD_HOURS old and
  # not flagged; the sweep (--sweep) sends it then. An easy statement and its own proof earn nothing until the statement
  # has stood review, however they were sent.
  merged_at=$("${G[@]}" log -1 --format=%ct "$MERGED"); now=$(date -u +%s)
  # statements and reductions added on main in the HOLD_HOURS before this batch (one pass over that history), and by it
  # (this batch's own first, then the history newest first: the first match is the latest addition; both reads checked,
  # a failure credits nothing and writes no marker, the sweep tries again)
  added_at="$BC/added-at.tsv"
  "${G[@]}" diff --no-renames --name-only --diff-filter=A "$MERGED^1" "$MERGED" | awk -v t="$merged_at" '{ print $0 "\t" t }' > "$added_at" ||
    die "cannot read this batch's own statements"
  "${G[@]}" log --no-renames --first-parent --diff-merges=first-parent --diff-filter=A --name-only --format='@%ct' \
      --since="$(date -u -d "@$(( merged_at - HOLD_HOURS * 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" "$MERGED^1" -- statements reductions |
      awk '/^@/ { t = substr($0, 2); next } NF { print $0 "\t" t }' >> "$added_at" || die "cannot read the recent statements on main"
  for i in "${LANDED[@]}"; do
    p=${PATHS[$i]}; held=0; root=""; due=0
    if [[ $p == proofs/* || $p == reductions/* ]]; then
      root=$(root_of "$(basename "$p" .lean)")
      pre=$(prerequisite_of "$p") || pre=""
      for cand in "$pre" "statements/$root.lean"; do
        [[ -n $cand ]] || continue
        t=$(awk -F'\t' -v p="$cand" '$1 == p { print $2; exit }' "$added_at")
        if [[ $t =~ ^[0-9]+$ ]] && (( t + HOLD_HOURS * 3600 >= merged_at )); then
          held=1; (( t + HOLD_HOURS * 3600 > due )) && due=$(( t + HOLD_HOURS * 3600 ))
        fi
      done
    fi
    if (( held )); then
      if (( now < due )); then CREDIT[$i]="held until $(date -u -d "@$due" +%Y-%m-%dT%H:%MZ)"; continue; fi
      flagged "$root"; fr=$?
      if (( fr == 0 )); then CREDIT[$i]="withheld: statements/$root.lean is flagged"; continue; fi
      if (( fr == 2 )); then CREDIT[$i]="held: the review flags could not be read, tried again later"; continue; fi
    elif (( SWEEP && ${SWEEP_SKIP_NONHELD:-0} )); then
      CREDIT[$i]="credited at merge"; continue
    fi
    if (( DRY_RUN )); then CREDIT[$i]="would be credited (dry run)"; continue; fi
    credit_file "$i" "$MERGED"
  done
  # Markers for the sweep (refs outside branches and tags: no workflow and no recomputation on GitHub): "paid" once every
  # file's credit went through, "ok" when only held credit is left. Without one the sweep sends the batch's credit again.
  if (( ! DRY_RUN )); then
    paid=1; ok=1; next_due=0
    for i in "${LANDED[@]}"; do
      case ${CREDIT[$i]:-} in
        ok|"credited at merge") ;;
        "held until "*)   # its due time, for the sweep
          paid=0; d=$(date -u -d "${CREDIT[$i]#held until }" +%s 2>/dev/null) || d=$(( now + 7200 ))
          (( next_due == 0 || d < next_due )) && next_due=$d ;;
        held*|withheld*)  # flagged or unreadable flags: looked at again at the next sweep
          paid=0; d=$(( now + 7200 )); (( next_due == 0 || d < next_due )) && next_due=$d ;;
        *) paid=0; ok=0 ;;
      esac
    done
    # "paid", or "ok/<earliest due>" when only held credit is left (the sweep comes back then; a sweep visit that
    # leaves some held writes the next one)
    mark=""; (( paid )) && mark=paid; (( ! paid && ok )) && mark="ok"
    if [[ -n $mark ]]; then
      auth=()
      [[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
      ref="refs/batch-credit/$mark/$PR"; [[ $mark == ok ]] && ref="$ref/$next_due"
      timeout 60 "${G[@]}" "${auth[@]}" push -q origin "$MERGED:$ref" 2>/dev/null ||
        log "#$PR: could not write its credit marker ($mark); the sweep sends its credit again"
    fi
  fi
fi

# --- report ----------------------------------------------------------------------------------------------------------
pending=0; held_any=0
{
  if (( CREDIT_ONLY )); then
    printf '**Batch #%s, credit sent again** for the %d files merged in %s:\n\n| File | Credit |\n|---|---|\n' "$PR" "${#LANDED[@]}" "$MERGED"
    for i in "${LANDED[@]}"; do printf '| `%s` | %s |\n' "$(md_cell "${PATHS[$i]}")" "$(md_cell "${CREDIT[$i]}")"; done
  elif (( TOO_MANY )); then
    printf '**Batch #%s**: %d files, more than the %d a batch may hold. Nothing was checked; split it into smaller batches.\n' "$PR" "$N" "$BATCH_MAX"
  else
    n_ok=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted ]] && n_ok=$((n_ok + 1)); done
    if [[ -n $MERGED ]]; then
      printf '**Batch #%s**: %d files, %d merged in %s, %d not merged.\n\n' "$PR" "$N" "${#LANDED[@]}" "$MERGED" $(( N - ${#LANDED[@]} ))
    elif (( DRY_RUN )); then
      printf '**Batch #%s (dry run)**: %d files, %d would be merged.\n\n' "$PR" "$N" "$n_ok"
    elif (( HEAD_MOVED )); then
      printf '**Batch #%s**: the pull request changed while it was checked; nothing was merged. A maintainer can run the batch again.\n\n' "$PR"
    elif (( PUSH_FAILED )); then
      printf '**Batch #%s**: %d files passed, but GitHub refused the push to main or could not be read; nothing was merged. A maintainer can run the batch again.\n\n' "$PR" "$n_ok"
    else
      printf '**Batch #%s**: %d files, none merged.\n\n' "$PR" "$N"
    fi
    printf '| File | Verdict | Reason |\n|---|---|---|\n'
    for (( i = 0; i < N; i++ )); do
      v=${VERDICT[$i]:-not checked}
      if [[ -n $MERGED ]] && printf '%s\n' "${LANDED[@]}" | grep -qx "$i"; then
        if [[ ${CREDIT[$i]:-} == ok ]]; then v=merged
        elif [[ ${CREDIT[$i]:-} == held* || ${CREDIT[$i]:-} == withheld* ]]; then v="merged, credit ${CREDIT[$i]}"; held_any=1
        else v="merged, credit pending (${CREDIT[$i]:-not sent})"; pending=1; fi
      fi
      printf '| `%s` | %s | %s |\n' "$(md_cell "${PATHS[$i]}")" "$(md_cell "$v")" "$(md_cell "${REASON[$i]:0:300}")"
    done
    if [[ -n $MERGED ]] && (( ${#LANDED[@]} < N )); then
      printf '\nFiles not merged can be sent again, in a new batch or on their own.\n'
    fi
    if (( held_any )); then
      printf '\nA proof or reduction of a statement that reached main less than %s hours earlier (in this batch or otherwise) is credited once the statement is %s hours old, if it has not been flagged in review meanwhile (sent automatically).\n' "$HOLD_HOURS" "$HOLD_HOURS"
    fi
    if (( pending )); then
      printf '\nPending credit can be sent again by a maintainer: batch-pr with credit_only.\n'
    fi
  fi
} > "$BC/report.md"
cat "$BC/report.md"
(( DRY_RUN || SWEEP )) && exit 0   # the sweep only logs: it runs every few hours
# In the loop a batch whose head moved is tried again quietly; the third time it is closed (BATCH_MOVED_DIR counts).
CLOSE_MOVED=0
if (( HEAD_MOVED )) && [[ -n ${BATCH_MOVED_DIR:-} ]]; then
  mkdir -p "$BATCH_MOVED_DIR"
  moved=$(( $(cat "$BATCH_MOVED_DIR/$PR" 2>/dev/null || echo 0) + 1 )); echo "$moved" > "$BATCH_MOVED_DIR/$PR"
  if (( moved < 3 )); then log "#$PR changed while it was checked ($moved): tried again later, no comment"; exit 1; fi
  CLOSE_MOVED=1
  printf '\nThis batch changed three times while it waited, so it is closed: please send a new batch and do not push to it while it waits.\n' >> "$BC/report.md"
fi
jq -n --rawfile b "$BC/report.md" '{body: $b}' > "$BC/comment.json"
for t in 1 2 3 4; do
  timeout 60 gh api -X POST "repos/$REPO/issues/$PR/comments" --input "$BC/comment.json" >/dev/null 2>&1 && break
  sleep $(( 10 * t ))
done
# Closed only when every file was turned away for a reason of its own: never after a refused push, a moved head, or a
# checker fault, which a maintainer can retry.
if (( CLOSE_MOVED )) || [[ -z $MERGED && $CREDIT_ONLY == 0 && $HEAD_MOVED == 0 && $PUSH_FAILED == 0 ]]; then
  faults=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == fault ]] && faults=1; done
  if (( ! faults || CLOSE_MOVED )); then
    for t in 1 2 3; do timeout 60 gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null 2>&1 && break; sleep $(( 10 * t )); done
  fi
fi
[[ $PUSH_FAILED == 0 && $HEAD_MOVED == 0 ]]
