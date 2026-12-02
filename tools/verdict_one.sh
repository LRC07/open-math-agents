#!/usr/bin/env bash
# Verdict for one finished check-proof run (trusted: never runs pull request code). Extracted unchanged from
# verdict.yml so the merger loop (backlog.yml) and verdict.yml share it.
# Needs: GH_TOKEN REPO RUN_URL RUN_ID RUN_ATTEMPT HEAD_SHA [OMA_SITE]; the current directory holds artifact/ (the run's
# verdict artifact) and base/ (main, with tools/ and data/).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/gh_get.sh"
if [[ -r base/tools/merger_spacing.sh ]]; then
  source base/tools/merger_spacing.sh
elif [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
  exit 1
else
  writer_api_merge() { gh "$@"; }
fi
T0=$(date +%s); TL=""; tick() { TL="$TL $1=$(( $(date +%s) - T0 ))"; }
trap 'tick end; echo "Tphases=${TL# }"' EXIT
# Comments and labels go through REST: the GraphQL budget of GITHUB_TOKEN (about 1,000 points an hour for the whole
# repository) is kept for the merge itself.
comment() { gh api "repos/$REPO/issues/$PR/comments" -f body="$1" >/dev/null; }
comment_gate() {  # one rejection comment per 8 seconds for all the merger's slots
  local G=/tmp/oma-comment-gate L N; exec 6> "$G.lock"; flock -w 5 6 || return 1
  L=$(cat "$G" 2>/dev/null || echo 0); N=$(date -u +%s)
  if [ $(( N - L )) -ge "${OMA_COMMENT_EVERY:-8}" ]; then echo "$N" > "$G"; flock -u 6; return 0; fi
  flock -u 6; return 1
}
# The merger (backlog.yml, tools/merger_loop.sh v2) is the only caller now; an older merger still running from before
# tools/merger.v2 existed must not report twice, so it does nothing here.
if [ -e base/tools/merger.v2 ] && [ -z "${MERGER_V2:-}" ]; then exit 0; fi
if [ -e base/tools/merger.v3 ] && [ -z "${MERGER_V3:-}" ]; then exit 0; fi   # the v3 merger has taken over
PR=$(head -c 12 artifact/pr.txt | tr -cd '0-9')
[ -n "$PR" ] || exit 0
# A trusted rejection cannot reach the writer. Earlier publication lets
# unrelated reviews proceed while this worker still verifies and reports it.
release_rejected_turn() {
  local slot=${PWD##*/work_} mode limit expiry extra
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-early-rejections"
  [[ ${OMA_ORDER_MODE:-} == use && -n ${OMA_ORDER_TICKET:-} && -n ${GITHUB_WORKSPACE:-} &&
     $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode limit expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  jq -se 'length == 1 and .[0].verdict == "rejected"' artifact/verdict.json >/dev/null 2>&1 || return 1
  printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"
}
if release_rejected_turn; then tick nonwriter; fi
tick pr
read_pr_rest() {
  gh_get "repos/$REPO/pulls/$PR" pr.json '
    type == "object" and
    (.state == "closed" or
     (.state == "open" and (.base.ref | type == "string" and length > 0) and
      (.head.sha | type == "string" and test("^[0-9a-f]{40}$"))))'
}
read_pr() {
  if [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-pr-reads" ]]; then
    source base/tools/merger_step_read.sh
    source base/tools/merger_pr_read.sh
    read_current_review_pr read_pr_rest
  else
    read_pr_rest
  fi
}
# A deleted pull request (its author's account removed or flagged: #81694 and #104222-#106105 on 30 Nov) answers
# 404 for good, on pulls/<n> and issues/<n> alike, while its refs/pull/<n>/* stay, so the batch checker keeps its
# verdict and the row came back every 3 minutes, about 500 failed workers an hour. A gone pull request is dropped like a
# closed one: its head is marked done and gets no verdict, so a live one taken for gone would lose its verdict. While
# GitHub is degraded a 404 can be transient for minutes on end (the same read, repeated seconds later, answers 404 again),
# so one burst of 404s is not enough. Gone only on two sightings at least OMA_GONE_AFTER seconds apart (default 10
# minutes; the first is noted in $OMA_GONE_DIR/<n> and the merger does not start a worker for that number until then,
# so the wait costs no pull request reads), and at the second the repository answers and issues/<n> answers 404 too. A sighting
# older than 6 hours starts over. Any other failure (a 502, a timeout, a 404 that does not repeat) still exits 1 and the
# row is retried; a successful read forgets the sighting.
GONE_DIR=${OMA_GONE_DIR:-${GITHUB_WORKSPACE:-$PWD}/gone-prs}
pull_request_gone() {
  local name seen now after=${OMA_GONE_AFTER:-600}
  grep -q 'HTTP 404' pr.err 2>/dev/null || return 1
  [[ $after =~ ^[0-9]{1,6}$ ]] || after=600
  now=${EPOCHSECONDS:-$(date -u +%s)}
  seen=$(head -c 12 "$GONE_DIR/$PR" 2>/dev/null | tr -cd '0-9') || seen=""
  if ! [[ $seen =~ ^[1-9][0-9]{9}$ ]] || (( seen > now || now - seen > 21600 )); then
    mkdir -p "$GONE_DIR" && printf '%s\n' "$now" > "$GONE_DIR/.$PR.tmp" && mv -f -- "$GONE_DIR/.$PR.tmp" "$GONE_DIR/$PR" || true
    echo "pull request #$PR answered 404: first sighting, confirmed again in ${after}s at the earliest" >&2
    return 1
  fi
  if (( now - seen < after )); then
    echo "pull request #$PR answered 404 again $(( now - seen ))s after the first sighting: too soon to confirm" >&2
    return 1
  fi
  name=$(gh api "repos/$REPO" --jq .full_name 2>/dev/null) && [[ ${name,,} == "${REPO,,}" ]] || return 1
  gh api "repos/$REPO/issues/$PR" > /dev/null 2> gone.err && return 1
  grep -q 'HTTP 404' gone.err || return 1
  rm -f -- "$GONE_DIR/$PR"
}
if ! read_pr 2> pr.err; then
  cat pr.err >&2
  if pull_request_gone; then echo "skip: pull request #$PR not found (deleted), nothing to report"; exit 0; fi
  exit 1
fi
rm -f -- "$GONE_DIR/$PR" 2>/dev/null || true
cat pr.err >&2
[ "$(jq -r .state pr.json)" = open ] || exit 0   # merged or closed meanwhile: nothing to report
# Only pull requests into main are ever merged or credited: a pull request into another branch runs whatever copy of
# check-proof that branch holds, which proves nothing.
[ "$(jq -r .base.ref pr.json)" = main ] || { echo "not into main: ignored"; exit 0; }
# A moved head has no decision. Its ordinary run can retire, but a later
# force-push back to this head must remain eligible for trusted review.
current_head=$(jq -er '.head.sha | select(type == "string" and test("^[0-9a-f]{40}$"))' pr.json)
if [[ $current_head != "$HEAD_SHA" ]]; then
  touch stale.flag
  echo "skip: stale (head moved)"
  exit 0
fi
# An infrastructure proposal (title "[infra] ...", any case) is never a submission, whatever files it touches: no
# verdict, comment, label, close or merge from here, ever. Maintainers review and merge those by hand.
# A batch ("[batch] ...", many files) is taken by its own job (tools/batch_pr.sh), never from here either.
if jq -e '(.title // "") | test("^\\s*\\[(infra|batch)\\]"; "i")' pr.json >/dev/null; then
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  echo "skip: infrastructure proposal or batch, left for a maintainer or the batch job"
  exit 0
fi
# The changed files and the checked file come from git (GitHub's merge ref of the pull request), which does not use
# the API budget; the API is the fallback when the merge ref is missing or not at the checked commit.
# No usable merge ref (GitHub has not computed this pull request's test merge, or computed it before this head) and
# .github/batch-head-routes on main: the same one-file rule from the head instead (tools/batch_heads.py: one parent
# that main contains, exactly one added file, not on main: the diff GitHub's merge into main would show). Anything else
# goes on to the API as before. The graph of main's commits (no trees) is shared by the slots.
main_graph() {  # $1: a commit of main. Afterwards the shared commits-only graph of main ($HEAD_GRAPH) holds it.
  local config
  HEAD_GRAPH="${GITHUB_WORKSPACE:-$PWD}/head-graph.git"
  config=$(git -C base rev-parse --path-format=absolute --git-path config) || return 1
  ( flock -w 60 9 || exit 1
    if [[ ! -d $HEAD_GRAPH ]]; then
      git init -q --bare "$HEAD_GRAPH" && git -C "$HEAD_GRAPH" config remote.origin.promisor true &&
        git -C "$HEAD_GRAPH" config remote.origin.partialclonefilter tree:0 || exit 1
    fi
    git -C "$HEAD_GRAPH" cat-file -e "$1^{commit}" 2>/dev/null ||
      timeout 60 git --git-dir="$HEAD_GRAPH" -c include.path="$config" fetch -q --no-tags --filter=tree:0 \
        --depth "${HEAD_GRAPH_DEPTH:-20000}" origin "+$1:refs/graph/main"
  ) 9> "$HEAD_GRAPH.lock"
}
head_files() {
  local main
  [[ -r ${GITHUB_WORKSPACE:-}/base/.github/batch-head-routes ]] || return 1
  git -C base fetch -q --no-tags --depth 2 origin "refs/pull/$PR/head" 2>/dev/null &&
    [[ $(git -C base rev-parse FETCH_HEAD 2>/dev/null) == "$HEAD_SHA" ]] &&
    git -C base fetch -q --no-tags --depth 1 origin main 2>/dev/null && main=$(git -C base rev-parse FETCH_HEAD) || return 1
  main_graph "$main" || return 1
  python3 -I base/tools/batch_heads.py files base "$HEAD_GRAPH" "$main" "$PR" "$HEAD_SHA" > head-files.json || return 1
  mv head-files.json files.json && echo "$main" > mergebase.txt
}
GITREF=0
if [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-rejected-diff" ]] &&
    PR="$PR" bash base/tools/rejected_diff.sh > files.json; then
  tick filteredrefs
elif git -C base fetch -q --depth 2 origin "refs/pull/$PR/merge" 2>/dev/null \
   && [ "$(git -C base rev-parse FETCH_HEAD^2 2>/dev/null)" = "$HEAD_SHA" ]; then
  git -C base diff --name-status FETCH_HEAD^1 FETCH_HEAD > names.txt
  python3 -I -c '
import json
st = {"A": "added", "M": "modified", "D": "removed"}
rows = [l.rstrip("\n").split("\t") for l in open("names.txt") if l.strip()]
json.dump([{"filename": r[-1], "status": st.get(r[0][0], r[0])} for r in rows], open("files.json", "w"))'
  git -C base rev-parse FETCH_HEAD^1 > mergebase.txt   # main as GitHub merged it (parent shas kept: later fetches move FETCH_HEAD)
  GITREF=1
elif head_files; then
  tick headref; GITREF=1
else
  gh_get "repos/$REPO/pulls/$PR/files" files.json '
    type == "array" and all(.[]; type == "object" and
    (.filename | type == "string") and (.status | type == "string"))'
fi
tick refs; python3 -I - <<'PY' > decision.txt
import json, re
files = json.load(open("files.json")); v = json.load(open("artifact/verdict.json"))
cat = {p["id"]: p for p in json.load(open("base/data/catalog.json"))["problems"]}
verdict, reason = v.get("verdict", "fault"), v.get("reason", "")
st = files[0]["status"] if len(files) == 1 else ""
m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'\-]+)\.lean", files[0]["filename"]) if st == "added" or (st == "modified" and files[0]["filename"].startswith("proofs/")) else None
path = files[0]["filename"] if m else ""
pid = m.group(2) if m else None
if not m or v.get("problem") not in (None, pid):
    verdict, reason = "rejected", "a pull request must add exactly one file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean"
print(verdict); print(path); print(v.get("kind", "")); print(v.get("polarity", "proof")); print(reason.replace("\n", " ")[:900]); print("replace" if st == "modified" else "new")
PY
mapfile -t D < decision.txt
VERDICT="${D[0]}"; FPATH="${D[1]}"; KIND="${D[2]}"; POL="${D[3]}"; REASON="${D[4]}"; MODE="${D[5]:-new}"
PID="$(basename "$FPATH" .lean)"
# A flagged statement (content/open_review.json "flagged" on main: mis-stated, vacuous or trivial) is not proved for
# points: a proof of its id while main has none yet gets no verdict, comment, label, close or merge, exactly like a
# number in tools/merger_hold.txt. The run is not marked done (order_hold.flag), so it gets its verdict, in its place,
# once the flag is resolved. The id is the checked file's (git diff of the merge ref, above), never the artifact's;
# the review files are read from main (tools/flagged_hold.sh), never from the pull request. Statements, reductions and
# shorter replacements of a proof on main are not affected.
if [[ $FPATH =~ ^proofs/ && $MODE == new ]] && source "$(dirname "${BASH_SOURCE[0]}")/flagged_hold.sh" &&
   FLAG_HELD=$(flagged_hold "$PID" ${GITHUB_WORKSPACE:+"$GITHUB_WORKSPACE/base"} base); then
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  touch order_hold.flag
  echo "$FLAG_HELD"
  exit 0
fi
# Filed early (owner's rule, 30 Nov, #146024): a proof opened before its statement or reduction was on main is
# rejected for good and closed, keyed on the pull request (label filed-early), so a later push or a reopening cannot
# revive it and win the race against those who waited for the prerequisite as join.txt asks. A proof whose
# prerequisite was on main when it was filed is not affected.
PREFILED_LABEL=filed-early PREFILED=0 PREREQ=""
# Grandfathering (owner, 1 Dec, #164493): a pull request opened before the rule existed (commit 9f67fe6b5, 30 Nov
# 09:35:32 UTC) is judged under the old rule: once its prerequisite is on main it is checked and merged normally.
# Pull requests already labelled filed-early stay closed.
FILED_EARLY_RULE_AT=${OMA_FILED_EARLY_RULE_AT:-2026-11-30T09:35:32Z}  # tests move the cutoff
grandfathered() {
  local created
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ && $created < $FILED_EARLY_RULE_AT ]]
}
prerequisite_of() {  # the file a proof of $PID waits for: its step's reduction, or its statement
  if [[ $PID =~ ^(.+\.R[0-9]{1,2})\.H[1-4]$ ]]; then echo "reductions/${BASH_REMATCH[1]}.lean"; else echo "statements/$PID.lean"; fi
}
# When the prerequisite reached main: the merged_at of the pull request that brought its first commit (REST
# commits/<sha>/pulls). A commit's own date is the contributor's, hours before the merge (statements/mo-156106.lean:
# 29 Nov 21:25, merged 30 Nov 08:58), so it is never used. No API here reads base: the slots share it, and its
# FETCH_HEAD can be another slot's fetch (two good PRs were closed that way on 30 Nov).
# Prints "absent", or "at <ISO time>"; fails on any doubt (an error, an odd answer, no merged pull request).
# Resolve the oldest commit from live main on each call. The merged time tied
# to that exact commit can be reused across worker slots on the same runner.
prerequisite_reached() {
  local first n at history cache_dir cache_key="" cache_file="" c_repo c_prereq c_first cached tmp
  history=$(timeout 20 gh api "repos/$REPO/commits?sha=main&path=$PREREQ&per_page=100" \
    --jq 'if type == "array" then "\(length) \(if length > 0 then last.sha else "-" end)" else empty end' 2>/dev/null) || return 1
  [[ $history != *$'\n'* ]] || return 1
  read -r n first <<< "$history"
  [[ $n =~ ^(0|[1-9][0-9]?)$ ]] || return 1  # a full page cannot establish the oldest commit
  if (( n == 0 )); then [[ $first == - ]] || return 1; echo absent; return 0; fi
  [[ $first =~ ^[0-9a-f]{40}$ ]] || return 1

  cache_dir="${OMA_PREREQ_CACHE:-${GITHUB_WORKSPACE:+${RUNNER_TEMP:+$RUNNER_TEMP/oma-prereq-merged}}}"
  if [[ -n "$cache_dir" ]]; then
    if command -v sha256sum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | sha256sum) || cache_key=""
    elif command -v shasum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | shasum -a 256) || cache_key=""
    fi
    if [[ $cache_key =~ ^[0-9a-f]{64}$ ]]; then
      cache_file="$cache_dir/$cache_key"
      if [[ -r "$cache_file" ]] && IFS=$'\t' read -r c_repo c_prereq c_first cached < "$cache_file" 2>/dev/null; then
        if [[ "$c_repo" == "$REPO" && "$c_prereq" == "$PREREQ" && "$c_first" == "$first" &&
              $cached =~ ^at\ [0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then
          echo "$cached"
          return 0
        fi
      fi
    fi
  fi
  # Every pull request built on that commit is listed (proofs of its steps too): only the one titled with the
  # prerequisite's id is the one that brought it.
  at=$(timeout 20 gh api "repos/$REPO/commits/$first/pulls?per_page=100" 2>/dev/null |
    jq -r --arg id "$(basename "$PREREQ" .lean)" '[.[] | select(.merged_at != null and .base.ref == "main" and
      ((.title // "") | gsub("^\\s+|\\s+$"; "")) == $id) | .merged_at] | min // empty' 2>/dev/null) || return 1
  [[ $at =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || return 1
  if [[ -n "$cache_file" ]] && mkdir -p "$cache_dir" 2>/dev/null &&
     tmp=$(mktemp "$cache_file.tmp.XXXXXX" 2>/dev/null); then
    if ! printf '%s\t%s\t%s\tat %s\n' "$REPO" "$PREREQ" "$first" "$at" 2>/dev/null > "$tmp" ||
       ! mv -f "$tmp" "$cache_file" 2>/dev/null; then
      rm -f "$tmp" 2>/dev/null || true
    fi
  fi
  echo "at $at"
}
filed_before_prerequisite() {  # $1 = rejected (a missing prerequisite counts) or accepted (it must have been merged)
  local created r
  [[ $FPATH =~ ^proofs/ ]] || return 1
  PREREQ=$(prerequisite_of)
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || return 1
  r=$(prerequisite_reached) || return 1
  # absent: a proof of a catalogue problem has no statements/ file at all; only a missing-prerequisite rejection means it
  if [[ $r == absent ]]; then [[ $1 == rejected ]]; return; fi
  [[ $created < ${r#at } ]]
}
if jq -e --arg l "$PREFILED_LABEL" '(.labels // []) | map(.name) | index($l) != null' pr.json >/dev/null 2>&1; then
  PREFILED=1; [[ $FPATH =~ ^proofs/ ]] && PREREQ=$(prerequisite_of)
elif [[ $VERDICT == rejected ]] &&
     [[ $REASON == *"has no Lean statement yet: send statements/"* || $REASON == *"a step needs its reduction merged first: wait for reductions/"* ]] &&
     ! grandfathered && filed_before_prerequisite rejected; then
  PREFILED=1
fi
if [[ $PREFILED == 1 ]]; then
  VERDICT=rejected
  REASON="filed before its ${PREREQ:+prerequisite \`$PREREQ\` }statement/reduction was merged; open a new pull request once it is on main"
fi
if [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]]; then
  # Publish only the path from the existing trusted one-file and head checks.
  # A rejected submission cannot write to main; let other writers proceed.
  ORDER_PATH=none
  [[ "$VERDICT" = accepted ]] && ORDER_PATH="$FPATH"
  if ! { printf '%s\n' "$ORDER_PATH" > "$OMA_ORDER_TICKET.path.tmp" && mv "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; }; then
    [[ "$OMA_ORDER_MODE" = observe ]] || exit 1
    tick orderunavailable
  fi
fi
# The merger runs this script from work_<slot>. Its shared base is refreshed from main;
# changing the rollout limit there takes effect without restarting the dispatcher.
trusted_lint() {
  local output="${RELINT:-/tmp/relint.json}" mode="" limit="" slot="${PWD##*/work_}"
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-lint-catalog"
  local rc=0 trial_rc=0
  if [[ -n "${GITHUB_WORKSPACE:-}" && -n "${RUNNER_TEMP:-}" && "$slot" =~ ^[1-9][0-9]*$ && -r "$control" ]]; then
    read -r mode limit < "$control" || mode=""
  fi
  if ! [[ "$limit" =~ ^[1-9][0-9]*$ ]] || (( slot > limit )); then mode=""; fi
  if [ "$mode" = use ]; then
    (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > "$output" || rc=$?
    if jq -e --argjson rc "$rc" '(.ok == true and $rc == 0) or (.ok == false and $rc == 1)' "$output" >/dev/null; then
      tick indexed; return "$rc"
    fi
    tick indexfallback; rc=0
  fi
  (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json) > "$output" || rc=$?
  if [ "$mode" = shadow ]; then
    (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > trial-lint.json || trial_rc=$?
    if [ "$rc" = "$trial_rc" ] && [ -s "$output" ] && cmp -s "$output" trial-lint.json; then
      tick indexmatch
    else
      tick indexmismatch
    fi
  fi
  return "$rc"
}
# Defence in depth: re-run the linter from main (trusted code) on the exact file at the checked commit.
# Its verdict on kind and polarity replaces whatever the untrusted artifact claimed.
tick decide
writer_admission_mode() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-dedicated-writer" mode slots expiry width extra grant now
  local slot=${PWD##*/work_}
  [[ -n ${OMA_ORDER_TICKET:-} && -n ${OMA_ORDER_ROW:-} && -n ${GITHUB_WORKSPACE:-} &&
     ${OMA_ORDER_MODE:-off} == use && $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode slots expiry width extra < "$control" || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $slots =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] &&
    (( slot <= slots && now < expiry )) || return 1
  case "$mode" in
    shadow) [[ -z $width ]] || return 1 ;;
    use)
      [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && ${width:-32} =~ ^(32|48|64)$ ]] &&
        read -r grant < "$GITHUB_WORKSPACE/writer-publisher-ready" &&
        [[ $grant =~ ^[1-9][0-9]{9}$ ]] && (( now < grant )) || return 1 ;;
    *) return 1 ;;
  esac
  printf "%s\n" "$mode"
}
WRITER_ADMISSION=""
if [ "$VERDICT" = "accepted" ]; then
  WRITER_ADMISSION=$(writer_admission_mode) || WRITER_ADMISSION=""
  # main moves every few seconds (merges): lint against its latest statements, reductions and catalogue, so a proof of a
  # problem whose statement was merged minutes ago is not refused for a missing statement
  lint_base_ready=0
  git -C base fetch -q --depth 1 origin main 2>/dev/null &&
    git -C base checkout -q FETCH_HEAD -- statements reductions data 2>/dev/null && lint_base_ready=1
  if git -C base checkout -q FETCH_HEAD -- content/proposals 2>/dev/null && [[ -n $WRITER_ADMISSION ]] && (( lint_base_ready )); then
    git -C base rev-parse --verify 'FETCH_HEAD^{commit}' > writer-lint-base || :
  fi
  mkdir -p "base/$(dirname "$FPATH")"
  if [ "$MODE" = replace ]; then
    # Shortest-proof rule, re-checked here with trusted code: the proof on main right now against the checked one.
    if [ "$GITREF" = 1 ] && git -C base show "$(cat mergebase.txt):$FPATH" > old.lean 2>/dev/null; then :; else
      gh api "repos/$REPO/contents/$FPATH?ref=main" --jq .content | base64 -d > old.lean
    fi
  fi
  if [ "$GITREF" = 1 ] && git -C base show "$HEAD_SHA:$FPATH" > checked.lean 2>/dev/null; then
    cp checked.lean "base/$FPATH"
  else
    gh api "repos/$REPO/contents/$FPATH?ref=$HEAD_SHA" --jq .content | base64 -d > "base/$FPATH"
  fi
  if [ "$MODE" = replace ]; then
    read -r RES NEWLEN OLDLEN < <(python3 -I base/tools/prooflen.py old.lean "base/$FPATH")
    if [ "$RES" != shorter ]; then
      VERDICT=rejected; REASON="already proved: \`$FPATH\` is on main; a new proof replaces it only if it is at least 5% and 20 characters shorter, comments and spaces not counted (yours: $NEWLEN, current: $OLDLEN)"
    fi
  fi
tick lintprep
  if [ "$VERDICT" != accepted ]; then :
  elif ! trusted_lint; then
    VERDICT=rejected; REASON="lint (trusted re-check): $(python3 -I -c 'import json,os;print("; ".join(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["errors"]))')"
  elif [[ $MODE == new ]] && ! grandfathered && filed_before_prerequisite accepted; then
    # Opened before its statement or reduction was merged, pushed again after (#143154): checked here, at its merge turn.
    PREFILED=1; VERDICT=rejected
    REASON="filed before its prerequisite \`$PREREQ\` statement/reduction was merged; open a new pull request once it is on main"
  else
    POL=$(python3 -I -c 'import json,os;print(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["polarity"])')
    KIND=$(python3 -I -c 'import json,os;d=json.load(open(os.environ.get("RELINT","/tmp/relint.json")));print(d["type"] if d["type"] in ("reduction","statement") else d["kind"])')
  fi
fi
tick lint
case "$VERDICT" in
  accepted)
    # Site submissions, step 3 (tools/site_receipt.sh; switch .github/merger-site-yield on main, off by default): an
    # earlier receipt of the site on the same path, from another author, goes first while the site's live switch is on.
    # Held, not rejected: the run is not marked done (order_hold.flag) and the merger asks again later, with a growing
    # wait (merger_loop.sh, sitehold/); one waiting comment per pull request. A failed read holds only while live.
    if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh" &&
       site_yield_on "${GITHUB_WORKSPACE:-.}/base/.github/merger-site-yield"; then
      tick siteyield
      SITE_HOLD="" SITE_RECEIPT=""
      if ! SITE_RECEIPT=$(site_receipt_check "$FPATH" "$(jq -r '.user.login // empty' pr.json)" \
                          "$(jq -r '.created_at // empty' pr.json)"); then
        SITE_HOLD="held: site receipt check failed for $FPATH (live switch on), asked again later"
      elif [[ $SITE_RECEIPT == earlier\ * ]]; then
        read -r _ SITE_SEQ SITE_AT <<< "$SITE_RECEIPT"
        SITE_HOLD="held: site receipt $SITE_SEQ ($SITE_AT) has $FPATH before this pull request"
        site_receipt_comment_once "$PR" "Waiting: an earlier submission received by the site (receipt $SITE_SEQ, [/r/$SITE_SEQ](${OMA_SITE:-https://lefttosolve.com}/r/$SITE_SEQ)) has \`$FPATH\` too, received $SITE_AT, before this pull request was opened. It goes first: once it lands, this file is on main and this pull request cannot merge; if it is rejected, this pull request is merged in its turn. Nothing to do for now; this is said once."
      fi
      if [[ -n $SITE_HOLD ]]; then
        if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
          { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
        fi
        touch order_hold.flag; echo "$SITE_HOLD"; exit 0
      fi
    fi
    if [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]]; then
      tick orderstart
      if ORDER_RESULT=$(python3 -I base/tools/merger_turn.py "$OMA_ORDER_MODE" "$OMA_ORDER_TICKET" "$FPATH"); then
        tick "order$ORDER_RESULT"
        if [[ "$OMA_ORDER_MODE" != observe && "$ORDER_RESULT" != clear && -n ${GITHUB_WORKSPACE:-} ]]; then
          HOLD="$GITHUB_WORKSPACE/base/tools/merger_hold.txt"
          if [[ -s "$HOLD" ]] && grep -qx "$PR" <(sed 's/#.*//; s/[^0-9]//g' "$HOLD"); then
            touch order_hold.flag; echo "held before merge"; exit 0
          fi
        fi
      elif [[ "$OMA_ORDER_MODE" = observe ]]; then tick orderunavailable
      else exit 1
      fi
    fi
    # A timed-out older writer may have released its live lease. Its saved
    # turn remains until the original trusted review makes a decision.
    if [[ -n ${OMA_WRITER_TURN:-} && -d ${OMA_WRITER_TURN%/*} ]] &&
       ! python3 -I base/tools/merger_turn.py writer "${OMA_WRITER_TURN%/*}" "$PR" "$FPATH"; then
      echo "waiting for an older checked writer on $FPATH"
      exit 1
    fi
    if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 &&
          ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main || $WRITER_ADMISSION == use ) ]]; then
      # An unconfirmed offer may have committed. Keep the original row and
      # its existing file turn until the publisher or ordinary retry settles it.
      writer_state=$(python3 -I base/tools/writer_admission.py state "$PR" "$HEAD_SHA" "$FPATH") || exit 1
      case "$writer_state" in
        pending) touch writer-pending.flag; tick admissionpending; exit 0 ;;
        merged) tick admissionmerged; exit 0 ;;
        blocked) tick admissionblocked; exit 1 ;;
        ordinary) ;;
        *) exit 1 ;;
      esac
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) != "$WRITER_ADMISSION" && $WRITER_ADMISSION == use ]]; then
      exit 1
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) == "$WRITER_ADMISSION" ]] &&
        jq -e '.draft == false' pr.json >/dev/null; then
      if [[ $WRITER_ADMISSION == shadow ]]; then
        if python3 -I base/tools/writer_admission.py inspect "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
            "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" >/dev/null; then
          tick admissionshadow
        else
          tick admissiondeferred
        fi
      elif [[ -z ${OMA_WRITER_TURN:-} ]] || ! {
        mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
          mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN";
      }; then
        exit 1
      else
        status=$(python3 -I base/tools/writer_admission.py offer "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
                   "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" 128) || exit 1
        case "$status" in
          acknowledged|conflict) touch writer-pending.flag; tick admissionpending; exit 0 ;;
          merged) tick admissionmerged; exit 0 ;;
        closed|full) exit 1 ;;  # Keep the original row retryable while admission is paused.
        retry) ;;      # This head was transferred to the ordinary review journal.
          *) exit 1 ;;
        esac
      fi
    fi
    # Everything Lean accepts is merged and credited at once (no human gate). A proof of an open problem shows
    # on the site as "proof accepted, statement being verified" until its formal statement is checked against
    # the original problem (content/open_review.json); a statement merged here is checked the same way.
    if [ "$MODE" = replace ]; then
      MSG="**ACCEPTED: shorter proof** of \`$PID\` ($NEWLEN characters against $OLDLEN, comments and spaces not counted). Merged: it replaces the previous proof, and you are credited with the shortest proof of this problem (the first solve stays with whoever proved it first). [Run]($RUN_URL)"
    elif [ "$KIND" = "statement" ]; then
      MSG="**ACCEPTED: the statement compiles.** Merged now: \`$PID\` becomes provable by everyone, and the formalization is credited to you. Its faithfulness to the source is checked separately; a statement found unfaithful is corrected and its proofs are labelled accordingly. [Run]($RUN_URL)"
    elif [ "$KIND" = "open" ]; then
      MSG="**ACCEPTED by the Lean checker** ($POL of \`$PID\`). Merged and credited now. On the site it shows as *proof accepted, statement being verified* until the formal statement is checked against the original problem (a mistranslated statement is the usual reason an open problem falls easily); then it counts as an open problem solved. [Run]($RUN_URL)"
    else
      MSG="**ACCEPTED** ($POL of \`$PID\`): ${REASON:-the Lean kernel accepted it and its axioms passed the audit}. Merged and credited. [Run]($RUN_URL)"
    fi
    if jq -e '.labels | map(.name) | index("needs-human-review")' pr.json >/dev/null; then
      gh api -X DELETE "repos/$REPO/issues/$PR/labels/needs-human-review" >/dev/null 2>&1 || true
    fi
    {
      MERGED=0; GMRC=1; OUT=""
      gitmerge() {
        local ready=no
        jq -e '.draft == false' pr.json >/dev/null && ready=yes
        PR="$PR" HEAD_SHA="$HEAD_SHA" FPATH="$FPATH" MODE="$MODE" OMA_WRITER_READY="$ready" \
          TITLE="$(jq -r '.title // ""' pr.json)" bash base/tools/git_merge.sh 2> git_merge.log
      }
      # Merge by git first while tools/merge_by_git is on main (delete that one file to go back to the merge API):
      # tools/git_merge.sh pushes one commit on main that adds exactly the checked file of the pinned head, with the
      # head as second parent so GitHub marks the pull request merged, after the duplicate and shortest-proof rules
      # against main at push time. No API call, where the merge API costs one or two and refuses some pull requests.
      # The merged pull request is then the verdict: no comment. Exit 2 there: a rule says no (handled below); any
      # other failure falls back to the merge API.
      if [ -f base/tools/merge_by_git ] && [ -f base/tools/git_merge.sh ]; then
        tick premerge; if GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
      fi
      if [ "$GMRC" = 3 ]; then exit 1; fi  # The original review row stays available after a deferred grouped push.
      if [ "$MERGED" = 0 ] && [ "$GMRC" != 2 ]; then
      if [[ ${OMA_WRITER_SPACING:-} != 1 && ${REMERGE:-0} == 0 ]]; then comment "$MSG"; fi
      # Many verdicts merge at once: GitHub refuses a merge when main moved a moment before ("Base branch
      # was modified"). That is a race, not a rejection: retry with a random pause, a few times.
      # GitHub never merges a draft: an accepted draft is marked ready first.
      if [ "$(jq -r .draft pr.json)" = "true" ]; then
        gh pr ready "$PR" --repo "$REPO" || true
      fi
      for TRY in 1 2 3 4 5 6 7 8; do
        if [[ ${OMA_WRITER_SPACING:-} == 1 && -n ${OMA_ORDER_ROW:-} &&
              -e ${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/} ]]; then
          HTTP_RC=0
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then MERGED=1; break; fi
          echo "merge attempt $TRY: $OUT"
          break
        fi
                # REST first (its answer carries the merge commit and it spares the small GraphQL budget); when it answers
        # "Resource not accessible by integration", as it does for many of these pull requests, gh pr merge (GraphQL).
        HTTP_RC=0
        if OUT="$(writer_api_merge api -X PUT "repos/$REPO/pulls/$PR/merge" -f merge_method=squash -f sha="$HEAD_SHA" 2>&1)"; then
          MERGED=1; MERGE_SHA="$(printf '%s' "$OUT" | jq -r '.sha // empty' 2>/dev/null || true)"; break
        else HTTP_RC=$?; fi
        if [[ $HTTP_RC == 75 ]]; then exit 1; fi
        if printf '%s' "$OUT" | grep -q "not accessible by integration"; then
          if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
            # The REST attempt consumed this window. Use the usual GraphQL
            # fallback on the next exact review rather than repeating REST.
            if [[ -n ${OMA_ORDER_ROW:-} ]] && mkdir -p "${OMA_ORDER_ROW%/*}/.graphql-merge"; then
              touch "${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/}"
            fi
            exit 1
          fi
          HTTP_RC=0
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then
            # GitHub's REST answer can lag behind a GraphQL merge.
            MERGE_SHA="$(git -C base fetch -q --depth 100 origin main 2>/dev/null && git -C base log -100 --format='%H %s' FETCH_HEAD | grep -m1 -E " \(#$PR\)\$" | cut -d' ' -f1 || true)"
            MERGED=1; break
          fi
        fi
        echo "merge attempt $TRY: $OUT"
        echo "$OUT" | grep -qiE "base branch was modified|try the merge again|is not mergeable|still a draft|timeout|502|503" || break
        sleep $(( (RANDOM % 20) + 5 * TRY ))
      done
      # Both merge APIs refuse this token for some pull requests ("Resource not accessible by integration": #7514,
      # #7562, #7031 stayed open for a day): the same merge by git, if not tried above.
      if [ "$MERGED" = 0 ] && [ ! -f base/tools/merge_by_git ] && printf '%s' "$OUT" | grep -q "not accessible by integration" && [ -f base/tools/git_merge.sh ]; then
        if GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
      fi
      fi
      if [ "$GMRC" = 3 ]; then exit 1; fi
      # A group push that GitHub answered with 503/429 or a transport error can still have landed, and the fallback then
      # finds the file on main and stops for a rule ("already on main", or "not shorter" for a replacement): 4,566 merged
      # pull requests were told "merged first" and left uncredited (25 Nov - 1 Dec). Recognise this pull request's OWN
      # landed commit by git, never by GitHub's merged flag (it lags, and it is also set on another pull request with the
      # same head): a commit on main's first-parent chain (never inside a merged head's own history) titled "... (#PR)" with exactly two parents, the second this pinned head, changing
      # exactly this file. Any doubt (fetch failed, not found) keeps the rule outcome.
      # The first-parent chain is read from the shared commits-only graph (main_graph: seconds, a few MB), and only the
      # one candidate commit is fetched for its trees (--depth 2). A --depth 1000 fetch of main into base (a full
      # checkout) also pulls the trees and blobs of every merged head 1000 levels down: it never finished in 120 s
      # (1 Dec: >300 s and >700 MB even without blobs), so no pull request was ever recognised, and each try loaded GitHub.
      if [ "$MERGED" = 0 ] && [ "$GMRC" = 2 ]; then
        LANDED=""
        if LMAIN=$(timeout 30 git -C base ls-remote origin refs/heads/main 2>/dev/null | cut -f1) &&
           [[ $LMAIN =~ ^[0-9a-f]{40}$ ]] && main_graph "$LMAIN"; then
          while IFS=$'\t' read -r LC LP LS; do
            [[ $LS == *" (#$PR)" ]] || continue
            read -r LP1 LP2 LP3 <<< "$LP"
            if [[ -n ${LP2:-} && -z ${LP3:-} && $LP2 == "$HEAD_SHA" ]] &&
               timeout 60 git -C base fetch -q --no-tags --depth 2 origin "$LC" 2>/dev/null &&
               [[ "$(git -C base diff --name-only "$LP1" "$LC" 2>/dev/null || true)" == "$FPATH" ]]; then
              LANDED=$LC
            fi
            break
          done < <(git -C "$HEAD_GRAPH" log --first-parent -1000 --format='%H%x09%P%x09%s' "$LMAIN" 2>/dev/null || true)
        fi
        if [[ -n $LANDED ]]; then
          MERGED=1; MERGE_SHA="$LANDED"; touch merged-earlier.flag
          echo "merged by git (earlier grouped push): $LANDED"
        else
          echo "no landed commit of #$PR found on main (rule outcome kept)"
        fi
      fi
      if [ "$MERGED" = 1 ]; then
        tick merged
        # A merge made with GITHUB_TOKEN triggers no other workflow, so credit it here.
        if [[ -e writer-receipt.flag && -n ${CREDIT_RETRY_FILE:-} ]]; then
          CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$MERGE_SHA" bash base/tools/credit.sh "$PR" > credit-result.txt || true
          if jq -e '.ok == true' credit-result.txt >/dev/null 2>&1; then
            printf 'done %s %s %s\n' "$PR" "$HEAD_SHA" "$MERGE_SHA" >> "${CREDIT_RETRY_FILE%/*}/credit_attempts.log"
          fi
        else
          CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="${MERGE_SHA:-}" bash base/tools/credit.sh "$PR" || true
        fi
      elif [ "$GMRC" = 2 ] && grep -q "not shorter" git_merge.log; then
        printf 'a shorter proof was merged first\n' > reason.txt
        comment "Not merged: a proof of \`$PID\` at least as short was merged on main meanwhile (the shortest-proof rule is checked again when merging). This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "$GMRC" = 2 ] || { [ "$MODE" = new ] && gh api "repos/$REPO/contents/$FPATH?ref=main" >/dev/null 2>&1; }; then
        printf 'already on main: another proof of this problem was merged first\n' > reason.txt
        comment "Not merged: \`$FPATH\` is already on main (someone else's proof was merged first). This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "${REMERGE:-0}" -lt 6 ]; then
        # a refused merge is retried by the merger a few minutes later (the check itself is not re-run)
        touch remerge.flag
        if [ "${REMERGE:-0}" = 0 ]; then comment "Accepted. GitHub refused the merge for now (${OUT:0:160}); the merge is retried automatically in a few minutes, nothing for you to do."; fi
      else
        comment "Accepted, but GitHub kept refusing the merge (${OUT:0:200}). A maintainer will merge it; nothing for you to do."
      fi
    } ;;
  rejected) printf '%s\n' "$REASON" > reason.txt   # for the merger: the submission status on the site
    if [[ $PREFILED == 1 ]]; then
      # Final: labelled (the decision follows the pull request, not the head), explained once, closed.
      gh api "repos/$REPO/issues/$PR/labels" -f "labels[]=$PREFILED_LABEL" >/dev/null 2>&1 || true
      comment "**REJECTED for good**: this proof was $REASON. A proof may be filed only once its statement (or, for a step, its reduction) is on main; pushing to this pull request does not reopen it. [Run]($RUN_URL)" || true
      gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null
      echo "REJECTED for good (filed early): labelled $PREFILED_LABEL and closed"
      exit 0
    fi
    # GitHub allows about 80 comments a minute and 500 an hour (secondary rate limit, whatever the token): rejection
    # comments share one gate on the runner, one per 8 seconds. Over it, a check-proof rejection is shown by its red
    # check, and every rejection (batch ones too) shows its reason on the site (reason.txt), without a comment.
    # (Batch rejections used to wait for a later pass; they came back every 90 s and took most of the slots.)
    if comment_gate; then
      UPDATE_GUIDANCE=""
      case "$REASON" in
        "already proved: "*|*"has no Lean statement yet: send statements/"*|*"a step needs its reduction merged first: wait for reductions/"*)
          printf -v UPDATE_GUIDANCE '\n\nIf your agent is using an older copy of `tools/oma.sh`, sync its checkout with upstream main before filing again. [Submission instructions](%s/join.txt).' "${OMA_SITE:-https://lefttosolve.com}" ;;
      esac
      comment "**REJECTED**: $REASON. Push a fixed file to this pull request, or, if you will not fix it, please close it: every open pull request costs GitHub work on every merge, for everyone. [Run]($RUN_URL)$UPDATE_GUIDANCE"
    else
      echo "REJECTED without a comment (gate): the check and the site show it"
    fi ;;
  *)
    # A fault is ours (a download that failed, a runner problem): re-run the same check, up to 3 attempts.
    if [ "${RUN_ATTEMPT:-1}" -lt 3 ] && gh api -X POST "repos/$REPO/actions/runs/$RUN_ID/rerun" >/dev/null; then
      touch rerun.flag
      comment "**FAULT** (our side, not your proof): $REASON. Re-running the check automatically (attempt $((RUN_ATTEMPT + 1)) of 3). [Run]($RUN_URL)"
    else
      comment "**FAULT** (our side, not your proof): $REASON. Three attempts failed; a maintainer has been notified. Pushing any new commit also re-runs the check. [Run]($RUN_URL)"
    fi ;;
esac
