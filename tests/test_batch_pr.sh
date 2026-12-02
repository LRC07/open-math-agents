#!/usr/bin/env bash
# tools/batch_pr.sh against a local origin, a stub checker, a stub gh and a stub credit: who may send a batch, the
# order of the checks (a proof with its own statement), what lands (one commit, head as second parent, accepted files
# only), what is credited and reported, the dry run, and a prerequisite that changes on main while the batch is checked.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
trap 'rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE=http://127.0.0.1:9   # no site: tools/site_batch.sh (in the loop) finds it not live

# stub gh: the pull request, the comment and the close are recorded
mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
args=" \$* "
if [[ \$args == *" -X POST "*"/comments "* ]]; then
  dest="$fx/comment.json"; [[ \$args == *"/issues/8/comments "* ]] && dest="$fx/comment.8.json"
  for (( i=1; i<=\$#; i++ )); do [[ \${!i} == --input ]] && { j=\$((i+1)); cp "\${!j}" "\$dest"; }; done; echo '{}'; exit 0
fi
if [[ \$args == *" -X PATCH "* ]]; then echo closed >> "$fx/closed"; echo '{}'; exit 0; fi
if [[ \$args == *"search/issues"* ]]; then cat "$fx/search.txt" 2>/dev/null || echo 7; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/7 "* ]]; then cat "$fx/pr.json"; exit 0; fi
if [[ \$args == *"repos/o/r/pulls/8 "* ]]; then cat "$fx/pr8.json"; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"
export PATH="$fx/bin:$PATH"

# stub checker (tools/batch_check.sh commit <dir> <pr> <commit>): the file the commit adds is rejected if main ($WS's
# HEAD) has it, if it says sorry, or if it is a proof whose statement is not in the checked tree; else accepted.
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in
  reductions/*) tgt=${id%.R*}; if [[ $tgt =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then pre=reductions/${BASH_REMATCH[1]}.lean; else pre=statements/$tgt.lean; fi ;;
  proofs/*) if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then pre=reductions/${BASH_REMATCH[1]}.lean; else pre=statements/$id.lean; fi ;;
esac
if [[ -n $pre && " ${FC_IDS:-} " != *" $id "* ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
[[ -n ${MOVE_MAIN_ON:-} && $f == "$MOVE_MAIN_ON" ]] && bash "$MOVE_MAIN_SCRIPT"
[[ -n ${MOVE_HEAD_ON:-} && $f == "$MOVE_HEAD_ON" ]] && jq '.head.sha = "0000000000000000000000000000000000000000"' "$PR_JSON" > "$PR_JSON.n" && mv "$PR_JSON.n" "$PR_JSON"
echo '{"verdict":"accepted","reason":""}'
EOF
export CHECK="$fx/check.sh" PR_JSON="$fx/pr.json"
# the site's list of open pull requests (filing order): none waiting, unless a test says otherwise
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$fx/order.json"; export BATCH_ORDER_FILE="$fx/order.json"
echo '{"earliest": {}}' > "$fx/receipts.json"; export BATCH_RECEIPTS_FILE="$fx/receipts.json"   # the site's queue: no receipts

setup() {  # main: statements/old.lean, statements/s2.lean, a stub credit; PR 7 head: the batch
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/comment.json" "$fx/closed" "$fx/credits.log" "$fx/pending"
  git init -q --bare -b main "$fx/origin.git"
  git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/tools" "$fx/seed/data" "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions"
  cat > "$fx/seed/tools/credit.sh" <<EOF
#!/usr/bin/env bash
f=\$(jq -r ".[0].filename" "\$CREDIT_FILES")
echo "\$1 \$f \$(jq -r .html_url "\$CREDIT_PR") \$MERGE_SHA" >> $fx/credits.log
if [[ -e $fx/pending && \$f == proofs/new.lean ]]; then echo '{"error":"not_formalized_yet"}'; else echo '{"ok":true}'; fi
EOF
  echo '{}' > "$fx/seed/data/catalog.json"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main   # statements long on main
  if [[ -n ${FRESH:-} ]]; then echo "fresh" > "$fx/seed/statements/fresh.lean"; git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "a statement lands now"; fi
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git -C "$fx/seed" checkout -q -b batch
  echo "new statement" > "$fx/seed/statements/new.lean"     # accepted
  echo "proof of new" > "$fx/seed/proofs/new.lean"          # accepted: its statement travels with it
  echo "proof of s2" > "$fx/seed/proofs/s2.lean"            # accepted (statement on main)
  echo "orphan" > "$fx/seed/proofs/orphan.lean"             # rejected: no statement
  echo "again" > "$fx/seed/statements/old.lean"             # rejected: already on main (modified statement)
  echo "sorry" > "$fx/seed/statements/bad.lean"             # rejected: sorry
  echo "notes" > "$fx/seed/README.md"                       # rejected: not a submission
  if [[ -n ${WITH_FC:-} ]]; then echo "fc proof" > "$fx/seed/proofs/Erdos1.lean"; fi
  if [[ -n ${FRESH:-} ]]; then echo "proof of fresh" > "$fx/seed/proofs/fresh.lean"; fi
  if [[ -n ${WITH_ODD:-} ]]; then echo "odd" > "$fx/seed/notes@x|y.md"; fi
  if [[ -n ${WITH_REDUCTION:-} ]]; then echo "r" > "$fx/seed/reductions/s2.R1.lean"; echo "step" > "$fx/seed/proofs/s2.R1.H1.lean"; fi
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch
  git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/7/head"
  head=$(git -C "$fx/seed" rev-parse HEAD)
  jq -n --arg h "$head" --arg t "${TITLE:-[batch] seven files}" --arg u "${AUTHOR:-Alice}" \
    '{number: 7, state: "open", title: $t, user: {login: $u}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/7", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr.json"
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws"
  git -C "$fx/ws" sparse-checkout set tools data reductions statements
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/.github" "$fx/repo/tools"
  cp "$here/tools/batch_pr.sh" "$here/tools/batch_lib.sh" "$here/tools/gh_get.sh" "$fx/repo/tools/"
}
run() { WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err"; }
due_now() {  # the held credit of batch 7 is due now: its ok marker says so (as 48 hours later)
  local r c
  for r in $(git --git-dir="$fx/origin.git" for-each-ref --format='%(refname)' refs/batch-credit/ok/7/); do
    c=$(git --git-dir="$fx/origin.git" rev-parse "$r"); git --git-dir="$fx/origin.git" update-ref -d "$r"
    git --git-dir="$fx/origin.git" update-ref refs/batch-credit/ok/7/1 "$c"
  done
}

# 1. Not titled [batch]: nothing happens (anyone may send a batch; the title is the opt-in).
TITLE="seven files" setup; rc=0; run || rc=$?
[[ $rc == 3 ]] || fail "untitled batch: rc $rc"

# 2. Dry run: the report, nothing pushed, nothing commented.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
DRY_RUN=1 run || fail "dry run failed: $(tail -3 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json ]] || fail "dry run changed something"
grep -q '3 would be merged' "$fx/out" || fail "dry run report: $(head -2 "$fx/out")"

# 3. The batch: one commit, head as second parent, accepted files only, each credited, one report.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
run || fail "batch failed: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^1") == "$main0" ]] || fail "first parent is not main"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head" ]] || fail "second parent is not the head"
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean proofs/s2.lean statements/new.lean " ]] || fail "landed: $changes"
# proofs/new.lean came with its own statement: held; the statement and proofs/s2.lean are credited now
[[ $(wc -l < "$fx/credits.log") == 2 ]] && grep -qF "7 proofs/s2.lean https://github.com/o/r/pull/7#proofs/s2.lean $tip" "$fx/credits.log" &&
  ! grep -q "proofs/new.lean" "$fx/credits.log" || fail "credits: $(cat "$fx/credits.log")"
body=$(jq -r .body "$fx/comment.json")
for want in '3 merged in' '`proofs/orphan.lean` | rejected | no statement' '`statements/old.lean` | rejected' \
            '`statements/bad.lean` | rejected | uses sorry' '`README.md` | rejected | not a submission' \
            '`proofs/new.lean` | merged, credit held until' '`proofs/s2.lean` | merged |' 'once the statement is 48 hours old'; do
  grep -qF -- "$want" <<< "$body" || fail "report lacks: $want"
done
[[ ! -e $fx/closed ]] || fail "a batch with merges was closed"
git --git-dir="$fx/origin.git" log -1 --format=%s "$tip" | grep -qx '\[batch\] 3 files from @Alice (#7)' || fail "commit subject"
[[ -n $(git --git-dir="$fx/origin.git" for-each-ref "refs/batch-credit/ok/7/") ]] || fail "no ok marker after a batch with held credit"
! git --git-dir="$fx/origin.git" show-ref -q --verify refs/batch-credit/paid/7 || fail "paid marker with credit still held"

# 4. A prerequisite that changes on main while the batch is checked: that proof is left out, the rest lands.
setup
cat > "$fx/move.sh" <<EOF
#!/usr/bin/env bash
d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; echo "s2 corrected" > "\$d/c/statements/s2.lean"
git -C "\$d/c" commit -qam "fix s2"; git -C "\$d/c" push -q origin main; rm -rf "\$d"
EOF
MOVE_MAIN_ON=proofs/s2.lean MOVE_MAIN_SCRIPT="$fx/move.sh" run || fail "moved main: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "after a moved prerequisite landed: $changes"
jq -r .body "$fx/comment.json" | grep -qF 'statements/s2.lean changed on main' || fail "no reason for the left-out proof"

# 5. Nothing accepted: a report and the pull request is closed.
setup
git -C "$fx/seed" checkout -q main && git -C "$fx/seed" checkout -q -b bad
mkdir -p "$fx/seed/proofs"; echo "orphan" > "$fx/seed/proofs/orphan.lean"; git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm bad
git -C "$fx/seed" push -q -f "file://$fx/origin.git" "HEAD:refs/pull/7/head"
jq --arg h "$(git -C "$fx/seed" rev-parse HEAD)" '.head.sha = $h' "$fx/pr.json" > "$fx/pr2" && mv "$fx/pr2" "$fx/pr.json"
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
run || fail "empty batch: $(tail -3 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && -e $fx/closed ]] || fail "empty batch not closed or main moved"
jq -r .body "$fx/comment.json" | grep -qF 'none merged' || fail "empty batch report"
# 6. A reduction left out at landing takes the proofs of its steps with it.
WITH_REDUCTION=1 setup
MOVE_MAIN_ON=reductions/s2.R1.lean MOVE_MAIN_SCRIPT="$fx/move.sh" run || fail "reduction case: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
changes=$(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | sort | tr '\n' ' ')
[[ $changes == "proofs/new.lean statements/new.lean " ]] || fail "reduction case landed: $changes"
body=$(jq -r .body "$fx/comment.json")
grep -qF '`reductions/s2.R1.lean` | rejected | statements/s2.lean changed on main' <<< "$body" || fail "reduction reason"
grep -qF '`proofs/s2.R1.H1.lean` | rejected | its prerequisite reductions/s2.R1.lean in this batch was not merged' <<< "$body" || fail "step proof reason"

# 7. Held credit: the sweep sends it once due (and comments nothing), unless the statement is flagged by then.
setup; run || fail "held: $(tail -5 "$fx/err")"
rm -f "$fx/comment.json"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "early sweep: $(tail -5 "$fx/err")"
[[ $(wc -l < "$fx/credits.log") == 2 ]] || fail "the sweep paid held credit before its marker's due time"
due_now
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep: $(tail -5 "$fx/err")"
grep -qF "7 proofs/new.lean https://github.com/o/r/pull/7#proofs/new.lean" "$fx/credits.log" || fail "sweep did not credit the held proof: $(cat "$fx/credits.log")"
[[ $(wc -l < "$fx/credits.log") == 3 && ! -e $fx/comment.json ]] || fail "sweep resent or commented: $(cat "$fx/credits.log")"
git --git-dir="$fx/origin.git" show-ref -q --verify refs/batch-credit/paid/7 || fail "no paid marker once all credit went out"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep again: $(tail -5 "$fx/err")"
[[ $(wc -l < "$fx/credits.log") == 3 ]] || fail "a paid batch was swept again: $(cat "$fx/credits.log")"
# 7b. A proof of a statement that reached main less than 48 h earlier by another path (not this batch) is held too.
FRESH=1 setup; run || fail "fresh statement: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/fresh.lean` | merged, credit held until' || fail "a proof of a fresh statement was not held: $(jq -r .body "$fx/comment.json" | head -12)"
! grep -q "proofs/fresh.lean" "$fx/credits.log" || fail "a proof of a fresh statement was credited at once"
grep -q "proofs/s2.lean" "$fx/credits.log" || fail "a proof of an old statement was held"
# 7c. Odd file names are escaped in the report table.
WITH_ODD=1 setup; run || fail "odd name: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`notes&#64;x\|y.md` | rejected' || fail "odd name not escaped: $(jq -r .body "$fx/comment.json" | grep -i notes)"
setup; run || fail "flagged: $(tail -5 "$fx/err")"
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": {"new": {"why": "trivial"}}}' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm flag && git -C "$d/c" push -q origin main; rm -rf "$d"
due_now
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "sweep flagged: $(tail -5 "$fx/err")"
! grep -q "proofs/new.lean" "$fx/credits.log" || fail "a proof of a flagged statement was credited"
grep -qF 'withheld: statements/new.lean is flagged' "$fx/out" || fail "flagged not reported in the sweep log"
CREDIT_ONLY=1 run || fail "credit-only: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '| `proofs/new.lean` | held until' || fail "credit-only report"

# 8. The pull request changes while it is checked: nothing lands, it stays open for a retry.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rc=0
MOVE_HEAD_ON=proofs/s2.lean run || rc=$?
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "moved head: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'changed while it was checked' || fail "moved head report"
# 8b. In the loop a moved head is tried again without a comment; the third time the batch is closed.
for k in 1 2 3; do
  setup; rm -f "$fx/comment.json"; rc=0
  BATCH_MOVED_DIR="$fx/moved" MOVE_HEAD_ON=proofs/s2.lean run || rc=$?
  if (( k < 3 )); then [[ $rc != 0 && ! -e $fx/comment.json && ! -e $fx/closed ]] || fail "moved head $k: commented or closed (rc $rc)"; fi
done
jq -r .body "$fx/comment.json" | grep -qF 'changed three times' && [[ -e $fx/closed ]] || fail "moved head 3: not closed"
rm -rf "$fx/moved"

# 9. GitHub refuses the push: nothing lands, it stays open for a retry.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\nexit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
sleep() { :; }; export -f sleep; rc=0
run || rc=$?
unset -f sleep
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "refused push: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'refused the push' || fail "refused push report"
# 10. A proof of a catalogue problem (statement imported from FormalConjectures, no statements/ file) lands.
WITH_FC=1 setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
FC_IDS=Erdos1 run || fail "catalogue proof: $(tail -5 "$fx/err")"
git --git-dir="$fx/origin.git" diff --name-only "$main0" main | grep -qx proofs/Erdos1.lean || fail "catalogue proof not landed"

# 11. GitHub unreachable when landing: nothing lands, the pull request stays open.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/usr/bin/env bash\nmv "%s/origin.git" "%s/origin.gone"\n' "$fx" "$fx" > "$fx/gone.sh"
sleep() { :; }; export -f sleep; rc=0
MOVE_MAIN_ON=proofs/s2.lean MOVE_MAIN_SCRIPT="$fx/gone.sh" run || rc=$?
unset -f sleep; mv "$fx/origin.gone" "$fx/origin.git"
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "unreachable: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'could not be read' || fail "unreachable report"
# 12. --queue: every open [batch] pull request, each in its own run.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/batch_pr.sh" --queue > "$fx/out" 2> "$fx/err" || fail "queue: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "queue merged nothing"
# 12b. --loop: open batches as they come, each once (a batch left open waits BATCH_RETRY_MINUTES), the sweep first;
# it stops starting batches at its end; two landings are BATCH_PUSH_GAP apart.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/credits.log"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=4 BATCH_IDLE_SLEEP=1 HOLD_HOURS=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" ]] || fail "loop merged nothing"
[[ $(git --git-dir="$fx/origin.git" rev-list --first-parent --count "$main0..main") == 1 ]] || fail "loop landed the batch more than once"
[[ -s $fx/bc.last-push ]] || fail "loop did not record its landing"
# another shard's loop leaves batch 7 alone
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 BATCH_SHARDS=2 BATCH_SHARD=0 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "loop shard: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "shard 0 of 2 took batch 7"
echo $(( $(date +%s) - 10 )) > "$fx/bc.stamp"; t0=$(date +%s)
setup
WS="$fx/ws" BC="$fx/bc" BATCH_PUSH_GAP=12 BATCH_PUSH_STAMP="$fx/bc.stamp" bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" ||
  fail "push gap: $(tail -5 "$fx/err")"
(( $(date +%s) - t0 >= 2 )) && grep -q 'push gap: landing in' "$fx/err" || fail "the push gap was not kept"
# 12c. The loop lands the batches it checked together: ONE push, each batch's commit on the one before (its head as
# second parent); a file both carry lands from the first only; each is credited and reported as alone.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/comment.8.json"
git -C "$fx/seed" checkout -q -b batch8 main
mkdir -p "$fx/seed/proofs"; echo "eight" > "$fx/seed/statements/eight.lean"; echo "another proof of s2" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8 && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Bob"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Bob\n' > "$fx/search.txt"
# counts the pushes that update main (the credit markers are pushes to refs/batch-credit/*, not to main)
printf '#!/bin/sh\nwhile read -r o n r; do [ "$r" = refs/heads/main ] || continue; c=$(cat "%s/pushes" 2>/dev/null || echo 0); echo $((c + 1)) > "%s/pushes"; done\n' "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"; rm -f "$fx/pushes"
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=3 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "group loop: $(tail -5 "$fx/err")"
rm -f "$fx/origin.git/hooks/pre-receive" "$fx/search.txt"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(cat "$fx/pushes" 2>/dev/null) == 1 ]] || fail "the group took $(cat "$fx/pushes" 2>/dev/null) pushes: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^2") == "$head8" && $(git --git-dir="$fx/origin.git" rev-parse "$tip^1^2") == "$head" &&
   $(git --git-dir="$fx/origin.git" rev-parse "$tip^1^1") == "$main0" ]] || fail "group chain: $(git --git-dir="$fx/origin.git" log --format='%h %p %s' -3 main) // $(cat "$fx/bc.group.log" 2>/dev/null | tail -5)"
[[ $(git --git-dir="$fx/origin.git" show "$tip:proofs/s2.lean") == "proof of s2" ]] || fail "the second batch's copy of a file replaced the first's"
git --git-dir="$fx/origin.git" cat-file -e "$tip:statements/eight.lean" || fail "the second batch's own file did not land"
jq -r .body "$fx/comment.json" | grep -qF '3 merged in' || fail "group: report of #7"
jq -r .body "$fx/comment.8.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier open batch from another author (#7) has this file' || fail "group: report of #8: $(jq -r .body "$fx/comment.8.json" 2>/dev/null | head -8)"
grep -qF "8 statements/eight.lean https://github.com/o/r/pull/8#statements/eight.lean $tip" "$fx/credits.log" || fail "group: credit of #8: $(cat "$fx/credits.log")"
git -C "$fx/seed" checkout -q batch
# 12d. The group's push fails every time: nothing lands, and neither pull request is closed (not even #8, whose shared
# file was left to #7's copy in the chain that never landed).
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rm -f "$fx/comment.8.json"
git -C "$fx/seed" checkout -q -b batch8b main
mkdir -p "$fx/seed/proofs"; echo "another proof of s2" > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm batch8b && git -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/8/head"
head8=$(git -C "$fx/seed" rev-parse HEAD)
jq -n --arg h "$head8" '{number: 8, state: "open", title: "[batch] eight", user: {login: "Alice"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/8", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr8.json"
printf '7 Alice\n8 Alice\n' > "$fx/search.txt"
printf '#!/bin/sh\necho "remote: internal error" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
sleep() { :; }; export -f sleep
WS="$fx/ws" BC="$fx/bc" BATCH_LOOP_SECONDS=2 BATCH_IDLE_SLEEP=1 \
  bash "$fx/repo/tools/batch_pr.sh" --loop > "$fx/out" 2> "$fx/err" || fail "failed group loop: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive" "$fx/search.txt"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a failed group changed main"
[[ ! -e $fx/closed ]] || fail "a failed group closed a pull request: $(cat "$fx/closed")"
git -C "$fx/seed" checkout -q batch
# 12e. Filing order with single pull requests: an earlier open one from another author keeps its problem's file out of
# the batch; the same author's, or a later one, does not; without the site's list nothing is checked (tried later).
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {"proofs/s2.lean": {"pr": 5, "by": "Carol"}, "proofs/orphan.lean": {"pr": 9, "by": "Dan"}}}' > "$fx/order.json"
run || fail "filing order: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier open pull request from another author (#5)' || fail "filing order: s2 not held back: $(jq -r .body "$fx/comment.json" | head -12)"
jq -r .body "$fx/comment.json" | grep -qF '`statements/new.lean` | merged' || fail "filing order: a file nobody else has was held back"
! git --git-dir="$fx/origin.git" cat-file -e "$(git --git-dir="$fx/origin.git" rev-parse main):proofs/s2.lean" 2>/dev/null || fail "filing order: s2 landed"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$fx/order.json"
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main); rc=0
BATCH_ORDER_FILE="$fx/no-such-file" run || rc=$?
[[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/comment.json ]] || fail "filing order unreadable: rc $rc"
echo '{"asOf": "2026-11-30T00:00:00Z", "earliest": {}}' > "$fx/stale.json"; rc=0
BATCH_ORDER_FILE="$fx/stale.json" run || rc=$?
[[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a list older than the batch was trusted: rc $rc"
# the merger's listing start time (listedFrom), when published, decides instead of the 30-minute margin
echo '{"asOf": "2099-01-01T00:00:00Z", "listedFrom": "2026-11-30T23:00:00Z", "earliest": {}}' > "$fx/early-listing.json"; rc=0
BATCH_ORDER_FILE="$fx/early-listing.json" run || rc=$?
[[ $rc == 4 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a listing begun before the batch was trusted: rc $rc"
echo '{"asOf": "2026-12-01T00:05:00Z", "listedFrom": "2026-12-01T00:01:00Z", "earliest": {}}' > "$fx/late-listing.json"
BATCH_ORDER_FILE="$fx/late-listing.json" run || fail "a listing begun after the batch was refused: $(tail -3 "$fx/err")"
# 12e2. Filing order with the site's receipts: an earlier receipt from another author keeps its file out of the batch.
setup
echo '{"earliest": {"proofs/s2.lean": {"seq": 9, "handle": "zoe", "receivedAt": "2026-11-30T00:00:00.000Z"}, "statements/new.lean": {"seq": 10, "handle": "zoe", "receivedAt": "2026-12-02T00:00:00.000Z"}}}' > "$fx/receipts.json"
run || fail "receipt order: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | an earlier submission received by the site (receipt 9)' || fail "an earlier receipt did not go first"
jq -r .body "$fx/comment.json" | grep -qF '`statements/new.lean` | merged' || fail "a later receipt held a batch file back"
# 12e3. The site's live switch off (a rollback): its queued receipts hold nothing back.
setup
echo '{"enabled": true, "live": false, "earliest": {"proofs/s2.lean": {"seq": 9, "handle": "zoe", "receivedAt": "2026-11-30T00:00:00.000Z"}}}' > "$fx/receipts.json"
run || fail "receipts while not live: $(tail -5 "$fx/err")"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | merged' || fail "a receipt held a batch file back while the site is not live"
echo '{"earliest": {}}' > "$fx/receipts.json"
# 12f. Review flags that cannot be read: nothing lands, nothing is closed (never read as "nothing flagged").
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": ' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "broken flags" && git -C "$d/c" push -q origin main; rm -rf "$d"
main0=$(git --git-dir="$fx/origin.git" rev-parse main)
sleep() { :; }; export -f sleep; rc=0
run || rc=$?
unset -f sleep
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "unreadable flags: something landed or was closed (rc $rc)"
# 13. A proof of a statement already flagged on main is not merged (as the merger holds it).
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/content"
echo '{"flagged": {"s2": {"why": "mis-stated"}}}' > "$d/c/content/open_review.json"
git -C "$d/c" add -A && git -C "$d/c" commit -qm flag && git -C "$d/c" push -q origin main; rm -rf "$d"
run || fail "flagged on main: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
! git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | grep -qx proofs/s2.lean || fail "proof of a flagged statement merged"
jq -r .body "$fx/comment.json" | grep -qF '`proofs/s2.lean` | rejected | its statement is flagged' || fail "flagged reason"

# 14. A dry-run sweep sends no credit.
setup; run || fail "dry sweep setup: $(tail -5 "$fx/err")"
rm -f "$fx/credits.log"
WS="$fx/ws" BC="$fx/bc" HOLD_HOURS=0 DRY_RUN=1 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "dry sweep: $(tail -5 "$fx/err")"
[[ ! -e $fx/credits.log ]] || fail "a dry-run sweep sent credit: $(cat "$fx/credits.log")"
# 15. Another push lands first twice (main moves every minute or two in production): the batch lands on the third try.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\ngrep -q " refs/heads/main$" || exit 0   # only pushes to main race (not the credit markers)\nn=$(cat "%s/races" 2>/dev/null || echo 0); echo $((n + 1)) > "%s/races"\n[ "$n" -ge 2 ] && exit 0\necho "cannot lock ref refs/heads/main: is at 1111 but expected 2222" >&2; exit 1\n' "$fx" "$fx" > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"; rm -f "$fx/races"
sleep() { :; }; export -f sleep
run || fail "race: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) != "$main0" && $(cat "$fx/races") == 3 ]] || fail "race: races $(cat "$fx/races" 2>/dev/null)"
grep -q 'push 1 refused' "$fx/err" && grep -q 'push 2 refused' "$fx/err" || fail "race not logged"
# 16. The head moves between landing attempts: nothing lands and the pull request stays open.
setup; main0=$(git --git-dir="$fx/origin.git" rev-parse main)
printf '#!/bin/sh\necho "cannot lock ref refs/heads/main: is at 1111 but expected 2222" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
# The contributor pushes while the batch job waits between attempts (a hook may not move refs during a push).
eval "sleep() { git --git-dir='$fx/origin.git' update-ref refs/pull/7/head \$(git --git-dir='$fx/origin.git' rev-parse main); }"
export -f sleep; rc=0
run || rc=$?
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $rc != 0 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && ! -e $fx/closed ]] || fail "head moved between attempts: rc $rc"
jq -r .body "$fx/comment.json" | grep -qF 'changed while it was checked' || fail "moved-between-attempts report"
echo "batch pull requests: all checks passed"
