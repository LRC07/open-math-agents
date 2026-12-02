#!/usr/bin/env bash
# merger_loop.sh verdict(): a head that verdict_one.sh held for an earlier site receipt (tools/site_receipt.sh) is not
# given to a worker again (no API read, no site read) until its wait has passed: 600 s at the first hold, doubled at
# each hold of the same head, 3600 s at most. Not marked done while held. Any other outcome forgets the wait, and the
# switch turned off on main (.github/merger-site-yield) ends every wait at once.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/site_receipt.sh"
eval "$(sed -n '/^site_hold_save() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^verdict() {/,/^}/p' "$root/tools/merger_loop.sh")"
declare -F site_hold_save verdict >/dev/null
ROOT="$tmp"; B="$ROOT/base_1"
mkdir -p "$ROOT/done" "$B/tools" "$ROOT/base/.github"
switch() { printf '%s\n' "$1" > "$ROOT/base/.github/merger-site-yield"; }
# the slot's verdict_one.sh: counts its runs, sees the cache directory it is given, holds like the real one
cat > "$B/tools/verdict_one.sh" <<'SH'
echo "run $OMA_SITE_YIELD_DIR" >> "$MARK"
case "${HOLD:-}" in
  site) touch order_hold.flag; echo "held: site receipt 42 (2026-12-01T19:59:59.500Z) has proofs/mo-9.lean before this pull request" ;;
  down) touch order_hold.flag; echo "held: site receipt check failed for proofs/mo-9.lean (live switch on), asked again later" ;;
  flag) touch order_hold.flag; echo "held: statement mo-9 is flagged (content/open_review.json on main)" ;;
esac
SH
export MARK="$ROOT/runs"; : > "$MARK"
sha=$(printf '%040x' 7)
runs() { wc -l < "$MARK"; }
case_run() {  # $1 batch row id
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$sha" 3 "https://example.invalid/run" 0 1 success "batch #7" batch > /dev/null
}
wait_of() { local p n t; read -r p n t < "$ROOT/sitehold/$sha"; echo "$n $(( t - $(date -u +%s) ))"; }
near() { (( $1 - 5 <= $2 && $2 <= $1 )); }   # a wait of $1 seconds, read a moment later
switch on
# first hold: worker runs (with the shared cache directory), the wait is saved for this head, not done
HOLD=site case_run r1
[[ $(runs) == 1 ]] && grep -qx "run $ROOT/siteyield" "$MARK"
read -r n w < <(wait_of); [[ $n == 1 ]] && near 600 "$w"
[[ $(cut -d' ' -f1 "$ROOT/sitehold/$sha") == 7 ]]
[[ ! -e "$ROOT/done/r1.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
grep -q '#7: held for an earlier site receipt (hold 1), asked again in 600s' "$ROOT/vlog.txt"
# next scans within the wait: no worker, not done
HOLD=site case_run r2
case_run r3
[[ $(runs) == 1 && ! -e "$ROOT/done/r2.3" && ! -e "$ROOT/done/r3.3" ]]
grep -q '#7 run r2.3: held for an earlier site receipt (hold 1), asked again in [0-9]*s, no verdict yet' "$ROOT/vlog.txt"
# the wait passed: asked again, held again: the wait doubles, up to the maximum
expire() { local p n t; read -r p n t < "$ROOT/sitehold/$sha"; echo "$p $n $(( $(date -u +%s) - 1 ))" > "$ROOT/sitehold/$sha"; }
for want in "2 1200" "3 2400" "4 3600" "5 3600"; do
  expire; HOLD=site case_run "x${want% *}"
  read -r n w < <(wait_of); [[ $n == "${want% *}" ]] && near "${want#* }" "$w"
done
[[ $(runs) == 5 ]]
# a site that answers nothing trusted while live is held the same way
expire; HOLD=down case_run r6
read -r n w < <(wait_of); [[ $(runs) == 6 && $n == 6 ]] && near 3600 "$w"
# the receipt was rejected meanwhile: once asked again the head gets its verdict and its wait is forgotten
expire; case_run r7
[[ $(runs) == 7 && ! -e "$ROOT/sitehold/$sha" && -e "$ROOT/done/pr.7.$sha" ]]
# the switch turned off on main ends a wait at once (the worker no longer asks the site)
rm -f "$ROOT/done/pr.7.$sha"; HOLD=site case_run r8
[[ $(runs) == 8 && -e "$ROOT/sitehold/$sha" ]]
switch off; case_run r9
[[ $(runs) == 9 && ! -e "$ROOT/sitehold/$sha" && -e "$ROOT/done/pr.7.$sha" ]]
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=site case_run r10
rm -f "$ROOT/base/.github/merger-site-yield"; case_run r11
[[ $(runs) == 11 && ! -e "$ROOT/sitehold/$sha" ]]
# another hold (a flagged statement) saves no site wait; a saved wait that does not read is not used
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=flag case_run r12
[[ $(runs) == 12 && ! -e "$ROOT/sitehold/$sha" && ! -e "$ROOT/done/r12.3" ]]
mkdir -p "$ROOT/sitehold"; printf '7 x 9999999999\n' > "$ROOT/sitehold/$sha"; HOLD=flag case_run r13
[[ $(runs) == 13 && ! -e "$ROOT/sitehold/$sha" ]]
printf '../7;rm 1 9999999999\n' > "$ROOT/sitehold/$sha"; case_run r14
[[ $(runs) == 14 ]]
# the configured wait and maximum
rm -f "$ROOT/done/pr.7.$sha" "$ROOT/sitehold/$sha"
OMA_SITE_YIELD_RECHECK=100 OMA_SITE_YIELD_RECHECK_MAX=150 HOLD=site case_run r15
read -r n w < <(wait_of); [[ $n == 1 ]] && near 100 "$w"
expire; OMA_SITE_YIELD_RECHECK=100 OMA_SITE_YIELD_RECHECK_MAX=150 HOLD=site case_run r16
read -r n w < <(wait_of); [[ $n == 2 ]] && near 150 "$w"
echo 'Verified site-receipt holds in the merger loop: waits saved per head, doubled, capped, released by an answer or the switch.'
