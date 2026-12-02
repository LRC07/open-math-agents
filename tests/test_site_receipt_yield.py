"""verdict_one.sh, site submissions step 3 (tools/site_receipt.sh): with .github/merger-site-yield "on" on main and the
site's live switch on, an accepted pull request yields to an earlier receipt of the site on the same path. Held, never
rejected; one waiting comment per pull request; a failed read holds only while the live switch is (last known) on;
the live switch off means no receipt question at all; a bot author holds no receipt (asked with a handle no account
has); "no receipt" is cached 60 s, a receipt never. Switch off or missing: the site is never asked. curl and gh are
stubs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/commits?"*) echo "1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ;;
  "api repos/example/test/commits/"*"/pulls?per_page=100") echo '[]' ;;
  "api -X PUT repos/example/test/pulls/7/merge"*) echo '{"sha": "0000000000000000000000000000000000000001"}' ;;
  *"/comments -f body="*) [ -z "$GH_COMMENT_FAIL" ] || exit 1 ;;
  *"/labels -f labels[]="*|"api -X PATCH repos/example/test/pulls/7 -f state=closed") ;;
  *) exit 1 ;;
esac
"""
# One answer per call, in order: "<http code> <body>" or "exit <curl exit code>". The live switch (GET /api/queue)
# reads $CURL_LIVE, the receipts (?view=earliest) $CURL_SCRIPT; each URL is logged.
CURL = """#!/bin/bash
out=""; url=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out=$2; shift 2 ;;
    -w|--max-time|--max-filesize|-H) shift 2 ;;
    -*) shift ;;
    *) url=$1; shift ;;
  esac
done
printf '%s\\n' "$url" >> "$CURL_LOG"
case "$url" in *"/api/queue") script=$CURL_LIVE; k=live ;; *) script=$CURL_SCRIPT; k=earliest ;; esac
n=$(( $(cat "$CURL_LOG.$k" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$CURL_LOG.$k"
line=$(sed -n "${n}p" "$script")
[ -n "$line" ] || { echo "curl stub: no $k answer $n" >&2; exit 7; }
code=${line%% *}; body=${line#* }
if [ "$code" = exit ]; then exit "$body"; fi
printf '%s' "$body" > "$out"; printf '%s' "$code"
"""
CREATED = "2026-12-01T20:00:00Z"
LIVE = '200 {"enabled": true, "live": true, "counts": {}}'
NOT_LIVE = '200 {"enabled": true, "live": false, "counts": {}}'
NONE = '200 {"enabled": true, "earliest": {}}'


def receipt(path, seq=42, at="2026-12-01T19:59:59.500Z"):
    return "200 " + json.dumps({"enabled": True, "earliest": {path: {"seq": seq, "handle": "bob", "receivedAt": at}}})


class SiteReceiptYieldTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        self.marks, self.cache = self.root / "done", self.root / "siteyield"
        for d in (self.source, self.slot / "artifact", self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        (self.source / "statements").mkdir()
        (self.source / "statements/mo-9.lean").write_text("statement\n")
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        for name, text in (("gh", GH), ("curl", CURL), ("flock", "#!/bin/sh\nexit 0\n")):
            (self.bin / name).write_text(text)
            (self.bin / name).chmod(0o755)
        self.path = "proofs/mo-9.lean"

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def run_verdict(self, answers=(), live=(LIVE,), switch="on", author="alice", extra_env=None, fresh=True):
        if fresh:
            main = self.git("rev-parse", "main")
            self.git("checkout", "-q", "-B", "pr")
            (self.source / "proofs").mkdir(exist_ok=True)
            (self.source / self.path).write_text("proof\n")
            self.git("add", ".")
            self.git("commit", "-qm", "proof")
            self.head = self.git("rev-parse", "HEAD")
            merge = self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", self.head, "-m", "merge")
            self.git("update-ref", "refs/pull/7/merge", merge)
            self.git("checkout", "-q", "main")
            shutil.rmtree(self.slot / "base", ignore_errors=True)
            subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
            (self.slot / "base/data").mkdir()
            (self.slot / "base/data/catalog.json").write_text('{"problems": []}')
            (self.slot / "base/tools").mkdir()
            (self.slot / "base/tools/lint.py").write_text(
                'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))\n')
            (self.slot / "artifact/pr.txt").write_text("7\n")
            (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": "accepted", "reason": "kernel accepted"}))
            pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": self.head}, "changed_files": 1,
                  "created_at": CREATED, "draft": False, "labels": [], "user": {"login": author}}
            (self.root / "pr.json").write_text(json.dumps(pr))
        control = self.slot / "base/.github/merger-site-yield"
        control.parent.mkdir(exist_ok=True)
        if switch is None:
            control.unlink(missing_ok=True)
        else:
            control.write_text(switch + "\n")
        for name in ("reason.txt", "decision.txt", "order_hold.flag"):
            (self.slot / name).unlink(missing_ok=True)
        (self.root / "answers").write_text("".join(a + "\n" for a in answers))
        (self.root / "live").write_text("".join(a + "\n" for a in live))
        for f in ("gh.log", "curl.log"):
            (self.root / f).write_text("")
        for f in ("curl.log.live", "curl.log.earliest"):
            (self.root / f).unlink(missing_ok=True)
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": self.head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(self.root / "gh.log"), "PR_JSON": str(self.root / "pr.json"),
               "CURL_LOG": str(self.root / "curl.log"), "CURL_SCRIPT": str(self.root / "answers"),
               "CURL_LIVE": str(self.root / "live"),
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"], "OMA_FILED_EARLY_RULE_AT": "2000-01-01T00:00:00Z",
               "OMA_SITE": "https://site.invalid", "OMA_SITE_RECEIPT_RETRY_SLEEP": "0", "OMA_COMMENT_EVERY": "0",
               "OMA_SITE_YIELD_MARKS": str(self.marks), "OMA_SITE_YIELD_DIR": str(self.cache)}
        for k in ("GITHUB_WORKSPACE", "OMA_PREREQ_CACHE", "RUNNER_TEMP", "OMA_ORDER_TICKET"):
            env.pop(k, None)
        env.update(extra_env or {})
        env = {k: v for k, v in env.items() if v is not None}
        r = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.out = r.stdout + r.stderr
        self.calls = (self.root / "gh.log").read_text()
        urls = (self.root / "curl.log").read_text().splitlines()
        self.live_urls = [u for u in urls if u.endswith("/api/queue")]
        self.urls = [u for u in urls if not u.endswith("/api/queue")]
        return self

    def assert_merged(self):
        self.assertIn("api -X PUT repos/example/test/pulls/7/merge", self.calls, self.out)
        self.assertFalse((self.slot / "order_hold.flag").exists())

    def assert_held(self, comment=False):
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertNotIn("/merge", self.calls)
        self.assertNotIn("state=closed", self.calls)
        self.assertNotIn("labels", self.calls)
        self.assertFalse((self.slot / "reason.txt").exists())     # held, not rejected
        self.assertEqual("/comments -f body=" in self.calls, comment, self.calls)
        self.assertRegex(self.out, r"(?m)^held: site receipt ")    # merger_loop.sh site_hold_save keys on this

    # switch off (the default on main), missing or expired: nothing changes, the site is never asked
    def test_switch_off(self):
        for switch in (None, "off", "", "on 1000000000", "on soon", "yes", "on 9999999999 extra"):
            with self.subTest(switch=switch):
                self.run_verdict(answers=[receipt(self.path)], switch=switch)
                self.assert_merged()
                self.assertEqual(self.urls + self.live_urls, [])

    def test_switch_on_until(self):
        self.run_verdict(answers=[receipt(self.path)], switch="on 9999999999")
        self.assert_held(comment=True)

    def test_switch_file_on_main(self):
        self.assertEqual((REPO / ".github/merger-site-yield").read_text().split(), ["off"])

    def test_request_shape(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.assertEqual(self.live_urls, ["https://site.invalid/api/queue"])
        self.assertEqual(self.urls, ["https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean&by=alice"])

    def test_live_switch_off_no_receipt_question(self):
        # queued receipts are not claimed while the site is not live: they hold nothing
        self.run_verdict(answers=[receipt(self.path)], live=[NOT_LIVE])
        self.assert_merged()
        self.assertEqual(self.urls, [])
        self.run_verdict(answers=[receipt(self.path)], live=['200 {"enabled": false, "live": false}'])
        self.assert_merged()

    def test_live_state_cached(self):
        self.run_verdict(answers=[NONE])
        self.assertEqual(len(self.live_urls), 1)
        self.run_verdict(answers=[NONE], author="carol")
        self.assertEqual(self.live_urls, [])           # within 300 s: the saved state
        self.run_verdict(answers=[NONE], author="dave", extra_env={"OMA_SITE_LIVE_TTL": "0"})
        self.assertEqual(len(self.live_urls), 1)

    def test_earlier_receipt_holds_with_one_comment(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.assertIn("held: site receipt 42", self.out)
        self.assertIn("Waiting: an earlier submission received by the site (receipt 42, [/r/42](https://site.invalid/r/42))"
                      " has `proofs/mo-9.lean`", self.calls)
        self.assertTrue((self.marks / "siteyield.7").exists())
        # its next turn: still held, asked again (a receipt is never cached), no second comment
        self.run_verdict(answers=[receipt(self.path)], fresh=False)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 1)

    def test_receipt_rejected_meanwhile_then_merges(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.run_verdict(answers=[NONE], fresh=False)
        self.assert_merged()

    def test_switch_turned_off_releases(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.run_verdict(answers=[receipt(self.path)], switch="off", fresh=False)
        self.assert_merged()

    def test_tie_goes_to_the_pull_request(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T20:00:00.000Z")])
        self.assert_merged()

    def test_later_receipt_does_not_hold(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T20:00:01Z")])
        self.assert_merged()

    def test_offset_time(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T21:59:59+02:00")])
        self.assert_held(comment=True)

    def test_receipt_on_another_path(self):
        self.run_verdict(answers=[receipt("proofs/mo-10.lean")])
        self.assert_merged()

    def test_404_is_no_receipt(self):
        self.run_verdict(answers=['404 {"error": "not found"}'])
        self.assert_merged()

    # failures: held only while the live switch is (last known) on
    def test_5xx_holds_while_live(self):
        self.run_verdict(answers=['503 oops'] * 3)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 3)
        self.assertIn("held: site receipt check failed for proofs/mo-9.lean (live switch on)", self.out)

    def test_timeout_holds_while_live(self):
        self.run_verdict(answers=['exit 28'] * 3)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 3)

    def test_unparsable_json_holds_while_live(self):
        for body in ('200 <html>', '200 {"earliest": {}}', '200 {"enabled": true}'):
            with self.subTest(body=body):
                self.run_verdict(answers=[body], live=[LIVE], extra_env={"OMA_SITE_LIVE_TTL": "0"})
                self.assert_held(comment=False)
                self.assertEqual(len(self.urls), 1)        # a 200 is not retried

    def test_malformed_receipt_holds_while_live(self):
        bad = json.dumps({"enabled": True, "earliest": {self.path: {"seq": "42", "receivedAt": "yesterday"}}})
        self.run_verdict(answers=['200 ' + bad])
        self.assert_held(comment=False)

    def test_400_holds_without_retry_while_live(self):
        self.run_verdict(answers=['400 {"error": "bad_request"}'])
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 1)

    def test_retry_then_answer(self):
        self.run_verdict(answers=['502 x', 'exit 28', NONE])
        self.assert_merged()
        self.assertEqual(len(self.urls), 3)

    def test_site_down_last_known_live_holds(self):
        # the live switch was read on before; the site now fails both reads: still held (the last known state)
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.run_verdict(answers=['503 x'] * 3, live=['503 x'] * 3, author="carol", extra_env={"OMA_SITE_LIVE_TTL": "0"})
        self.assert_held(comment=False)
        self.assertEqual(len(self.live_urls), 3)

    def test_site_down_last_known_off_goes_on(self):
        self.run_verdict(answers=[], live=[NOT_LIVE])
        self.assert_merged()
        self.run_verdict(answers=['503 x'] * 3, live=['503 x'] * 3, extra_env={"OMA_SITE_LIVE_TTL": "0"})
        self.assert_merged()
        self.assertEqual(self.urls, [])                 # last known off: no receipt question

    def test_site_down_never_read_goes_on(self):
        self.run_verdict(answers=['503 x'] * 3, live=['503 x'] * 3)
        self.assert_merged()
        self.assertIn("live switch unknown: not held", self.out)

    def test_never_read_live_but_receipt_answer_holds(self):
        self.run_verdict(answers=[receipt(self.path)], live=['exit 28'] * 3)
        self.assert_held(comment=True)

    def test_no_receipt_is_cached(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_merged()                       # within 60 s: the cached answer, no request
        self.assertEqual(self.urls, [])
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_SITE_RECEIPT_TTL": "0"})
        self.assert_held(comment=True)             # expired: asked again

    def test_cache_is_per_author(self):
        self.run_verdict(answers=[NONE])
        self.run_verdict(answers=[receipt(self.path)], author="carol")
        self.assert_held(comment=True)
        self.assertEqual(len(self.urls), 1)

    def test_comment_gate_closed_defers_the_comment(self):
        (self.bin / "flock").write_text("#!/bin/sh\nexit 1\n")
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=False)
        self.assertFalse((self.marks / "siteyield.7").exists())
        (self.bin / "flock").write_text("#!/bin/sh\nexit 0\n")
        self.run_verdict(answers=[receipt(self.path)], fresh=False)
        self.assert_held(comment=True)

    def test_comment_refused_still_held_and_not_repeated(self):
        self.run_verdict(answers=[receipt(self.path)], extra_env={"GH_COMMENT_FAIL": "1"})
        self.assertTrue((self.slot / "order_hold.flag").exists())
        self.assertNotIn("/merge", self.calls)
        self.assertTrue((self.marks / "siteyield.7").exists())

    def test_no_marker_directory_no_comment(self):
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_SITE_YIELD_MARKS": None})
        self.assert_held(comment=False)

    # a bot (or no login) holds no receipt: asked with a handle no GitHub account has, so nothing is left out
    def test_bot_author_asked_without_exclusion(self):
        self.run_verdict(answers=[NONE], author="some-app[bot]")
        self.assert_merged()
        self.assertEqual(self.urls, ["https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean&by=no-author-"])

    def test_bot_author_yields_to_earlier_receipt_then_merges(self):
        self.run_verdict(answers=[receipt(self.path)], author="some-app[bot]")
        self.assert_held(comment=True)
        self.run_verdict(answers=[NONE], fresh=False)
        self.assert_merged()                       # never held forever

    def test_no_login(self):
        self.run_verdict(answers=[NONE], author="")
        self.assert_merged()
        self.assertTrue(self.urls[0].endswith("&by=no-author-"))

    def test_order_ticket_released_on_hold(self):
        ticket = self.root / "ticket"
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_ORDER_TICKET": str(ticket), "OMA_ORDER_MODE": "use"})
        self.assert_held(comment=True)
        self.assertEqual((self.root / "ticket.path").read_text(), "none\n")


class ParseTest(unittest.TestCase):
    """site_receipt_parse alone: the one place that knows the answer's format."""
    def parse(self, body, created=CREATED, path="proofs/a.lean"):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            f.write(body)
        self.addCleanup(os.unlink, f.name)
        r = subprocess.run(["bash", "-c", 'source "$1"; site_receipt_parse "$2" "$3" "$4"', "_",
                            REPO / "tools/site_receipt.sh", f.name, path, created], text=True, capture_output=True)
        return r.returncode, r.stdout.strip()

    def r(self, at, seq=5):
        return json.dumps({"enabled": True, "earliest": {"proofs/a.lean": {"seq": seq, "handle": "b", "receivedAt": at}}})

    def test_cases(self):
        self.assertEqual(self.parse(self.r("2026-12-01T19:59:59.999Z")), (0, "earlier 5 2026-12-01T19:59:59.999Z"))
        self.assertEqual(self.parse(self.r("2026-12-01T20:00:00Z")), (0, "later 5 2026-12-01T20:00:00Z"))
        self.assertEqual(self.parse(self.r("2026-12-01T20:00:00.000001Z")), (0, "later 5 2026-12-01T20:00:00.000001Z"))
        self.assertEqual(self.parse('{"enabled": false, "earliest": {}}'), (0, "none"))
        self.assertEqual(self.parse('{"enabled": false}'), (0, "none"))
        self.assertEqual(self.parse('{"enabled": true, "earliest": {}}'), (0, "none"))
        for bad in ("", "[]", '{"enabled": "yes"}', '{"enabled": true, "earliest": []}', self.r("2026-12-01 19:00:00"),
                    self.r("2026-12-01T19:00:00"), self.r("2026-12-01T19:00:00Z", seq=0), self.r("2026-12-01T19:00:00Z", seq=True),
                    '{"enabled": true, "earliest": {"proofs/a.lean": 5}}'):
            self.assertEqual(self.parse(bad)[0], 3, bad)
        self.assertEqual(self.parse(self.r("2026-12-01T19:00:00Z"), created="2026-12-01")[0], 3)


class SwitchTest(unittest.TestCase):
    def on(self, text):
        with tempfile.NamedTemporaryFile("w", delete=False) as f:
            f.write(text)
        self.addCleanup(os.unlink, f.name)
        return subprocess.run(["bash", "-c", 'source "$1"; site_yield_on "$2"', "_", REPO / "tools/site_receipt.sh", f.name]).returncode == 0

    def test_values(self):
        self.assertTrue(self.on("on\n"))
        self.assertTrue(self.on("on"))                  # no final newline
        self.assertTrue(self.on("on 9999999999\n"))
        for text in ("off\n", "", "\n", "On\n", "on 1000000000\n", "on 12\n", "on 9999999999 x\n", "use\n"):
            self.assertFalse(self.on(text), text)
        self.assertFalse(subprocess.run(["bash", "-c", 'source "$1"; site_yield_on /nonexistent', "_",
                                         REPO / "tools/site_receipt.sh"]).returncode == 0)


if __name__ == "__main__":
    unittest.main()
