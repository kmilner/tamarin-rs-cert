#!/bin/sh
# Certificate export of a whole corpus, in stages:
#   BIN=... MANIFEST=... ROOT=... OUT=... sh tools/cert/run_corpus.sh [all|run1|passes|validate]
# BIN       the prover (use a copy, so that a rebuild does not change it mid-run)
# MANIFEST  theory paths relative to ROOT, one per line (first column; '#' comments)
# ROOT      the directory of the theories (e.g. a tamarin-prover checkout)
# OUT       the run's directory: certificates, summary.tsv, tally.txt, validate.txt
# run1:     every theory, 3 workers, 10 GB address space each; log OUT.log, then OUT.done.
# passes:   the theories with a timeout or error row again (2 workers, 10 GB), then those still
#           out of memory under 10 GB (1 worker, 24 GB); each theory is merged into OUT as soon as
#           it finishes (corpus_export.py --merge-into, rule of corpus_merge_rule.py); then
#           tally.txt; log OUT-passes.log, then OUT-passes.done.
# validate: validate.py over the certificates of the theories listed in $VALIDATE_THEORIES (a
#           file of theory paths; default: every theory of OUT), into OUT/validate.txt; log
#           OUT-validate.log, then OUT-validate.done.
# all:      run1, passes, validate.
# FIRST=FILE (a TSV whose first column lists theory paths): run1 exports those theories first.
# Detached:  setsid nohup sh tools/cert/run_corpus.sh >/dev/null 2>&1 &
set -u
STAGE=${1:-all}
: "${BIN:?BIN: the prover}" "${MANIFEST:?MANIFEST: the theory list}" "${ROOT:?ROOT: the theories}" \
  "${OUT:?OUT: the output directory}"
TOOLS=$(cd "$(dirname "$0")" && pwd)
M=${OUT%/}
[ -x "$BIN" ] || { echo "no binary $BIN" >&2; exit 1; }
stamp() { date -u +%FT%TZ; }
LIMITS="--timeout 240 --lemma-timeout 60 --processors 4 --backend native"
export_() { python3 "$TOOLS/corpus_export.py" --bin "$BIN" --manifest "$MANIFEST" --root "$ROOT" "$@"; }

run1() {
  rm -f "$M.done"
  start=$(stamp)
  export_ --out "$M" $LIMITS --workers 3 --mem-gb 10 ${FIRST:+--first "$FIRST"}
  rc=$?
  printf 'rc=%s start=%s end=%s\n' "$rc" "$start" "$(stamp)" > "$M.done"
}

passes() {
  rm -f "$M-passes.done"
  echo "retry pass start $(stamp)"
  rm -rf "$M-retry"
  export_ --out "$M-retry" --retry "$M/summary.tsv" --merge-into "$M" $LIMITS --workers 2 --mem-gb 10
  rc_retry=$?
  echo "retry pass end $(stamp) rc=$rc_retry"
  cp "$M/summary.tsv" "$M/summary-after-retry.tsv"
  [ -f "$M-retry/summary.tsv" ] && cp "$M-retry/summary.tsv" "$M/summary-retry-pass.tsv"
  [ "$rc_retry" = 0 ] && rm -rf "$M-retry"
  # the theories with a row that ends out of memory under the 10 GB limit
  python3 - "$M/summary.tsv" > "$M-mem24.regex" <<'PY'
import re, sys
rows = [l.rstrip('\n').split('\t') for l in list(open(sys.argv[1], encoding='utf-8'))[1:]]
ths = sorted({r[0] for r in rows if 'out of memory' in r[3]})
print('^(' + '|'.join(re.escape(t) for t in ths) + ')$')
PY
  rm -rf "$M-mem24"
  rc_mem=0
  if [ "$(cat "$M-mem24.regex")" != '^()$' ]; then
    echo "24 GB pass start $(stamp): $(tr '|' '\n' < "$M-mem24.regex" | wc -l) theories"
    # one worker: two processes of 24 GB address space need not fit beside other jobs
    export_ --out "$M-mem24" --only "$(cat "$M-mem24.regex")" --merge-into "$M" $LIMITS --workers 1 --mem-gb 24
    rc_mem=$?
  fi
  echo "24 GB pass end $(stamp) rc=$rc_mem"
  [ -f "$M-mem24/summary.tsv" ] && cp "$M-mem24/summary.tsv" "$M/summary-mem24-pass.tsv"
  [ "$rc_mem" = 0 ] && rm -rf "$M-mem24"
  python3 "$TOOLS/corpus_tally.py" "$M/summary.tsv" > "$M/tally.txt" 2>&1
  printf 'retry=%s mem24=%s end=%s (merged with --merge-into)\n' "$rc_retry" "$rc_mem" "$(stamp)" \
    > "$M-passes.done"
}

validate() {
  rm -f "$M-validate.done"
  list=$(mktemp)
  if [ -n "${VALIDATE_THEORIES:-}" ]; then sort -u "$VALIDATE_THEORIES"; else
    awk -F'\t' 'NR > 1 {print $1}' "$M/summary.tsv" | sort -u; fi > "$list"
  echo "validate start $(stamp): $(wc -l < "$list") theories"
  while read -r th; do
    [ -d "$M/$th" ] && find "$M/$th" -maxdepth 1 -name '*.json'
  done < "$list" | sort > "$list.files"
  echo "$(wc -l < "$list.files") files"
  # xargs may split the list over several runs, each ending with its own total
  xargs -d '\n' -s 1000000 python3 "$TOOLS/validate.py" < "$list.files" > "$M/validate.txt" 2>&1
  rc=$?
  rm -f "$list" "$list.files"
  errs=$(awk '/^files with errors:/ {s += $NF; n++} END {print s+0 " (" n+0 " validator runs)"}' "$M/validate.txt")
  echo "files with errors, all runs: $errs" >> "$M/validate.txt"
  echo "validate end $(stamp) rc=$rc: files with errors $errs"
  printf 'rc=%s end=%s\n' "$rc" "$(stamp)" > "$M-validate.done"
}

case $STAGE in
  run1) run1 > "$M.log" 2>&1 ;;
  passes) passes > "$M-passes.log" 2>&1 ;;
  validate) validate > "$M-validate.log" 2>&1 ;;
  all) run1 > "$M.log" 2>&1; passes > "$M-passes.log" 2>&1; validate > "$M-validate.log" 2>&1 ;;
  *) echo "unknown stage $STAGE" >&2; exit 1 ;;
esac
