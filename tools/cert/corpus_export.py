#!/usr/bin/env python3
"""Run the tamarin-rs certificate exporter over a corpus of theories.

  corpus_export.py --bin BIN --manifest M --root DIR --out OUT [--timeout 240] [--lemma-timeout 60] ...
  corpus_export.py ... --retry OLD/summary.tsv --out NEWDIR

For every theory of the manifest (first column: path relative to the examples
root; lines starting with '#' are comments) this runs

  tamarin-rs --prove --cert-dir=<out>/<theory-path>/ <theory>

with a time limit and an address-space limit (a manifest path
`dir/T+F1+F2.spthy` that is not a file is the configuration of `dir/T.spthy`
with the flags F1, F2: the prover reads that file with `-D=F1 -D=F2`), and writes a TSV summary with
one row per lemma: theory, lemma, status, reason, bytes (of the lemma file; the theory
file `<Theory>.theory.jsonl` next to it is shared by the lemma files), seconds.

The prover writes each certificate when its lemma is proved, so a theory
that is stopped keeps the certificates of the lemmas it finished.
--lemma-timeout sets the prover's own limit on each lemma's search
(TAM_PROVE_DEADLINE_MS): the prover leaves that lemma incomplete and goes on.
--timeout is the limit on the whole process, which is then killed.

status is one of
  exported        an in-fragment certificate was written
  fragment:false  a certificate that names what is outside the fragment
                  (reason: its reasons, '; '-separated)
  not proved      the prover did not verify the lemma (reason: its verdict)
  exists-trace    verified, but not an all-traces lemma (no certificate)
  timeout         the lemma hit the lemma limit, or the theory's run hit the
                  theory limit before the lemma was done
  error           the run failed before the lemma was done (reason: out of
                  memory, or the last line of stderr), or the proof could
                  not be replayed for export

Incremental runs (`--incremental PREV/summary.tsv`): of the theories PREV has
rows for, only the lemmas whose PREV status is in --rerun-status (default:
exported and fragment:false, the rows a new exporter can change) are run, by
`--prove=LEMMA` each; a theory with none of them is not run at all.  The other
rows are carried over unchanged.  A theory PREV has no rows for is run whole.
The summary then has a seventh column, `from`: `this` for a row of this run,
else the run the row was carried from (PREV's own `from`, or --prev-label,
default PREV's directory name).
Stdlib only.
"""
import argparse
import concurrent.futures
import json
import os
import re
import resource
import signal
import subprocess
import sys
import time

LEMMA_DECL = re.compile(r'^\s*(?:lemma|diffLemma)\s+([A-Za-z0-9_]+)', re.M)
SUMMARY = re.compile(r'^\s+(\S+) \((all-traces|exists-trace)\): (.*)$', re.M)


def strip_comments(text):
    text = re.sub(r'/\*.*?\*/', '', text, flags=re.S)
    return re.sub(r'//[^\n]*', '', text)


def declared_lemmas(path):
    try:
        with open(path, encoding='utf-8', errors='replace') as f:
            return LEMMA_DECL.findall(strip_comments(f.read()))
    except OSError:
        return []


def read_cert(path):
    """(lemma, in_fragment, reason) of a certificate file, reading little of a
    large one; in_fragment is None for a file that reports an export error."""
    with open(path, 'rb') as f:
        head = f.read(8192).decode('utf-8', errors='replace')
    if '"error":' in head and '"proof":' not in head:
        with open(path, encoding='utf-8') as f:
            j = json.load(f)
        return j['lemma'], None, j.get('error', '')
    if '"fragment":false' in head:
        with open(path, encoding='utf-8') as f:
            j = json.load(f)
        return j['lemma'], False, '; '.join(j.get('reasons') or [j.get('reason', '')])
    m = re.search(r'"lemma":"((?:[^"\\]|\\.)*)"', head)
    return (json.loads('"' + m.group(1) + '"') if m else None), True, ''


def configuration(src):
    """The file and the `-D` flags of a manifest path: the path itself, or for
    `dir/T+F1+F2.spthy` that is not a file, the longest `dir/T...spthy` that is
    one with the remaining `+`-separated parts as flags."""
    if os.path.exists(src) or '+' not in os.path.basename(src):
        return src, []
    d, base = os.path.split(src)
    parts = base[:-len('.spthy')].split('+')
    for i in range(len(parts) - 1, 0, -1):
        cand = os.path.join(d, '+'.join(parts[:i]) + '.spthy')
        if os.path.exists(cand):
            return cand, parts[i:]
    return src, []


def run_theory(job):
    rel, src, outdir, args = job[:4]
    only_lemmas = job[4] if len(job) > 4 else None
    src, flags = configuration(src)
    os.makedirs(outdir, exist_ok=True)
    for old in os.listdir(outdir):
        # a theory file (`.theory.jsonl`) holds the records of every lemma
        # file of the theory: kept when only some lemmas run again
        if old.endswith('.json') or (old.endswith('.theory.jsonl') and only_lemmas is None):
            os.remove(os.path.join(outdir, old))
    cmd = [args.bin, '--prove', '--derivcheck-timeout=0',
           '--algebra-backend', args.backend,
           '--processors', str(args.processors),
           '--cert-dir=' + outdir] + ['-D=' + f for f in flags] + args.extra + [src]
    if only_lemmas is not None:
        # `--prove=NAME` (exact; repeatable) instead of `--prove` (all lemmas)
        cmd = [x for x in cmd if x != '--prove']
        cmd[1:1] = ['--prove=' + l for l in only_lemmas]

    def limits():
        os.setsid()
        if args.mem_gb > 0:
            lim = int(args.mem_gb * (1 << 30))
            resource.setrlimit(resource.RLIMIT_AS, (lim, lim))

    t0 = time.time()
    with open(os.path.join(outdir, 'stdout.txt'), 'wb') as so, \
            open(os.path.join(outdir, 'stderr.txt'), 'wb') as se:
        env = dict(os.environ)
        if args.lemma_timeout > 0:
            # the prover's own limit on each lemma's search; it goes on with
            # the other lemmas
            env['TAM_PROVE_DEADLINE_MS'] = str(args.lemma_timeout * 1000)
        else:
            env.pop('TAM_PROVE_DEADLINE_MS', None)
        p = subprocess.Popen(cmd, stdout=so, stderr=se, stdin=subprocess.DEVNULL,
                             preexec_fn=limits, cwd=outdir, env=env)
        timed_out = False
        try:
            rc = p.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            rc = p.wait()
    secs = time.time() - t0
    # anything left of the process group (Maude)
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass

    certs = {}
    for name in sorted(os.listdir(outdir)):
        if name.endswith('.json'):
            path = os.path.join(outdir, name)
            try:
                lemma, ok, reason = read_cert(path)
            except (OSError, ValueError) as e:
                # a file that the kill cut short
                lemma, ok, reason = None, False, 'unreadable certificate: %s' % e
            if lemma is not None:
                certs[lemma] = (ok, reason, os.path.getsize(path))

    with open(os.path.join(outdir, 'stdout.txt'), encoding='utf-8', errors='replace') as f:
        out = f.read()
    with open(os.path.join(outdir, 'stderr.txt'), encoding='utf-8', errors='replace') as f:
        err = f.read()
    verdicts = {m.group(1): (m.group(2), m.group(3).strip()) for m in SUMMARY.finditer(out)}
    lemmas = list(verdicts) or declared_lemmas(src)
    for l in certs:
        if l not in lemmas:
            lemmas.append(l)

    rows = []
    # how the run ended, for the lemmas it did not report
    if timed_out:
        end = ('timeout', 'theory limit %ds' % args.timeout)
    elif rc != 0 and not verdicts:
        lines = [l for l in err.strip().splitlines() if l.strip()]
        last = lines[-1].strip() if lines else ''
        if 'memory allocation of' in err:
            last = 'out of memory under the %g GB address-space limit' % args.mem_gb
        elif rc < 0:
            last = ('signal %d; ' % -rc) + last
        end = ('error', ('rc=%d: ' % rc) + last[:300])
    else:
        end = None
    for l in lemmas or ['']:
        kind, verdict = verdicts.get(l, ('', ''))
        if l in certs:
            # written when the lemma was proved, whatever became of the run
            ok, reason, size = certs[l]
            status = 'error' if ok is None else 'exported' if ok else 'fragment:false'
            rows.append((rel, l, status, reason, size if ok is not None else 0, secs))
        elif end:
            rows.append((rel, l, end[0], end[1], 0, secs))
        elif not l:
            rows.append((rel, '', 'no lemmas', '', 0, secs))
        elif verdict.startswith('verified') and kind == 'exists-trace':
            rows.append((rel, l, 'exists-trace', verdict, 0, secs))
        elif verdict.startswith('verified'):
            rows.append((rel, l, 'error', 'verified but no certificate (rc=%d)' % rc, 0, secs))
        elif verdict.startswith('analysis incomplete') and args.lemma_timeout > 0:
            rows.append((rel, l, 'timeout',
                         'lemma limit %ds; %s' % (args.lemma_timeout, verdict), 0, secs))
        else:
            rows.append((rel, l, 'not proved', verdict or 'no verdict', 0, secs))
    if only_lemmas is not None:
        rows = [r for r in rows if r[1] in only_lemmas]
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--manifest', required=True,
                    help='theory paths, one per line (first column), relative to --root')
    ap.add_argument('--root', required=True,
                    help='directory the manifest paths are relative to')
    ap.add_argument('--bin', required=True,
                    help='the prover (a copy, so that a rebuild does not change it mid-run)')
    ap.add_argument('--out', required=True,
                    help='output directory, on disk (certificates are large)')
    ap.add_argument('--tsv', default=None, help='summary file (default: <out>/summary.tsv)')
    ap.add_argument('--timeout', type=int, default=60, help='seconds per theory (the process is killed)')
    ap.add_argument('--lemma-timeout', type=int, default=0,
                    help='seconds per lemma search (the prover stops that lemma and goes on); 0: none')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--processors', type=int, default=4, help='worker threads per prover')
    ap.add_argument('--mem-gb', type=float, default=10, help='address-space limit per process (0: none)')
    ap.add_argument('--backend', default='native')
    ap.add_argument('--only', default=None, help='regular expression on the theory path')
    ap.add_argument('--retry', default=None, metavar='TSV',
                    help='run only the theories with a timeout or error row in this summary, '
                         'and write the summary with their rows replaced')
    ap.add_argument('--retry-status', default='timeout,error',
                    help='the statuses that --retry runs again')
    ap.add_argument('--merge-into', default=None, metavar='MAIN',
                    help='merge each theory into the run MAIN as soon as it finishes, by the rule of '
                         'corpus_merge_retry.py: its directory (written under --out, which only '
                         'holds the theories in progress) replaces MAIN\'s when it finished more '
                         'lemmas, else it is removed; MAIN/summary.tsv gets the rows of the '
                         'theories taken (written after each), --out/summary.tsv has this pass\'s rows')
    ap.add_argument('--incremental', default=None, metavar='PREV_TSV',
                    help='run only the lemmas of PREV_TSV whose status is in --rerun-status '
                         '(and the theories it has no rows for); carry its other rows over')
    ap.add_argument('--rerun-status', default='exported,fragment:false',
                    help='with --incremental: the statuses that are run again')
    ap.add_argument('--prev-label', default=None,
                    help='with --incremental: the `from` of the rows carried over (default: '
                         'the name of the directory of PREV_TSV)')
    ap.add_argument('--first', default=None,
                    help='a TSV whose first column lists theory paths to run before the others '
                         '(in manifest order); a line on stderr says when they are all done')
    ap.add_argument('extra', nargs='*', help='further prover arguments (after --)')
    args = ap.parse_args()
    # the prover runs in each theory's directory: paths must not be relative
    args.out, args.bin, args.root = (os.path.abspath(x) for x in (args.out, args.bin, args.root))
    args.workers = min(args.workers, 4)

    theories = []
    with open(args.manifest, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            rel = line.split('\t')[0].strip()
            if rel == 'path' or (args.only and not re.search(args.only, rel)):
                continue
            theories.append(rel)
    kept = []
    if args.retry:
        again = set()
        statuses = set(args.retry_status.split(','))
        with open(args.retry, encoding='utf-8') as f:
            old = [line.rstrip('\n').split('\t') for line in f][1:]
        for r in old:
            if r[2] in statuses:
                again.add(r[0])
        kept = [r for r in old if r[0] not in again]
        theories = [t for t in theories if t in again]
    lemma_sets = {}
    carried = []
    if args.incremental:
        if args.retry or args.merge_into:
            ap.error('--incremental goes with neither --retry nor --merge-into')
        label = args.prev_label or os.path.basename(os.path.dirname(os.path.abspath(args.incremental)))
        rerun = set(args.rerun_status.split(','))
        with open(args.incremental, encoding='utf-8') as f:
            old = [line.rstrip('\n').split('\t') for line in f][1:]
        by = {}
        for r in old:
            by.setdefault(r[0], []).append(r)
        run = []
        for t in theories:
            if t not in by:
                run.append(t)
                continue
            ls = [r[1] for r in by[t] if r[2] in rerun and r[1]]
            carried += [r[:6] + [r[6] if len(r) > 6 else label] for r in by[t] if r[1] not in ls]
            if ls:
                lemma_sets[t] = ls
                run.append(t)
        print('incremental: %d theories (%d run whole), %d lemmas run, %d rows carried from %s' % (
            len(run), sum(1 for t in run if t not in lemma_sets), sum(map(len, lemma_sets.values())),
            len(carried), label), file=sys.stderr, flush=True)
        theories = run
    n_first = 0
    if args.first:
        with open(args.first, encoding='utf-8') as f:
            wanted = {line.split('\t')[0].strip() for line in f if line.strip()}
        head = [t for t in theories if t in wanted]
        theories = head + [t for t in theories if t not in wanted]
        n_first = len(head)
        print('first: %d theories of %s' % (n_first, args.first), file=sys.stderr, flush=True)
    jobs = [(rel, os.path.join(args.root, rel), os.path.join(args.out, rel), args, lemma_sets.get(rel))
            for rel in theories]
    tsv = args.tsv or os.path.join(args.out, 'summary.tsv')
    os.makedirs(args.out, exist_ok=True)
    if args.incremental:
        return run_incremental(args, jobs, tsv, carried)
    if args.merge_into:
        return merge_into(args, jobs, tsv)
    done = 0
    # rows are written as theories finish, so that a stopped run keeps them
    with open(tsv + '.part', 'w', encoding='utf-8') as f:
        # a retry of an incremental run's summary keeps its `from` column
        wide = any(len(r) > 6 for r in kept)
        f.write('theory\tlemma\tstatus\treason\tbytes\tseconds' + ('\tfrom' if wide else '') + '\n')
        for r in kept:
            f.write('\t'.join(r) + '\n')
        with concurrent.futures.ThreadPoolExecutor(args.workers) as ex:
            for res in ex.map(run_theory, jobs):
                for r in res:
                    f.write('%s\t%s\t%s\t%s\t%d\t%.1f' % tuple(
                        x.replace('\t', ' ').replace('\n', ' ') if isinstance(x, str) else x for x in r)
                        + ('\tthis\n' if wide else '\n'))
                f.flush()
                done += 1
                # `map` yields in order: the first group is complete here
                if n_first and done == n_first:
                    print('first group done: %d theories at %s' % (n_first, time.strftime(
                        '%Y-%m-%dT%H:%M:%SZ', time.gmtime())), file=sys.stderr, flush=True)
                if done % 25 == 0:
                    print('%d/%d theories' % (done, len(jobs)), file=sys.stderr, flush=True)
    os.replace(tsv + '.part', tsv)
    print(tsv)


def run_incremental(args, jobs, tsv, carried):
    """`--incremental`: the rows carried over first, then this run's, with
    the `from` column."""
    def cell(x):
        if isinstance(x, str):
            return x.replace('\t', ' ').replace('\n', ' ')
        return '%d' % x if isinstance(x, int) else '%.1f' % x
    done = 0
    with open(tsv + '.part', 'w', encoding='utf-8') as f:
        f.write('theory\tlemma\tstatus\treason\tbytes\tseconds\tfrom\n')
        for r in carried:
            f.write('\t'.join(r) + '\n')
        f.flush()
        with concurrent.futures.ThreadPoolExecutor(args.workers) as ex:
            for res in ex.map(run_theory, jobs):
                for r in res:
                    f.write('\t'.join([cell(x) for x in r] + ['this']) + '\n')
                f.flush()
                done += 1
                if done % 25 == 0:
                    print('%d/%d theories' % (done, len(jobs)), file=sys.stderr, flush=True)
    os.replace(tsv + '.part', tsv)
    print(tsv)


def merge_into(args, jobs, tsv):
    """`--merge-into`: run the jobs and merge each into args.merge_into as it
    finishes, so that only the theories in progress take disk under --out."""
    import shutil
    from corpus_merge_rule import better, load_summary, write_summary, replace_dir
    main_dir = args.merge_into
    main_tsv = os.path.join(main_dir, 'summary.tsv')
    head, main_rows = load_summary(main_tsv)
    first = os.path.join(main_dir, 'summary-run1.tsv')
    if not os.path.exists(first):
        shutil.copyfile(main_tsv, first)
    done = taken = 0
    with open(tsv + '.part', 'w', encoding='utf-8') as f:
        f.write('theory\tlemma\tstatus\treason\tbytes\tseconds\n')
        with concurrent.futures.ThreadPoolExecutor(args.workers) as ex:
            futs = {ex.submit(run_theory, job): job for job in jobs}
            for fut in concurrent.futures.as_completed(futs):
                rel, outdir = futs[fut][0], futs[fut][2]
                res = fut.result()
                rows = [[x.replace('\t', ' ').replace('\n', ' ') if isinstance(x, str) else
                         ('%d' % x if isinstance(x, int) else '%.1f' % x) for x in r] for r in res]
                for r in rows:
                    f.write('\t'.join(r) + '\n')
                f.flush()
                if better(rows, main_rows.get(rel)):
                    if head.endswith('\tfrom'):
                        rows = [r + ['this'] for r in rows]
                    replace_dir(outdir, os.path.join(main_dir, rel))
                    main_rows[rel] = rows
                    taken += 1
                    write_summary(main_tsv, head, main_rows)
                else:
                    shutil.rmtree(outdir, ignore_errors=True)
                done += 1
                if done % 25 == 0:
                    print('%d/%d theories, %d taken' % (done, len(jobs), taken), file=sys.stderr, flush=True)
    os.replace(tsv + '.part', tsv)
    print('theories run: %d, merged into %s: %d' % (len(jobs), main_dir, taken))
    print(tsv)


if __name__ == '__main__':
    main()
