#!/usr/bin/env python3
"""Merge a retry run of corpus_export.py into the run it retries.

  corpus_merge_retry.py MAIN_DIR RETRY_DIR

For every theory of RETRY_DIR/summary.tsv whose retry finished more lemmas
(rows that are not timeout or error) than the run in MAIN_DIR, the theory's
output directory in MAIN_DIR is replaced by the retry's and its summary rows
by the retry's.  The first summary is kept as summary-run1.tsv.  Stdlib only.
"""
import os
import shutil
import sys


from corpus_merge_rule import better, load_summary as load  # noqa: E402  (the shared rule)


def main():
    main_dir, retry_dir = sys.argv[1], sys.argv[2]
    head, a = load(os.path.join(main_dir, 'summary.tsv'))
    _, b = load(os.path.join(retry_dir, 'summary.tsv'))
    first = os.path.join(main_dir, 'summary-run1.tsv')
    if not os.path.exists(first):
        shutil.copyfile(os.path.join(main_dir, 'summary.tsv'), first)
    taken = 0
    for theory, rows in b.items():
        if theory in a and better(rows, a[theory]):
            src, dst = os.path.join(retry_dir, theory), os.path.join(main_dir, theory)
            if os.path.isdir(dst):
                shutil.rmtree(dst)
            shutil.copytree(src, dst)
            a[theory] = rows
            taken += 1
    with open(os.path.join(main_dir, 'summary.tsv'), 'w', encoding='utf-8') as f:
        f.write(head + '\n')
        for rows in a.values():
            for r in rows:
                f.write('\t'.join(r) + '\n')
    print('theories retried: %d, taken from the retry: %d' % (len(b), taken))


if __name__ == '__main__':
    main()
