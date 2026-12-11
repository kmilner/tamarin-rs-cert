#!/usr/bin/env python3
"""Tallies of a corpus_export.py summary.

  corpus_tally.py SUMMARY.tsv

Prints the lemma count per status, and for the out-of-fragment lemmas the
count per reason (a lemma with several reasons counts for each), with the
number of lemmas that the reason alone keeps outside the fragment.
Stdlib only.
"""
import collections
import re
import sys


def main():
    path = sys.argv[1]
    with open(path, encoding='utf-8') as f:
        rows = [line.rstrip('\n').split('\t') for line in f][1:]
    status = collections.Counter(r[2] for r in rows)
    theories = collections.defaultdict(set)
    for r in rows:
        theories[r[2]].add(r[0])
    print('theories: %d, lemma rows: %d' % (len({r[0] for r in rows}), len(rows)))
    print()
    print('%-16s %7s %9s' % ('status', 'lemmas', 'theories'))
    for s, n in status.most_common():
        print('%-16s %7d %9d' % (s, n, len(theories[s])))
    print()
    kinds = collections.Counter()
    for r in rows:
        if r[2] == 'timeout':
            kinds['lemma limit' if r[3].startswith('lemma limit') else r[3]] += 1
    if kinds:
        print('timeouts: ' + ', '.join('%s: %d' % kv for kv in kinds.most_common()))
        print()
    reasons = collections.Counter()
    alone = collections.Counter()
    for r in rows:
        if r[2] != 'fragment:false':
            continue
        rs = [x for x in r[3].split('; ') if x]
        for x in rs:
            reasons[x] += 1
        if len(rs) == 1:
            alone[rs[0]] += 1
    print('out-of-fragment reasons (lemmas; lemmas where it is the only reason)')
    for x, n in sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0])):
        print('%6d %6d  %s' % (n, alone[x], x))
    print()
    errs = collections.Counter()
    for r in rows:
        if r[2] == 'error':
            errs[re.sub(r'[0-9]+', 'N', r[3])[:110]] += 1
    if errs:
        print('errors (lemma rows)')
        for x, n in errs.most_common(25):
            print('%6d  %s' % (n, x))


if __name__ == '__main__':
    main()
