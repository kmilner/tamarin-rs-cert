#!/usr/bin/env python3
"""Expand a format-6 certificate and compare it with a format-5 one.

  expand6.py CERT6.json CERT5.json      compare (exit 1 on a difference)
  expand6.py --expand CERT6.json        print the expanded certificate

With EXPAND6_LOW_MEMORY set, the two normal forms are built one after the
other and compared by digests (for certificates of a GB and more).

Expansion (what a consumer of format 6 does first): every `"log": k` is
replaced by the events of log `k` of the file's (or the source record's)
`logs` (a log that shares events with an earlier one is that one's events
`from` .. `from + n`, then its own `ev`), every `subst` event's `add`/`del`
by the domain `dom` they give (from the empty domain at the start of each
log and of each `app`), the node event's `rule` index by the rule of the
theory file's rules record, and the lemma's `sources` digests by the
records of the theory file (`theoryFile`, next to the certificate), whose
digests are checked.

Comparison: both certificates are brought to the same normal form, in which
the fields format 6 no longer writes are absent from both (see `shape`),
`subst` events carry their domain only, a `split` event's `subst` is
checked to be a subset of format 5's and then dropped from both, the
valuation of `evalAtoms` gives `byLast` only, and every reference to a
source is replaced by a key computed from the source's normal form, so the
numbering of sources does not matter.  `prunedOther` and the `pruned`
entries of sources are compared as sets.  Stdlib only.
"""
import hashlib
import json
import os
import sys

LAST_RULES = {'lastBefore', 'lastNonUnifiable', 'isLast', 'after', 'lastAtomNonUnifiable'}


class Diff(Exception):
    pass


def var_key(v):
    return json.dumps(v, sort_keys=True)


# ---------------------------------------------------------------------------
# format 6: reading
# ---------------------------------------------------------------------------

def read_theory_file(path):
    """{digest: (kind, value)}; checks each record's digest."""
    recs = {}
    with open(path, encoding='utf-8') as f:
        header = json.loads(f.readline())
        if header.get('version') != 6:
            raise Diff('%s: not a format-6 theory file' % path)
        for line in f:
            line = line.rstrip('\n')
            prefix = '{"digest":"sha256:'
            if not line.startswith(prefix):
                raise Diff('theory file: malformed record')
            digest = line[len('{"digest":"'):len(prefix) + 64]
            rest = line[len(prefix) + 64 + 2:]      # ,"kind":TEXT}
            kind, _, text = rest.partition(':')
            kind = json.loads(kind)
            text = text[:-1]
            if 'sha256:' + hashlib.sha256(text.encode()).hexdigest() != digest:
                raise Diff('theory file: digest of %s %s does not match' % (kind, digest))
            recs[digest] = (kind, json.loads(text))
    return recs


def resolve_logs(logs):
    out = []
    for k, log in enumerate(logs):
        if 'base' in log:
            b, frm, n = log['base'], log['from'], log['n']
            if not b < k:
                raise Diff('log %d: base %d is not earlier' % (k, b))
            seq = out[b][frm:frm + n]
            if len(seq) != n:
                raise Diff('log %d: base %d has no events %d..%d' % (k, b, frm, frm + n))
            out.append(seq + decode(log['ev'], seq))
        else:
            out.append(decode(log['ev'], []))
    return out


def decode(evs, before):
    """The events `evs` with each `subst` event's domain, after `before`
    (already decoded) in the same log."""
    dom = set()
    for e in before:
        if e.get('ev') == 'subst':
            dom = set(e['$dom'])
    out = []
    for e in evs:
        if e.get('ev') == 'subst':
            dom = (dom | {var_key(v) for v in e.get('add', [])}) - {var_key(v) for v in e.get('del', [])}
            e = dict(e)
            e['$dom'] = sorted(dom)
        out.append(e)
    return out


# ---------------------------------------------------------------------------
# normal form of both formats
# ---------------------------------------------------------------------------

class Norm:
    def __init__(self, fmt, rules, src_lookup):
        self.fmt = fmt
        self.rules = rules
        self.src_lookup = src_lookup     # ref -> (normalizer of the source, record)
        self.keys = {}

    def event(self, e, in_seq):
        e = dict(e)
        ev = e.get('ev')
        if ev == 'eqSimp':
            for k in ('substs', 'applied', 'locals', 'removed'):
                e.pop(k, None)
            if 'dropped' in e:
                e['dropped'] = [{k: d[k] for k in ('k', 'why') if k in d} for d in e['dropped']]
        elif ev == 'eqDisj':
            e['conj'] = [{k: v for k, v in c.items() if k != 'substs'} for c in e.get('conj', [])]
        elif ev == 'eqs':
            for k in ('residual', 'subst', 'node', 'place', 'path', 'term', 'instance'):
                e.pop(k, None)
        elif ev == 'node':
            e.pop('variants', None)
            r = e.get('rule')
            if self.fmt == 6 and isinstance(r, list):
                e['rule'] = self.rules[r[0]][r[1]]
            if isinstance(e.get('rule'), dict):
                e['rule'] = {k: v for k, v in e['rule'].items() if k != 'row'}
        elif ev == 'source':
            e.pop('names', None)
            e.pop('srcGoal', None)
            e['srcId'] = self.src_key(e.get('srcId'))
            if 'app' in e:
                e['app'] = self.seq(e['app'] if self.fmt == 5 else decode(e['app'], []))
        elif ev == 'less':
            w = e.get('witness')
            if isinstance(w, dict):
                e['witness'] = {k: v for k, v in w.items() if k not in ('jk', 'ij')}
        elif ev == 'split':
            e.pop('arm', None)
            e.pop('substs', None)
            e.pop('subst', None)
        elif ev == 'lastInjMerge':
            e['cands'] = [{k: v for k, v in c.items() if k != 'ij'} for c in e.get('cands', [])]
        elif ev in ('fatom', 'fall'):
            w = e.get('witness')
            if isinstance(w, dict):
                e['witness'] = {k: v for k, v in w.items() if k not in ('first', 'leaf', 'pos', 'terms')}
        elif ev == 'evalAtoms':
            if self.fmt == 5:
                by_last = any(((v.get('why') or {}).get('rule') in LAST_RULES) for v in e.get('valuation') or [])
                e.pop('valuation', None)
                if by_last:
                    e['byLast'] = True
        elif ev == 'subst':
            if in_seq:
                dom = e['$dom'] if self.fmt == 6 else sorted({var_key(b['v']) for b in e.get('s', [])})
                e = {'ev': 'subst', 'dom': dom}
            else:
                e = {'ev': 'subst'}
        for k, v in list(e.items()):
            if k not in ('app',):
                e[k] = self.value(v)
        return e

    def value(self, v):
        if isinstance(v, dict):
            if 'ev' in v:
                return self.event(v, False)
            return {k: self.value(x) for k, x in v.items()}
        if isinstance(v, list):
            return [self.value(x) for x in v]
        return v

    def seq(self, evs):
        return [self.event(e, True) for e in evs]

    def src_key(self, ref):
        if ref is None:
            return None
        if ref not in self.keys:
            self.keys[ref] = '<busy>'
            norm, rec = self.src_lookup(ref)
            self.keys[ref] = 'src:' + hashlib.sha256(
                json.dumps(norm.source(rec), sort_keys=True).encode()).hexdigest()[:16]
        return self.keys[ref]

    def pruned(self, p, logs):
        p = dict(p)
        if p.get('phase') == 'precompute':
            p.pop('srcId', None)
            p.pop('caseId', None)
        elif 'srcId' in p:
            p['srcId'] = self.src_key(p['srcId'])
        log = logs[p['log']] if self.fmt == 6 else p['log']
        p['log'] = self.seq(log)
        for k in list(p):
            if k not in ('log', 'srcId'):
                p[k] = self.value(p[k])
        return p

    def source(self, rec):
        logs = resolve_logs(rec['logs']) if self.fmt == 6 else None
        cases = [self.seq(logs[c['log']] if self.fmt == 6 else c['log']) for c in rec['cases']]
        pruned = sorted({json.dumps(self.pruned(p, logs), sort_keys=True) for p in rec['pruned']})
        return {'goal': self.value(rec['goal']), 'refined': rec['refined'], 'cases': cases, 'pruned': pruned}

    def node(self, n, logs, other):
        out = {}
        for k, v in n.items():
            if k == 'log':
                out[k] = self.seq(logs[v] if self.fmt == 6 else v)
            elif k == 'cases':
                out[k] = [{'name': c['name'], 'proof': self.node(c['proof'], logs, other)} for c in v]
            elif k == 'pruned':
                out[k] = [self.pruned(p, logs) if 'log' in p else self.value(p) for p in v]
            elif k == 'srcId':
                out[k] = self.src_key(v)
            elif k == 'prunedOther':
                out[k] = sorted({json.dumps(other[i], sort_keys=True) for i in v})
            elif k == 'system':
                continue
            else:
                out[k] = self.value(v)
        return out


def normal5(c5):
    srcs = {s['id']: s for s in c5.get('sources', [])}
    norm = Norm(5, c5.get('rules'), None)
    norm.src_lookup = lambda ref: (norm, srcs[ref])
    other = [norm.pruned(p, None) for p in c5.get('prunedOther', [])]
    proof = norm.node(c5['proof'], None, other)
    return {'rules': c5.get('rules'), 'proof': proof,
            'prunedOther': sorted({json.dumps(o, sort_keys=True) for o in other}),
            'sources': sorted({norm.src_key(i) for i in srcs})}


def normal6(c6, recs):
    kind, rules = recs[c6['rules']]
    norms = {}

    def lookup_in(refs):
        def lookup(ref):
            digest = refs[ref]
            kind, rec = recs[digest]
            if digest not in norms:
                n = Norm(6, rules, None)
                n.src_lookup = lookup_in(rec['refs'])
                n.keys_by_digest = digest
                norms[digest] = n
            return norms[digest], rec
        return lookup

    norm = Norm(6, rules, lookup_in(c6['sources']))
    logs = resolve_logs(c6['logs'])
    other = [norm.pruned(p, logs) for p in c6.get('prunedOther', [])]
    proof = norm.node(c6['proof'], logs, other)
    # the sources reachable from the lemma's
    seen, todo = set(), list(c6['sources'])
    keys = set()
    while todo:
        d = todo.pop()
        if d in seen:
            continue
        seen.add(d)
        _, rec = recs[d]
        todo.extend(rec['refs'])
    for d in seen:
        n = Norm(6, rules, lookup_in(recs[d][1]['refs']))
        keys.add('src:' + hashlib.sha256(json.dumps(n.source(recs[d][1]), sort_keys=True).encode()).hexdigest()[:16])
    return {'rules': rules, 'proof': proof,
            'prunedOther': sorted({json.dumps(o, sort_keys=True) for o in other}),
            'sources': sorted(keys)}


def first_diff(a, b, path='$'):
    if type(a) is not type(b):
        return '%s: %s vs %s' % (path, json.dumps(a)[:300], json.dumps(b)[:300])
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                return '%s.%s: only in %s' % (path, k, 'format 6' if k in a else 'format 5')
            d = first_diff(a[k], b[k], '%s.%s' % (path, k))
            if d:
                return d
        return None
    if isinstance(a, list):
        if len(a) != len(b):
            for i, (x, y) in enumerate(zip(a, b)):
                d = first_diff(x, y, '%s[%d]' % (path, i))
                if d:
                    return d
            return '%s: length %d vs %d' % (path, len(a), len(b))
        for i, (x, y) in enumerate(zip(a, b)):
            d = first_diff(x, y, '%s[%d]' % (path, i))
            if d:
                return d
        return None
    return None if a == b else '%s: %s vs %s' % (path, json.dumps(a)[:300], json.dumps(b)[:300])


def check_split_subsets(c6logs_events, c5):
    """Each format-6 `split` event's `subst` is a subset of a format-5 one."""
    full = set()

    def walk(x):
        if isinstance(x, dict):
            if x.get('ev') == 'split' and 'subst' in x:
                full.add(frozenset(json.dumps(b, sort_keys=True) for b in x['subst']))
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(c5)
    bad = 0
    for e in c6logs_events:
        if e.get('ev') == 'split' and 'subst' in e:
            d = {json.dumps(b, sort_keys=True) for b in e['subst']}
            if not any(d <= f for f in full):
                bad += 1
    return bad


def main():
    args = sys.argv[1:]
    if args and args[0] == '--expand':
        c6 = json.load(open(args[1]))
        recs = read_theory_file(os.path.join(os.path.dirname(args[1]), c6['theoryFile']))
        json.dump(normal6(c6, recs), sys.stdout)
        return 0
    p6, p5 = args
    low = bool(os.environ.get('EXPAND6_LOW_MEMORY'))
    c6 = json.load(open(p6))
    if low:
        # one certificate in memory at a time; the normal forms compared by
        # digests of their parts
        c5 = {'version': 5, 'proof': True}   # checked when it is read
    else:
        c5 = json.load(open(p5))
    if c6.get('version') != 6 or c5.get('version') != 5:
        print('%s: versions %s and %s' % (p6, c6.get('version'), c5.get('version')))
        return 1
    if 'proof' not in c6 or 'proof' not in c5:
        same = ('proof' in c6) == ('proof' in c5) and c6.get('reasons') == c5.get('reasons')
        print('%s: no proof; %s' % (p6, 'same' if same else 'DIFFERENT'))
        return 0 if same else 1
    recs = read_theory_file(os.path.join(os.path.dirname(p6), c6['theoryFile']))
    events6 = [e for log in resolve_logs(c6['logs']) for e in log]
    for _, (kind, rec) in recs.items():
        if kind == 'source':
            events6.extend(e for log in resolve_logs(rec['logs']) for e in log)
    if low:
        split6 = [frozenset(json.dumps(b, sort_keys=True) for b in e['subst'])
                  for e in events6 if e.get('ev') == 'split' and 'subst' in e]
        del events6
        digest = lambda n: {k: hashlib.sha256(json.dumps(v, sort_keys=True).encode()).hexdigest()
                            for k, v in n.items()}
        h6 = digest(normal6(c6, recs))
        del c6, recs
        c5 = json.load(open(p5))
        if c5.get('version') != 5 or 'proof' not in c5:
            print('%s: the format-5 certificate has version %s, proof %s' % (p6, c5.get('version'), 'proof' in c5))
            return 1
        bad = check_split_subsets([{'ev': 'split', 'subst': [json.loads(x) for x in f]} for f in split6], c5)
        h5 = digest(normal5(c5))
        d = None if h5 == h6 else 'parts differ: %s' % sorted(k for k in set(h5) | set(h6) if h5.get(k) != h6.get(k))
    else:
        bad = check_split_subsets(events6, c5)
        del events6
        d = first_diff(normal6(c6, recs), normal5(c5))
    if d or bad:
        print('%s: DIFFERENT %s%s' % (p6, d or '', ' (%d split substs not in format 5)' % bad if bad else ''))
        return 1
    print('%s: same as %s modulo the dropped fields' % (os.path.basename(p6), os.path.basename(p5)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
