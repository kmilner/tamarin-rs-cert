#!/usr/bin/env python3
"""Conformance checks of format-7 certificates (docs/certificate-format.md).

  validate.py LEMMA.json ...

The checks use only the files and the specification, not the exporter that
wrote them; a certificate of any conforming exporter passes them.

Files and tables:
- the lemma file has `version` 7; its `theoryFile` (next to it) has the
  header `{"theory", "version": 7}` and records `{"digest", "rules"|"source"}`,
  each digest the SHA-256 of the record's text as written, none twice; the
  lemma's `rules` and every digest of its `sources` (and of a source
  record's `refs`) name a record of the right kind;
- logs: each is `{"ev"}` or `{"base", "from", "n", "ev"}` with an earlier
  base and a range inside it; a `subst` event has only `add`/`del`, adds
  no variable of the domain and deletes only variables of it (the domain
  counted from empty at the start of each log and of each `app`); every
  `log` of a proof node, pruned entry and source case is an index of its
  file's (or record's) table; a `node` event's `rule` is `[class, i]` of
  the rules record or a rule written out;
- no writer reference is left (`$src`, `$log`, `$snap`, `$unfit`).

Then, on the resolved certificate (sources numbered as the lemma's
`sources`, then the sources they refer to):
- source references (`srcId` of nodes, events, pruned entries) and case
  ids are in range; a precompute entry of a source record has no
  `srcId`/`caseId`; an apply entry's log starts with `rename` (or
  `eqDisj`, `rename`); a node's pruned entries name its last `source` event;
- a `source` event has exactly srcId, caseId, refinedIdx, goal, inst, app
  (and `new`, among the images of `inst`);
- a proof node that is not a leaf has `srcId`; a leaf has none and has a
  contradiction kind and a witness that fits it (check_witness);
- every event that introduces variables lists them in `new`, and no
  variable is used before it is introduced (check_new.py);
- the fields format 7 does not write are absent (eqSimp substs, applied,
  locals, removed and dropped details; eqDisj alternatives; split arm and
  substs; evalAtoms valuation); `eqDisj` `from` lists distinct indices;
  a `less` witness, where written, fits its reason; `eqs` `matcher`,
  `permutes` and `k` fit `unifiers`/`chosen`;
- the `armDisj` of a `split`/`eqs` is named by a later `eqSimp`; every
  disjunction of an `eqDisj` after the first of its log was in the one
  before or announced since (`later`, `variantsId`, `armDisj`,
  `disjImport`); `allInst`, `fex`, `formulaNorm`, `rename`, `induction`,
  `restrict`, `chainUnion`, `merge`, `mergeEdges`, `last` events have
  their shapes;
- redundant entries name a case to keep and a renaming; `prunedOther`
  entries are of phase apply and named by a node of their source;
- explicit chain and premise/action steps list every candidate rule
  (chain_steps, goal_steps);
- `reasons`: the unsupported contradictions are exactly the
  `contradiction ...` reasons; `fragment: false` with a proof is `forced`.
"""
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_new import check_file  # noqa: E402


def match(p, t, s):
    """Syntactic matching of the pattern `p` (its variables bound in `s`,
    by key) against `t`; AC arguments are compared as lists."""
    if isinstance(p, dict) and 'v' in p and len(p) == 1:
        k = key(p['v'])
        if k in s:
            return s[k] == key(t)
        s[k] = key(t)
        return True
    if isinstance(p, dict) and isinstance(t, dict):
        if set(p) != set(t):
            return False
        for f in p:
            if f == 'a':
                if len(p['a']) != len(t['a']):
                    return False
                for x, y in zip(p['a'], t['a']):
                    if not match(x, y, s):
                        return False
            elif p[f] != t[f]:
                return False
        return True
    return p == t


def instance(unifier, chosen):
    """Whether `chosen` (bindings) is an instance of `unifier` (its range
    variables pattern variables; a domain variable that `chosen` does not
    bind stands for itself)."""
    ch = {key(b['v']): b['t'] for b in chosen}
    s = {}
    for b in unifier:
        t = ch.get(key(b['v']), {'v': b['v']})
        if not match(b['t'], t, s):
            return False
    return True

NEW_EVENTS = {'exploitFr', 'exploitIn', 'exploitKU', 'requiresKU',
              'kdPremise', 'fex', 'node', 'eqSimp', 'chainUnion'}

sys.setrecursionlimit(1000000)

AC_KINDS = {'ac', 'ac-union', 'ac-builtin'}


SHAPE_SYMBOL = {'pair': 'pair', 'inverse': 'inv', 'product': 'Mult'}
FORBIDDEN_CLAUSES = {'dExp', 'dPmult', 'dPmultEmap', 'lastApplication', 'ndc'}


CHAIN_FILTERS = ('forbiddenEdge', 'illegalCoerce', 'openChain')


def compact_chain(q):
    return (q is not None and q.get('why') in (*CHAIN_FILTERS, 'deadChain')
            and 'candidate' not in q and 'witness' not in q)


def dropped_candidate_ok(q):
    """Check the goal and any optional candidate and witness supplied together."""
    log = q.get('log', [])
    if not log or log[-1].get('ev') != 'solveGoal':
        return 'expected a terminal solveGoal'
    g = log[-1].get('goal', {})
    if not isinstance(g, dict) or g.get('ev') != 'chain':
        return 'not a chain goal step'
    if q['why'] == 'deadChain':
        if q.get('phase') != 'precompute' or not compact_chain(q):
            return 'expected a precomputation marker without an individual candidate'
        return None
    if compact_chain(q):
        return None
    cand, w = q.get('candidate'), q.get('witness')
    if not isinstance(cand, dict) or not isinstance(w, dict):
        return 'candidate/witness missing'
    if 'edge' in cand:
        if cand['edge'] != [g.get('c'), g.get('p')]:
            return 'edge %r is not the goal\'s' % (cand['edge'],)
    elif 'extensions' in cand:
        if q['why'] != 'openChain' or cand['extensions'] != g.get('c'):
            return 'extensions %r' % (cand,)
        t = w.get('term')
        if not (isinstance(t, dict) and isinstance(t.get('v'), dict) and t['v'].get('s') == 'msg'):
            return 'openChain witness %r is not a message variable' % (w,)
        return None
    elif 'rule' in cand:
        if cand.get('c') != g.get('c') or cand.get('prem') != 0:
            return 'extension %r does not start at the goal\'s conclusion' % ({k: cand.get(k) for k in ('c', 'prem')},)
        if q['why'] != 'forbiddenEdge':
            return 'extension dropped by %s' % q['why']
    else:
        return 'candidate %r' % (cand,)
    if q['why'] == 'forbiddenEdge':
        if w.get('clause') not in FORBIDDEN_CLAUSES or not isinstance(w.get('c'), str) or not isinstance(w.get('p'), str):
            return 'witness %r' % (w,)
        if w['clause'] == 'lastApplication' and (w['c'] != w['p'] or w.get('remaining') != 1):
            return 'lastApplication witness %r' % (w,)
    else:
        sym = SHAPE_SYMBOL.get(w.get('shape'))
        t = w.get('term')
        if sym is None or not isinstance(t, dict) or t.get('f') != sym:
            return 'illegalCoerce witness %r' % (w,)
    return None


def fact_shape(f):
    return (f.get('n'), bool(f.get('p')), len(f.get('a', [])))


def rule_candidates(rules):
    """By goal kind and fact shape, the names of the rules that are
    candidates: `premise` from the conclusions of protocol and construct,
    `action` from the actions of every rule."""
    prem, act = {}, {}
    for r in rules.get('protocol', []) + rules.get('construct', []):
        for f in r['concs']:
            prem.setdefault(fact_shape(f), set()).add(r['name'])
    for r in rules.get('protocol', []) + rules.get('destruct', []) + rules.get('construct', []):
        for f in r['acts']:
            act.setdefault(fact_shape(f), set()).add(r['name'])
    return prem, act


def goal_steps(entries, rules, out, where):
    """Coverage of premise and action steps (next revision), as
    `chain_steps`: every rule with a fact of the goal fact's shape is the
    rule of a `node` right after the `solveGoal` in some branch, and a step
    with no candidate at all has a `noRule` entry whose claim holds.  The
    `Out(t)` premise of the `irecv` node that a `kdPremise` adds is a
    premise step with no `solveGoal` of its own: it starts at the `chain`
    goal event right after the `kdPremise` (its branches are the `node`
    events that follow, or a `noRule` entry whose log ends at that event).
    Steps that start otherwise (a `KD` premise, a source, an action at a
    labelled node) are not counted."""
    prem, act = rule_candidates(rules)
    steps = {}
    for log, q in entries:
        h = 0
        for k, e in enumerate(log):
            h = hash((h, json.dumps(e, sort_keys=True)))
            if e.get('ev') == 'chain' and k > 0 and log[k - 1].get('ev') == 'kdPremise':
                # the irecv node's Out premise
                g = {'ev': 'premise', 'fact': {'n': 'Out', 'p': False, 'a': [log[k - 1].get('t')]},
                     'p': [log[k - 1].get('vl'), 0]}
                out['kdPremise Out steps seen'] = out.get('kdPremise Out steps seen', 0) + 1
            elif e.get('ev') != 'solveGoal':
                continue
            else:
                g = e.get('goal', {})
            kind = g.get('ev')
            if kind not in ('premise', 'action'):
                continue
            st = steps.setdefault(h, (kind, g, set()))[2]
            if k + 1 < len(log):
                nx = log[k + 1]
                st.add(nx['rule']['name'] if nx.get('ev') == 'node' else 'event:' + str(nx.get('ev')))
            elif q is not None and q.get('why') == 'noRule':
                st.add('noRule')
                w = q.get('witness') or {}
                f, among = w.get('fact'), w.get('among')
                if e.get('ev') == 'chain':
                    out['noRule after kdPremise'] = out.get('noRule after kdPremise', 0) + 1
                    if not isinstance(f, dict) or fact_shape(f) != ('Out', False, 1) or f.get('a') != g['fact']['a']:
                        out.setdefault('bad', []).append((where, 'noRule after kdPremise for %r' % (f,)))
                if not isinstance(f, dict):
                    out.setdefault('bad', []).append((where, 'noRule witness %r' % (w,)))
                    continue
                table = {'conclusions': prem, 'actions': act}.get(among)
                if (among == 'conclusions') != (kind == 'premise') and among != 'nodeActions':
                    out.setdefault('bad', []).append((where, 'noRule among %r for a %s goal' % (among, kind)))
                elif table is not None and table.get(fact_shape(f)):
                    out.setdefault('bad', []).append(
                        (where, 'noRule for %r but %s' % (fact_shape(f), sorted(table[fact_shape(f)]))))
                out['noRule'] = out.get('noRule', 0) + 1
            else:
                st.add('end:' + str(q.get('why') if q else 'case'))
    n = 0
    for h, (kind, g, st) in steps.items():
        if any(x.startswith('event:') for x in st) or not st & ({'noRule'} | {
                x for x in st if not x.startswith('end:')}):
            continue
        fa = g.get('fact') or {}
        shape = fact_shape(fa)
        if kind == 'premise' and shape[0] in ('KD', 'KU'):
            continue
        n += 1
        if 'noRule' in st:
            continue
        need = (prem if kind == 'premise' else act).get(shape, set())
        missing = need - st
        if missing:
            out.setdefault('bad', []).append(
                (where, '%s step %r without %s (has %s)' % (kind, shape, sorted(missing), sorted(st))))
    return n


def chain_steps(entries, required, out, where):
    """Coverage of explicit candidates at a chain step.

    `entries` are (log, entry) pairs: a source's cases and its precompute
    `pruned` entries, or a proof node's cases and `pruned` entries.  A
    chain step is a `solveGoal` of a chain goal, named by the log up to it;
    every entry whose log has that prefix is a branch of the step.  The
    event after the `solveGoal` names the candidate the branch took
    (`chainDirect`, or `node` with the destructor), and an entry that ends
    at the `solveGoal` names it by its `candidate` (a filter dropped it).
    For compact markers, only the proof checker has the state needed
    to reconstruct the omitted candidates. Report those steps separately."""
    steps = {}
    for log, q in entries:
        h = 0
        for k, e in enumerate(log):
            h = hash((h, json.dumps(e, sort_keys=True)))
            if e.get('ev') != 'solveGoal' or e.get('goal', {}).get('ev') != 'chain':
                continue
            st = steps.setdefault(h, set())
            if k + 1 < len(log):
                nx = log[k + 1]
                ev = nx.get('ev')
                if ev == 'chainDirect':
                    st.add('direct')
                elif ev == 'node':
                    st.add(nx['rule']['name'])
                elif ev == 'chainUnion':
                    st.add(('union', nx.get('k'), len(nx.get('args') or [])))
                else:
                    st.add('event:' + str(ev))
            elif compact_chain(q):
                st.add('compact')
            elif q is not None and isinstance(q.get('candidate'), dict):
                cand = q['candidate']
                if 'edge' in cand:
                    st.add('direct')
                elif 'extensions' in cand:
                    st.add('*')
                elif 'rule' in cand:
                    st.add(cand['rule']['name'])
            else:
                st.add('end:' + str(q.get('why') if q else 'case'))
    for h, st in steps.items():
        if 'event:unsupported' in st:
            out['chain steps unsupported'] = out.get('chain steps unsupported', 0) + 1
            continue
        if 'compact' in st:
            out['deferred'] = out.get('deferred', 0) + 1
            continue
        have = set(st)
        if '*' in have:
            have |= required
        unions = {x for x in st if isinstance(x, tuple)}
        if unions:
            # a union chain: the direct edge and one case per component
            n = {x[2] for x in unions}
            want = {('union', k, x) for x in n for k in range(x)} if len(n) == 1 else {'one args'}
            missing = ({'direct'} | want) - have
            if missing:
                out.setdefault('missing', []).append((where, sorted(map(str, missing)), sorted(map(str, st))))
            continue
        missing = ({'direct'} | required) - have
        if missing:
            out.setdefault('missing', []).append((where, sorted(missing), sorted(st)))
    return len(steps)


def perm_renaming_bad(e, x):
    """A `permutes` entry by a test up to renaming (next revision): its
    `renaming`, which binds message variables only, maps the dropped
    unifier's image of each key onto the kept one's image of that key (of
    the other premise variable, under `swap`, for swapUpToRenaming), modulo
    AC and C."""
    if 'renaming' not in x:
        return 'no renaming'
    if x['renaming'] is None:
        return 'null'
    u = e['unifiers']
    if not (isinstance(x.get('k'), int) and isinstance(x.get('of'), int)):
        return 'k/of'
    if any(b['v'].get('s') != 'msg' for b in x['renaming']):
        return 'renaming binds a variable that is not of sort msg'
    d = {key(b['v']): b['t'] for b in u[x['k']]}
    o = {key(b['v']): b['t'] for b in u[x['of']]}
    if set(d) != set(o):
        return 'the two unifiers have different domains'
    sw = {}
    if x['by'] == 'swapUpToRenaming':
        v1, v2 = (key(v) for v in e['swap'])
        sw = {v1: v2, v2: v1}
    sub = {key(b['v']): b['t'] for b in x['renaming']}
    for k, t in d.items():
        if apply(t, sub) != canon(o[sw.get(k, k)]):
            return 'renaming does not map the image of %s onto the kept one' % k
    return None


def edge_clash_bad(w):
    """The witness of an `edgeIndex` entry (next revision): two edges
    [[c, p], [c', p']] into one premise from different conclusion indices,
    or out of one conclusion (linear: not checked) into different premise
    indices."""
    try:
        (c1, p1), (c2, p2) = w
        if p1 == p2 and c1[1] != c2[1] or c1 == c2 and p1[1] != p2[1]:
            return None
        return 'the edges do not clash: %r' % (w,)
    except (TypeError, ValueError, IndexError):
        return 'witness %r' % (w,)


def key(v):
    return json.dumps(v, sort_keys=True)


def apply(t, s):
    """`t` under the substitution `s` (keyed by key(var)), normalised: AC
    arguments flattened and sorted, C arguments sorted (by key)."""
    if isinstance(t, dict) and set(t) == {'v'}:
        k = key(t['v'])
        return canon(s[k]) if k in s else t
    if isinstance(t, dict) and 'f' in t:
        args = [apply(a, s) for a in t['a']]
        return norm_app(t, args)
    return t


def canon(t):
    return apply(t, {})


def norm_app(t, args):
    if t['k'] in AC_KINDS:
        flat = []
        for a in args:
            if isinstance(a, dict) and a.get('f') == t['f'] and a.get('k') == t['k']:
                flat.extend(a['a'])
            else:
                flat.append(a)
        args = sorted(flat, key=key)
    elif t['k'] == 'c-builtin':
        args = sorted(args, key=key)
    return dict(t, a=args)


def path_ok(path, a, b):
    """`path` is a connected list of order steps from `a` to `b`."""
    if not isinstance(path, list) or not path:
        return False
    if path[0]['from'] != a or path[-1]['to'] != b:
        return False
    return all(step_ok(st) for st in path) and all(x['to'] == y['from'] for x, y in zip(path, path[1:]))


def chain_union_bad(e):
    """The shape of a `chainUnion` event: the node's facts are `KD` of the
    union of `args` and of component `k`; `known` has one entry per message
    variable component, its path (if any) from `node` to the chain's start."""
    want = {'ev', 'c', 'p', 'j', 'new', 'k', 'args', 'prems', 'concs', 'known'}
    if set(e) != want:
        return 'keys %s' % sorted(set(e) ^ want)
    args, k = e['args'], e['k']
    if not isinstance(args, list) or len(args) < 2 or not isinstance(k, int) or not 0 <= k < len(args):
        return 'k/args'
    if any(isinstance(a, dict) and a.get('f') == 'union' for a in args):
        return 'a component is a union'
    kd = lambda t: {'n': 'KD', 'p': True, 'a': [t]}
    if e['prems'] != [kd({'f': 'union', 'k': 'ac-union', 'a': args})]:
        return 'prems'
    if e['concs'] != [kd(args[k])]:
        return 'concs'
    if e['new'] != [e['j']]:
        return 'new'
    mv = [i for i, a in enumerate(args) if isinstance(a, dict) and set(a) == {'v'} and a['v'].get('s') == 'msg']
    if [x.get('k') for x in e['known']] != mv:
        return 'known components'
    for x in e['known']:
        if (x['node'] is None) != (x['path'] is None):
            return 'known node/path'
        if x['node'] is not None and (x['node'] == e['c'][0] or not path_ok(x['path'], x['node'], e['c'][0])):
            return 'known path'
    return None


def inst_formula(f, inst, depth=0):
    """The formula `f` with the outermost bound variables (de Bruijn index
    `depth + k`) replaced by `inst[n-1-k]`."""
    n = len(inst)
    if isinstance(f, list):
        return [inst_formula(x, inst, depth) for x in f]
    if not isinstance(f, dict):
        return f
    if set(f) == {'v'} and isinstance(f['v'], dict) and set(f['v']) == {'b'}:
        k = f['v']['b']
        if k >= depth:
            return inst[n - 1 - (k - depth)] if k - depth < n else {'v': {'b': k - n}}
        return f
    if 'q' in f and 'vars' in f:
        d = depth + len(f['vars'])
        return dict(f, guards=inst_formula(f['guards'], inst, d), body=inst_formula(f['body'], inst, d))
    return {k: inst_formula(v, inst, depth) for k, v in f.items()}


def canon_f(f):
    """A formula with its terms normalised as `canon`."""
    if isinstance(f, list):
        return [canon_f(x) for x in f]
    if isinstance(f, dict):
        if 'f' in f and 'a' in f and 'k' in f:
            return canon(f)
        return {k: canon_f(v) for k, v in f.items()}
    return f


def less_witness_ok(e):
    """None if the witness of the `less` event `e` fits its reason."""
    w, why, i, j = e['witness'], e['why'], e['i'], e['j']
    if why == 'fresh value':
        if 'route' in w:
            r = w['route']
            if not (r and r[0] == w['supplier'] and r[-1] == i):
                return 'fresh route'
            # next revision: the fresh value, a variable of sort fresh
            f = w.get('fresh')
            return None if isinstance(f, dict) and f.get('s') == 'fresh' else 'fresh route without its fresh value'
        if w.get('supplier') != i or not isinstance(w.get('at'), dict) or not place_ok(w['at'].get('place')):
            return 'fresh supplier/at'
        return None
    if why == 'normal form condition':
        return None if w['kd'][0] == i and w['ku'] == j and isinstance(w['kd'][1], int) else 'normal form nodes'
    if why == 'injective facts':
        c = w.get('case')
        if 'edgePrem' in w and not (isinstance(w['edgePrem'], int) and w['edgePrem'] >= 0):
            return 'injective edgePrem %r' % (w['edgePrem'],)
        # (the orderings j < k and i < j are the consumer's to find)
        if c == 'jk':
            ok = i == w['j'] and j == w['edge'][0] and 'jk' not in w
            return None if ok and w.get('place') else 'injective jk'
        if c == 'ij':
            ok = i == w['edge'][2] and j == w['j'] and 'jk' not in w and 'ij' not in w
            return None if ok and w.get('place') else 'injective ij'
        if c in ('smaller', 'notSmaller'):
            bad = mono_place_ok(w)
            if bad:
                return 'injective %s: %s' % (c, bad)
            a, b = w['nodes']
            if 'Decreasing' in w['behaviour']:
                a, b = b, a
            want = (a, b) if c == 'smaller' else (b, a)
            return None if (i, j) == want and len(w['terms']) == 2 else 'injective %s nodes' % c
        return 'injective case %r' % c
    return 'witness on reason %r' % why


def mono_place_ok(w):
    """None if the premise and argument indices of a monotonicity witness
    (`prems`, `arg`, `leaf`, `width`; next revision) are well formed."""
    if 'prems' not in w:
        return None
    p, a, l, n = w.get('prems'), w.get('arg'), w.get('leaf'), w.get('width')
    if not (isinstance(p, list) and len(p) == 2 and all(isinstance(x, int) and x >= 0 for x in p)):
        return 'prems %r' % (p,)
    if not (isinstance(a, int) and a >= 1 and isinstance(n, int) and n >= 1):
        return 'arg/width %r/%r' % (a, n)
    if 'leaf' not in w:
        # (a formula's ground: `leaf` and `pos` are not written)
        return None
    if not (isinstance(l, int) and 0 <= l < n):
        return 'leaf/width %r/%r' % (l, n)
    if not (isinstance(w.get('pos'), int) and w['pos'] >= l):
        return 'pos %r before leaf %r' % (w.get('pos'), l)
    return None


def formula_ground_ok(e):
    """None if the ground (`why`, `witness`) of a formula event fits its
    formula (next revision: formulas from injective facts)."""
    if e.get('why') != 'injective facts':
        return 'formula ground %r' % e.get('why')
    w, f = e.get('witness') or {}, e.get('f') or {}
    bad = mono_place_ok(w)
    if bad or 'prems' not in w:
        return bad or 'no prems'
    nodes = w.get('nodes')
    if not (isinstance(nodes, list) and len(nodes) == 2) or set(w) & {'first', 'leaf', 'pos', 'terms'}:
        return 'nodes, or fields format 7 does not write'
    pair = lambda l: sorted(key(canon(x)) for x in l)
    c = w.get('case')
    if c == 'constant':
        if w.get('behaviour') != 'Constant' or e['ev'] != 'fatom':
            return 'constant: behaviour %r, event %s' % (w.get('behaviour'), e['ev'])
        eq = (f.get('ato') or {}).get('eq')
        return None if eq else 'constant: formula is not s = t'
    if c == 'sameTerm':
        eq = (f.get('ato') or {}).get('eq')
        if 'Strictly' not in str(w.get('behaviour')) or e['ev'] != 'fatom' or not eq:
            return 'sameTerm: behaviour %r, event %s' % (w.get('behaviour'), e['ev'])
        return None if pair(eq) == pair([{'v': n} for n in nodes]) else 'sameTerm: formula is not the nodes\' equality'
    if c == 'comparable':
        if 'Strictly' not in str(w.get('behaviour')) or e['ev'] != 'fall':
            return 'comparable: behaviour %r, event %s' % (w.get('behaviour'), e['ev'])
        g = f.get('guards') or []
        if not (f.get('q') == 'all' and not f.get('vars') and f.get('body') == {'disj': []}
                and len(g) == 1 and 'eq' in g[0]):
            return 'comparable: formula is not not(s = t)'
        a, b = nodes
        return None if path_ok(w.get('path'), a, b) or path_ok(w.get('path'), b, a) else 'comparable: path'
    return 'case %r' % c


def merge_edges_ok(e):
    """None if the `edges` of a `mergeEdges` event (next revision) are, pair
    by pair, two edges into one premise from conclusions of one index of the
    pair's nodes, or two edges out of one conclusion into premises of one
    index of them (a clash pair: the indices differ)."""
    if 'edges' not in e:
        return None
    eqs, edges = e.get('eqs') or [], e['edges']
    if not isinstance(edges, list) or len(edges) != len(eqs):
        return 'edges %d for %d pairs' % (len(edges) if isinstance(edges, list) else -1, len(eqs))
    for (a, b), (e1, e2) in zip(eqs, edges):
        (c1, p1), (c2, p2) = e1, e2
        nodes = sorted([key(a), key(b)])
        if p1 == p2:
            if sorted([key(c1[0]), key(c2[0])]) != nodes:
                return 'edges into %r from %r, %r for the pair %r' % (p1, c1, c2, [a, b])
        elif c1 == c2:
            if sorted([key(p1[0]), key(p2[0])]) != nodes:
                return 'edges out of %r into %r, %r for the pair %r' % (c1, p1, p2, [a, b])
        else:
            return 'edges %r, %r share no end' % (e1, e2)
    return None


def clash_bad(c):
    """None if `clash` (next revision) is two rule instances or two facts
    whose shapes differ."""
    if not isinstance(c, dict) or len(c) != 1:
        return 'shape %r' % (c,)
    if 'rules' in c:
        l, r = c['rules']
        shape = lambda x: (x.get('name'), x.get('kind'), len(x.get('prems', [])), len(x.get('acts', [])), len(x.get('concs', [])))
        return None if shape(l) != shape(r) else 'rules of one shape %r' % (shape(l),)
    if 'facts' in c:
        l, r = c['facts']
        shape = lambda x: (x.get('n'), bool(x.get('p')), len(x.get('a', [])))
        return None if shape(l) != shape(r) else 'facts of one shape %r' % (shape(l),)
    return 'clash %r' % sorted(c)


def free_vars(x, out):
    """The free variables ({n, i, s}) in a JSON value."""
    if isinstance(x, dict):
        if set(x) == {'n', 'i', 's'}:
            out.add(key(x))
            return out
        for v in x.values():
            free_vars(v, out)
    elif isinstance(x, list):
        for v in x:
            free_vars(v, out)
    return out


ALTERNATIVES = ('substs', 'unifiers', 'variantSubsts')


def system_side(e):
    """The parts of event e in the names of the system: without the rule
    as the theory has it (`node`'s `rule`), the local variables of
    alternatives (the images of `substs`, `unifiers`, `variantSubsts`; the
    domain of `matcher`; the first of each pair of `locals`; `instance`,
    a term under a dropped alternative) and the case
    side of a `source` event (`srcGoal`, the domain of `inst`, `names`,
    `app`)."""
    if not isinstance(e, dict):
        return e
    if e.get('ev') == 'source':
        return [e.get('goal'), [y for _, y in e.get('inst') or []], e.get('new')]
    out = {}
    for k, v in e.items():
        if (e.get('ev') == 'node' and k == 'rule') or k == 'instance':
            continue
        if k in ALTERNATIVES and isinstance(v, list):
            out[k] = [[b.get('v') for b in alt if isinstance(b, dict)] if isinstance(alt, list) else system_side(alt)
                      for alt in v]
        elif k == 'matcher' and isinstance(v, list):
            out[k] = [b.get('t') for b in v if isinstance(b, dict)]
        elif k == 'locals' and isinstance(v, list):
            out[k] = [p[1] for p in v if isinstance(p, list) and len(p) == 2]
        else:
            out[k] = system_side(v) if isinstance(v, dict) else \
                [system_side(x) for x in v] if isinstance(v, list) else v
    return out


def snapshot_names_bad(system, L):
    """The variables that the events of a step's log L (a case's or a
    dropped branch's) use in the system's names (`system_side`) and that
    are neither variables of the snapshot `system` of the node the step
    starts from nor announced by an event of L: listed in a `new` (of any
    event of L, as the `eqSimp` events after an `eqs` list the variables of
    its `chosen`), or, after a `rename`, its images.  A `rename` uses the
    variables of its domain."""
    known = free_vars(system, set())
    for e in L:
        if isinstance(e, dict):
            free_vars(e.get('new') or [], known)
    used = set()
    for e in L:
        if not isinstance(e, dict):
            continue
        if e.get('ev') == 'rename':
            m = [p for p in e.get('map') or [] if isinstance(p, list) and len(p) == 2]
            free_vars([x for x, _ in m], used)
            bad = used - known
            if bad:
                return sorted(bad)
            free_vars([y for _, y in m], known)
        else:
            free_vars(system_side(e), used)
    return sorted(used - known)


def valuation_ok(d):
    """None if the decided atom `d` of an `evalAtoms` fits its ground."""
    a, v, why = d['atom'], d['value'], d['why']
    r = why.get('rule')
    if r == 'before':
        if not path_ok(why['path'], why['from'], why['to']):
            return 'before path'
        if 'less' in a:
            x, y = a['less']
            if (why['from'], why['to']) == (y.get('v'), x.get('v')):
                return None if v is False else 'before value'
            if (why['from'], why['to']) == (x.get('v'), y.get('v')):
                return None if v is True else 'before value'
            return 'before ends'
        if 'eq' in a:
            x, y = a['eq']
            ends = {key(why['from']), key(why['to'])}
            return None if v is False and ends == {key(x.get('v')), key(y.get('v'))} else 'before eq'
        return 'before on %s' % sorted(a)
    if r == 'sameNode':
        return None if 'less' in a and a['less'][0] == a['less'][1] and v is False else 'sameNode'
    if r == 'equal':
        return None if 'eq' in a and a['eq'][0] == a['eq'][1] and v is True else 'equal'
    if r == 'after':
        if 'inTrace' in why and not in_trace_ok(why['inTrace'], why['node']):
            return 'after inTrace'
        return None if 'last' in a and v is False and path_ok(why['path'], a['last'].get('v'), why['node']) else 'after'
    if r in ('lastBefore', 'lastNonUnifiable'):
        # the in-trace node: `j` of `last < j`, `i` of `i < last`
        if 'inTrace' in why and not ('less' in a and in_trace_ok(why['inTrace'], a['less'][1 if r == 'lastBefore' else 0].get('v'))):
            return r + ' inTrace'
        return None if v is (r == 'lastNonUnifiable') else r
    if r == 'lastAtomNonUnifiable':
        return None if v is False and 'last' in a else r
    if r in ('actionGoal', 'nodeAction', 'isLast'):
        return None if v is True else r
    if r in ('notUnifiable', 'nodesNonUnifiable', 'noUnifiableAction'):
        return None if v is False else r
    if r == 'subtermStore':
        return None if 'subterm' in a else r
    return 'rule %r' % r


def in_trace_ok(t, node):
    """`inTrace` of `node`: `{"node": node}`, "last" or `{"action": fact}`."""
    if t == 'last':
        return True
    if isinstance(t, dict) and set(t) == {'node'}:
        return t['node'] == node
    return isinstance(t, dict) and set(t) == {'action'} and isinstance(t['action'], dict)


def last_event_ok(e):
    """None if an event of the last node (`last`, `fnegLast`,
    `lastInjMerge`) has its shape, else what is wrong."""
    ev = e['ev']
    if ev == 'last':
        return None if {'node', 'was'} <= set(e) and isinstance(e['node'], dict) else 'last shape'
    if ev == 'fnegLast':
        if not ({'f', 'last', 'fresh', 'new'} <= set(e) and isinstance(e['fresh'], bool)):
            return 'fnegLast shape'
        f = e['f']
        if not (isinstance(f, dict) and f.get('q') == 'all' and f.get('vars') == []
                and len(f.get('guards', [])) == 1 and 'last' in f['guards'][0]):
            return 'fnegLast formula %r' % (f,)
        return None if e['new'] == ([e['last']] if e['fresh'] else []) else 'fnegLast new'
    if ev == 'lastInjMerge':
        cands = e.get('cands')
        if not cands or not all({'i', 'j', 'k', 'edge', 'at'} <= set(c) and 'ij' not in c for c in cands):
            return 'lastInjMerge cands'
        if len({key(c['k']) for c in cands}) != 1:
            return 'lastInjMerge: not one last node'
        for c in cands:
            if c['edge'] is None or c['edge'][0][0] != c['i'] or c['edge'][1][0] != c['k']:
                return 'lastInjMerge edge %r' % (c['edge'],)
            if not (isinstance(c['at'], dict) and len(c['at']) == 1 and set(c['at']) <= {'prem', 'conc'}):
                return 'lastInjMerge at %r' % (c['at'],)
        o = e.get('ordered')
        if o is not None:
            ends = {key(o[0]['from']), key(o[-1]['to'])} if o else set()
            if e.get('eqs') is not None or not any(ends == {key(c['j']), key(c['k'])} for c in cands):
                return 'lastInjMerge ordered'
            if not path_ok(o, o[0]['from'], o[-1]['to']):
                return 'lastInjMerge ordered path'
            return None
        pairs = {(key(c['j']), key(c['k'])) for c in cands}
        if not e.get('eqs') or {(key(a), key(b)) for a, b in e['eqs']} != pairs:
            return 'lastInjMerge eqs'
        return None
    return None


def rule_kinds(x, bad):
    if isinstance(x, list):
        for y in x:
            rule_kinds(y, bad)
    elif isinstance(x, dict):
        k = x.get('kind')
        if isinstance(k, str) and 'prems' in x:
            if k.startswith('constr:_') or k.startswith('destr:_') or (x.get('name') == 'Fresh') != (k == 'freshRule'):
                bad.append(k)
        for y in x.values():
            rule_kinds(y, bad)


def rule_names_of_kind(x, prefix, out):
    if isinstance(x, list):
        for y in x:
            rule_names_of_kind(y, prefix, out)
    elif isinstance(x, dict):
        k = x.get('kind')
        if isinstance(k, str) and 'prems' in x and k.startswith(prefix):
            out.append(x.get('name'))
        for y in x.values():
            rule_names_of_kind(y, prefix, out)


def place_ok(pl):
    if not isinstance(pl, dict):
        return False
    if set(pl) == {'newVar'}:
        return isinstance(pl['newVar'], int)
    return len(pl) == 2 and 'arg' in pl and len(set(pl) & {'prem', 'conc', 'act'}) == 1


def step_ok(st):
    """An order step: a reason whose nodes are the step's."""
    if not st.get('by'):
        return False
    for b in st['by']:
        if 'less' in b:
            continue
        c, p = b.get('edge') or b.get('chain')
        if c[0] != st['from'] or p[0] != st['to']:
            return False
    return True


def check_witness(method, w, unsupported=None):
    """None if `w` fits `method`, else what is wrong."""
    kind = method.split('/*')[-1].split('*/')[0].strip() if '/*' in method else ''
    if w is None:
        return None if kind in ('', 'SubtermCyclic', 'from formulas') else 'null witness'
    if kind == 'non-normal exponentiation rule instance':
        # The printed method has this name. Older forced exports can have
        # just the node. A bare KD(g) also has an empty known list in some
        # cases, so only the exporter, with the system, can test the power.
        if unsupported == 'contradiction ForbiddenExp' and set(w) == {'node'}:
            return None
        kind = 'ForbiddenExp'
    if kind == 'cyclic':
        cyc = w.get('cycle') or []
        if not cyc or not all(step_ok(st) for st in cyc):
            return 'cycle step without reason'
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            if a['to'] != b['from']:
                return 'cycle does not close'
        return None
    if kind == 'NodeAfterLast':
        path = w.get('path') or []
        if not path or path[0]['from'] != w['last'] or path[-1]['to'] != w['after']:
            return 'path ends'
        if not all(step_ok(st) for st in path) or any(a['to'] != b['from'] for a, b in zip(path, path[1:])):
            return 'path steps'
        if 'inTrace' in w and not in_trace_ok(w['inTrace'], w['after']):
            return 'inTrace'
        return None
    if kind == 'NonInjectiveFactInstance':
        if set(w) != {'i', 'j', 'k', 'lastIncompatible', 'edge', 'at'} \
                or not isinstance(w['lastIncompatible'], bool):
            return 'witness keys %s' % sorted(w)
        e, at = w['edge'], w['at']
        if (e is None) != (at is None):
            return 'edge and at'
        if e is not None:
            if not (isinstance(e, list) and len(e) == 2 and all(isinstance(x, list) and len(x) == 2 for x in e)):
                return 'malformed edge'
            if e[0][0] != w['i'] or e[1][0] != w['k']:
                return 'edge is not from i to k'
            if not (isinstance(at, dict) and len(at) == 1 and set(at) <= {'prem', 'conc'}
                    and isinstance(next(iter(at.values())), int)):
                return 'malformed at'
        return None
    shapes = {
        'non-normal terms': {'node', 'place', 'term', 'subterm', 'rule', 'matcher'},
        'forbidden KD-fact': {'node', 'conc', 'term'},
        'impossible chain': {'c', 'p', 'start', 'end', 'trueSubterm'},
        'ForbiddenChain': {'c', 'p', 'start', 'ku'},
        'ForbiddenExp': {'node', 'known'},
        'ForbiddenBP': {'node'},
        'ForbiddenACConstrChain': {'nodes'},
        'incompatible equalities': {'disj'},
        'from formulas': {'inserted', 'after'},
    }
    want = shapes.get(kind)
    if want is None:
        return None
    if set(w) != want:
        return 'witness keys %s' % sorted(w)
    if kind == 'ForbiddenExp':
        if not isinstance(w['known'], list):
            return 'known is not a list'
        if w['known'] and unsupported != 'contradiction ForbiddenExp':
            return 'known base variables without a ForbiddenExp exclusion'
    if kind == 'non-normal terms':
        if not place_ok(w['place']):
            return 'place'
        if not is_subterm(w['subterm'], w['term']):
            return 'subterm is not a subterm of term'
        r, m = w['rule'], w['matcher']
        if (r is None) != (m is None):
            return 'rule and matcher'
        if r is not None and (not isinstance(r, dict) or set(r) != {'lhs', 'rhs'}
                              or not isinstance(m, list)
                              or not all(isinstance(b, dict) and set(b) == {'v', 't'} for b in m)):
            return 'malformed rule or matcher'
    if kind == 'from formulas':
        ins = w['inserted']
        if not (isinstance(ins, dict) and ins.get('ev') == 'fdisj'):
            return 'inserted is not an fdisj'
    return None


def is_subterm(s, t):
    """Whether `s` is `t` or a subterm of it (syntactically)."""
    if s == t:
        return True
    return isinstance(t, dict) and any(is_subterm(s, a) for a in t.get('a') or [])


def current_format(head):
    return (isinstance(head, dict) and type(head.get('version')) is int and head['version'] == 7
            and type(head.get('revision', 0)) is int and head.get('revision', 0) == 0)


def table_ref(values, i):
    if type(i) is not int or not 0 <= i < len(values):
        raise ValueError('bad log table reference %r' % i)
    return values[i]


def read_theory_file(path, errs):
    """The records of a theory file, {digest: (kind, value)}, each checked
    against its digest (the SHA-256 of the record's text as written)."""
    recs = {}
    prefix = '{"digest":"sha256:'
    with open(path, encoding='utf-8') as f:
        header = json.loads(f.readline())
        if not current_format(header) or not isinstance(header.get('theory'), str):
            errs.append('theory file header %r' % header)
        for n, line in enumerate(f, 2):
            line = line.rstrip('\n')
            if not line.startswith(prefix) or not line.endswith('}'):
                errs.append('theory file line %d: malformed record' % n)
                continue
            digest = line[len('{"digest":"'):len(prefix) + 64]
            kind, sep, text = line[len(prefix) + 66:-1].partition(':')
            if line[len(prefix) + 64:len(prefix) + 66] != '",' or not sep:
                errs.append('theory file line %d: malformed record' % n)
                continue
            kind = json.loads(kind)
            if kind not in ('rules', 'source'):
                errs.append('theory file line %d: record of kind %r' % (n, kind))
            if 'sha256:' + hashlib.sha256(text.encode()).hexdigest() != digest:
                errs.append('theory file line %d: digest does not match' % n)
            if digest in recs:
                errs.append('theory file line %d: record %s twice' % (n, digest))
            recs[digest] = (kind, json.loads(text))
    return recs


def unpack_logs(table):
    """Restore the event fields before reconstructing log slices and substitutions."""
    variables, families = table['vars'], table['unifiers']

    def variable(x):
        return (isinstance(x, dict) and set(x) == {'i', 'n', 's'} and type(x['i']) is int
                and x['i'] >= 0 and isinstance(x['n'], str) and isinstance(x['s'], str))

    if not all(isinstance(t, list) for t in (variables, families, table['events'], table['entries'])) \
            or not all(map(variable, variables)) or not all(isinstance(us, list) for us in families):
        raise ValueError('malformed log table')

    def var(x):
        return x if variable(x) else table_ref(variables, x)

    def event(e):
        if not isinstance(e, dict) or not isinstance(e.get('ev'), str):
            raise ValueError('malformed event')
        e = dict(e)
        kind = e['ev']
        if kind in ('rename', 'source'):
            ns, ps = ('eliminated', 'map') if kind == 'rename' else ('new', 'inst')
            if ns in e:
                e[ns] = [var(x) for x in e[ns]]
            if ps in e:
                e[ps] = [[var(x), var(y)] for x, y in e[ps]]
            if kind == 'source' and 'app' in e:
                e['app'] = [event(sub) for sub in e['app']]
        if kind == 'eqs':
            if 'unifiers' in e and not isinstance(e['unifiers'], list):
                e['unifiers'] = table_ref(families, e['unifiers'])
            for field, other in [('eqs', 'posed'), ('chosen', 'free')]:
                if type(e.get(field)) is int and e[field] == 0:
                    e[field] = e[other]
                if field in e and not isinstance(e[field], list):
                    raise ValueError('bad shared field %s' % field)
        return e

    events = [event(e) for e in table['events']]
    entries = []
    for log in table['entries']:
        if not isinstance(log, dict) or not isinstance(log.get('ev'), list):
            raise ValueError('malformed log entry')
        entries.append(dict(log, ev=[table_ref(events, i) for i in log['ev']]))
    return entries


def resolve_logs(logs, errs, where):
    """The events of each log of a log table; a `subst` event gets `s`, its
    domain as bindings without terms (from `add`/`del` since the previous
    one of the log)."""
    out, raw = [], []
    for k, lg in enumerate(logs):
        if not isinstance(lg, dict) or not isinstance(lg.get('ev'), list) \
                or not set(lg) <= {'base', 'from', 'n', 'ev'} \
                or ('base' in lg) != ('from' in lg) or ('base' in lg) != ('n' in lg):
            errs.append('%s log %d: shape' % (where, k))
            raw.append([])
            out.append([])
            continue
        inherited = []
        if 'base' in lg:
            b, frm, n = lg['base'], lg['from'], lg['n']
            if not (type(b) is int and 0 <= b < k and type(frm) is int and type(n) is int
                    and frm >= 0 and n > 0 and frm + n <= len(out[b])):
                errs.append('%s log %d: base %r from %r n %r' % (where, k, b, frm, n))
            else:
                inherited = raw[b][frm:frm + n]
        # A non-prefix slice replays the original deltas in its own domain.
        raw.append(inherited + lg['ev'])
        seq, dom, doms = [], set(), {}
        for e in raw[k]:
            if isinstance(e, dict) and e.get('ev') == 'subst':
                if 's' in e or not set(e) <= {'ev', 'add', 'del'}:
                    errs.append('%s log %d: subst event %r' % (where, k, sorted(e)))
                add = {key(v): v for v in e.get('add', [])}
                dl = {key(v) for v in e.get('del', [])}
                if set(add) & dom or not dl <= dom or (not add and not dl and 'add' in e):
                    errs.append('%s log %d: subst add/del against the domain' % (where, k))
                doms.update(add)
                dom = (dom | set(add)) - dl
                e = dict(e)
                e['s'] = [{'v': doms[x]} for x in sorted(dom)]
            seq.append(e)
        out.append(seq)
    return out


def decode_app(evs):
    """The `app` of a `source` event, its `subst` events with `s`."""
    errs = []
    return resolve_logs([{'ev': evs}], errs, 'app')[0]


def load_certificate(p, d, errs):
    """A format-7 lemma file as one structure: logs in place of their
    numbers, the sources of the theory file (those the lemma refers to,
    numbered as its `sources`, then those they refer to) with their logs,
    and the rules of its rules record."""
    import os
    recs = read_theory_file(os.path.join(os.path.dirname(p) or '.', d['theoryFile']), errs)
    kind, rules = recs.get(d.get('rules'), (None, None))
    if kind != 'rules':
        errs.append('rules record %r missing' % d.get('rules'))
        rules = {'protocol': [], 'construct': [], 'destruct': []}
    order = list(d['sources'])
    ids = {}
    for dg in order:
        ids.setdefault(dg, len(ids))
    if len(ids) != len(order):
        errs.append('a source twice in sources')
    srcs = []
    i = 0
    while i < len(order):
        dg = order[i]
        i += 1
        kd, rec = recs.get(dg, (None, None))
        if kd != 'source':
            errs.append('source record %s missing' % dg)
            srcs.append({'id': len(srcs), 'goal': None, 'refined': False, 'cases': [], 'pruned': []})
            continue
        for r in rec['refs']:
            if r not in ids:
                ids[r] = len(order)
                order.append(r)
        sid = len(srcs)
        where = 'source %s' % dg[:15]
        logs = resolve_logs(unpack_logs(rec['logs']), errs, where)
        relink = lambda x: ids.get(rec['refs'][x]) if isinstance(x, int) and 0 <= x < len(rec['refs']) else ('bad', x)
        fix_events(logs, relink, rules, errs, where)
        cases = [{'id': c, 'log': table_ref(logs, x['log'])} for c, x in enumerate(rec['cases'])]
        pruned = []
        for q in rec['pruned']:
            q = dict(q)
            q['log'] = table_ref(logs, q['log'])
            if q.get('phase') == 'precompute':
                if 'srcId' in q or 'caseId' in q:
                    errs.append('%s: precompute entry with srcId/caseId' % where)
                q['srcId'], q['caseId'] = sid, None
            elif 'srcId' in q:
                q['srcId'] = relink(q['srcId'])
            pruned.append(q)
        srcs.append({'id': sid, 'goal': rec['goal'], 'refined': rec['refined'], 'cases': cases, 'pruned': pruned})
    logs = resolve_logs(unpack_logs(d['logs']), errs, 'lemma')
    nsrc = len(d['sources'])
    relink = lambda x: x if isinstance(x, int) and 0 <= x < nsrc else ('bad', x)
    fix_events(logs, relink, rules, errs, 'lemma')

    def proof(n):
        n['log'] = table_ref(logs, n['log'])
        for q in n.get('pruned', []):
            q['log'] = table_ref(logs, q['log'])
        for c in n.get('cases', []):
            proof(c['proof'])
    proof(d['proof'])
    for q in d['prunedOther']:
        q['log'] = table_ref(logs, q['log'])
    d['sources'] = srcs
    d['rules'] = rules
    return d


def fix_events(logs, relink, rules, errs, where):
    """In place: `source` events' srcId through `relink`, their `app`
    decoded; `node` events' rule index resolved."""
    seen = set()

    def walk(L):
        for e in L:
            if id(e) in seen or not isinstance(e, dict):
                continue
            seen.add(id(e))
            if e.get('ev') == 'source':
                e['srcId'] = relink(e.get('srcId'))
                if isinstance(e.get('app'), list):
                    e['app'] = decode_app(e['app'])
                    walk(e['app'])
            elif e.get('ev') == 'node':
                r = e.get('rule')
                if isinstance(r, list) and len(r) == 2 and r[0] in rules and isinstance(r[1], int) \
                        and 0 <= r[1] < len(rules[r[0]]):
                    e['rule'] = rules[r[0]][r[1]]
                elif not isinstance(r, dict):
                    errs.append('%s: node rule %r' % (where, r))
    for L in logs:
        walk(L)


def main():
    bad_files = 0
    for p in sys.argv[1:]:
        raw = open(p).read()
        d = json.loads(raw)
        errs = []
        if not current_format(d):
            print(p, 'unsupported version or revision')
            bad_files += 1
            continue
        if 'proof' not in d:
            print(p.split('/')[-1], 'no proof (%s)' % d.get('reasons', d.get('error')),
                  '' if not errs else errs)
            bad_files += bool(errs)
            continue
        if '"$src"' in raw or '"$log"' in raw or '"$snap"' in raw or '"$unfit"' in raw:
            errs.append('writer reference left')
        try:
            d = load_certificate(p, d, errs)
        except (ValueError, IndexError, KeyError, TypeError) as exc:
            print(p, 'invalid certificate:', exc)
            bad_files += 1
            continue
        # a proof by induction: the header's restrictions, and each case of
        # the root starts with its `induction` event
        induct = d['proof'].get('method') == 'induction'
        if induct != ('restrictions' in d):
            errs.append('restrictions in the header %s' % ('missing' if induct else 'without induction'))
        if not all(isinstance(r, dict) and set(r) == {'name', 'safety'} and isinstance(r['safety'], bool)
                   for r in d.get('restrictions', [])):
            errs.append('restrictions shape')
        if induct:
            for c in d['proof']['cases']:
                L = c['proof']['log']
                if len(L) < 2 or L[1].get('ev') != 'induction' or not c['name'].startswith(L[1].get('case', '?')):
                    errs.append('induction case %s without its event' % c['name'])
        S = d['sources']
        if [s['id'] for s in S] != list(range(len(S))):
            errs.append('source ids')
        for s in S:
            if [c['id'] for c in s['cases']] != list(range(len(s['cases']))):
                errs.append('case ids of %d' % s['id'])
            if not isinstance(s['refined'], bool):
                errs.append('refined')
        refs = set()
        stats = {'witnesses': 0, 'null witnesses': 0, 'matchers': 0, 'null matchers': 0,
                 'locals': 0, 'permutes': 0, 'nonNormal places': 0, 'splits': 0,
                 'redundant': 0, 'eqs with k': 0, 'nodes with srcId': 0, 'closed by a source without cases': 0,
                 'closed by a source, none fitting': 0, 'source events': 0, 'pruned apply': 0, 'pruned precompute': 0, 'node pruned tagged': 0}

        def check_ref(sid, cid, where):
            if not isinstance(sid, int) or not 0 <= sid < len(S):
                errs.append('%s: srcId %r' % (where, sid))
                return False
            if cid is not None and (not isinstance(cid, int) or not 0 <= cid < len(S[sid]['cases'])):
                errs.append('%s: caseId %r' % (where, cid))
                return False
            refs.add(sid)
            return True

        def app_start(L):
            evs = [e.get('ev') for e in L[:2]]
            return evs[:1] == ['rename'] or evs == ['eqDisj', 'rename']

        def witness(q, where):
            if q.get('method', '').strip() == 'contradiction':
                errs.append('%s: contradiction without its kind' % where)
            if 'witness' not in q:
                errs.append('%s: no witness' % where)
                return
            stats['witnesses'] += 1
            if q['witness'] is None:
                stats['null witnesses'] += 1
                kind = q['method']
                nulls[kind] = nulls.get(kind, 0) + 1
            bad = check_witness(q['method'], q['witness'], q.get('unsupported'))
            if bad:
                errs.append('%s: witness of %s: %s' % (where, q['method'], bad))

        def altk(s):
            return tuple(sorted((key(b['v']), key(b['t'])) for b in s))

        def listing_of(l):
            return [altk(x) for x in l] if isinstance(l, list) and all(isinstance(x, list) for x in l) else None

        def log(L, where):
            listing = {}      # the listings of disjunctions in this log (`from` of eqDisj)
            imported = set()  # ids that disjImport brought in since the last eqDisj
            arm = None        # the armDisj that the next eqSimp names
            snap = None       # the ids of the last eqDisj of this log
            announced = set()
            last_dom = None   # the domain of the last `subst` of this log
            restricted = None  # (kept, dropped) of a `restrict` not yet followed by a subst
            for e in L:
                ev = e.get('ev')
                if ev == 'subst':
                    dom = {key(b['v']) for b in e['s']}
                    if restricted is not None:
                        kept, dropped = restricted
                        if dom & dropped or not kept <= dom:
                            errs.append('%s: subst after restrict: dropped %s kept, %s of the rest missing'
                                        % (where, sorted(dom & dropped)[:3], sorted(kept - dom)[:3]))
                        restricted = None
                    last_dom = dom
                elif ev == 'restrict':
                    stats['restrict'] = stats.get('restrict', 0) + 1
                    dropped = {key(v) for v in e.get('dropped', [])}
                    if not dropped or len(dropped) != len(e['dropped']):
                        errs.append('%s: restrict %r' % (where, e.get('dropped')))
                    if last_dom is not None:
                        if not dropped <= last_dom:
                            errs.append('%s: restrict drops %s, not bindings of the store'
                                        % (where, sorted(dropped - last_dom)[:3]))
                        restricted = (last_dom - dropped, dropped)
                        last_dom = last_dom - dropped
                if ev in ('split', 'eqs') and 'armDisj' in e:
                    stats['armDisj'] = stats.get('armDisj', 0) + 1
                    arm = e['armDisj']
                    announced.add(arm)
                elif ev == 'eqSimp' and arm is not None:
                    # the first eqSimp of the arm's disjunction (others may
                    # come first) is its singleton, or minimize if refuted
                    if e.get('id') == arm:
                        if e.get('rule') not in ('singleton', 'minimize'):
                            errs.append('%s: armDisj %r first named by %r' % (where, arm, e.get('rule')))
                        arm = None
                elif ev in ('eqs', 'split', 'node', 'source', 'eqDisj') and arm is not None:
                    errs.append('%s: armDisj %r named by no eqSimp' % (where, arm))
                    arm = None
                if ev == 'eqs' and isinstance(e.get('later'), int):
                    announced.add(e['later'])
                if ev == 'node' and isinstance(e.get('variantsId'), int):
                    announced.add(e['variantsId'])
                if ev == 'disjImport':
                    stats['disjImport'] = stats.get('disjImport', 0) + 1
                    ids = e.get('ids')
                    if not isinstance(ids, list) or not all(isinstance(x, list) and len(x) == 2 for x in ids) \
                            or len({x[1] for x in ids}) != len(ids):
                        errs.append('%s: disjImport %r' % (where, ids))
                    else:
                        announced |= {x[1] for x in ids}
                if ev == 'eqDisj':
                    for c in e['conj']:
                        fr = c.get('from')
                        if set(c) - {'id', 'from'}:
                            errs.append('%s: eqDisj entry with %s' % (where, sorted(set(c) - {'id', 'from'})))
                        if fr is not None:
                            stats['eqDisj from'] = stats.get('eqDisj from', 0) + 1
                            if not isinstance(fr, list) or not all(isinstance(k, int) and k >= 0 for k in fr) \
                                    or len(set(fr)) != len(fr):
                                errs.append('%s: eqDisj %r from %r' % (where, c['id'], fr))
                if ev == 'eqDisj':
                    ids = {c['id'] for c in e['conj']}
                    if snap is not None:
                        stats['eqDisj checked'] = stats.get('eqDisj checked', 0) + 1
                        unknown = ids - snap - announced
                        if unknown:
                            errs.append('%s: eqDisj ids %s not announced' % (where, sorted(unknown)))
                    snap, announced = ids, set()
                if ev in ('fatom', 'fall', 'fnegNodeEq') and ('why' in e or 'witness' in e):
                    stats['formula grounds'] = stats.get('formula grounds', 0) + 1
                    bad = formula_ground_ok(e)
                    if bad:
                        errs.append('%s: %s ground: %s' % (where, ev, bad))
                elif ev == 'merge':
                    stats['merge ' + str(e.get('why'))] = stats.get('merge ' + str(e.get('why')), 0) + 1
                    if e.get('why') in ('ku', 'kd') and 'term' in e:
                        stats['merge with term'] = stats.get('merge with term', 0) + 1
                        if not isinstance(e['term'], dict):
                            errs.append('%s: merge term %r' % (where, e['term']))
                    elif 'term' in e:
                        errs.append('%s: merge %s with a term' % (where, e.get('why')))
                elif ev == 'mergeEdges':
                    stats['mergeEdges'] = stats.get('mergeEdges', 0) + 1
                    if 'edges' in e:
                        stats['mergeEdges with edges'] = stats.get('mergeEdges with edges', 0) + 1
                    bad = merge_edges_ok(e)
                    if bad:
                        errs.append('%s: mergeEdges: %s' % (where, bad))
                if ev == 'less' and 'witness' in e:
                    stats['less witnesses'] = stats.get('less witnesses', 0) + 1
                    if e.get('fromCase'):
                        stats['less fromCase with witness'] = stats.get('less fromCase with witness', 0) + 1
                    if e.get('why') == 'injective facts':
                        wc = (e['witness'] or {}).get('case')
                        stats['less injective ' + str(wc)] = stats.get('less injective ' + str(wc), 0) + 1
                        if 'prems' in (e['witness'] or {}) or 'edgePrem' in (e['witness'] or {}):
                            stats['less injective with indices'] = stats.get('less injective with indices', 0) + 1
                    bad = less_witness_ok(e)
                    if bad:
                        errs.append('%s: less witness: %s' % (where, bad))
                elif ev == 'less' and e.get('fromCase') and e.get('why') == 'injective facts':
                    stats['less fromCase injective without witness'] = stats.get('less fromCase injective without witness', 0) + 1
                elif ev == 'less' and not e.get('fromCase') and e.get('why') in ('fresh value', 'normal form condition', 'injective facts'):
                    errs.append('%s: less %s without witness' % (where, e['why']))
                if ev == 'evalAtoms':
                    if 'valuation' in e or e.get('byLast', True) is not True:
                        errs.append('%s: evalAtoms with valuation' % where)
                    else:
                        stats['evalAtoms'] = stats.get('evalAtoms', 0) + 1
                if ev in ('last', 'fnegLast', 'lastInjMerge'):
                    stats[ev] = stats.get(ev, 0) + 1
                    bad = last_event_ok(e)
                    if bad:
                        errs.append('%s: %s' % (where, bad))
                if ev == 'induction':
                    stats['induction'] = stats.get('induction', 0) + 1
                    pos = next(k for k, x in enumerate(L) if x is e)
                    if pos != 1 or L[0].get('ev') != 'step' or L[0].get('id') != 0:
                        errs.append('%s: induction event not first in the root step' % where)
                    if e.get('case') not in ('empty_trace', 'non_empty_trace') or 'f' not in e or 'neg' not in e \
                            or ('ih' in e) != (e.get('case') == 'non_empty_trace'):
                        errs.append('%s: induction event shape' % where)
                    elif e['case'] == 'empty_trace' and e['f'] not in ({'conj': []}, {'disj': []}):
                        errs.append('%s: induction base case formula %r' % (where, e['f']))
                if ev == 'unsupported' and e.get('what') == 'negated last or subterm atom':
                    errs.append('%s: negated last not split from negated subterm' % where)
                if ev == 'allInst':
                    stats['allInst'] = stats.get('allInst', 0) + 1
                    cl = e['clause']
                    vs = cl.get('vars', []) if cl.get('q') == 'all' else []
                    gs = cl.get('guards', []) if cl.get('q') == 'all' else []
                    inst, grefs = e.get('inst'), e.get('guards')
                    if e.get('store') not in ('formulas', 'lemmas') or not isinstance(inst, list) \
                            or len(inst) != len(vs) or not isinstance(grefs, list) or len(grefs) != len(gs):
                        errs.append('%s: allInst shape' % where)
                    else:
                        for g, ref in zip(gs, grefs):
                            if ('action' in g) != (ref is not None):
                                errs.append('%s: allInst guard reference' % where)
                            elif ref is not None:
                                at = canon(inst_formula(g['at'], inst))
                                if at != {'v': ref.get('node', ref.get('goal'))}:
                                    errs.append('%s: allInst guard at %r, reference %r' % (where, at, ref))
                        body = inst_formula(cl['body'], inst) if cl.get('q') == 'all' else cl
                        others = [inst_formula(g, inst) for g in gs if 'action' not in g and 'eq' not in g]
                        want = {'q': 'all', 'vars': [], 'guards': others, 'body': body} if others else body
                        got = e.get('instance', e.get('implied'))
                        if key(canon_f(want)) != key(canon_f(got)):
                            stats['allInst instance differs'] = stats.get('allInst instance differs', 0) + 1
                            if 'instance' in e or len(stats.setdefault('allInst examples', [])) < 1:
                                errs.append('%s: allInst instance is not the clause under inst' % where)
                if ev == 'fex' and 'opened' not in e:
                    errs.append('%s: fex without opened' % where)
                if ev == 'formulaNorm':
                    stats['formulaNorm'] = stats.get('formulaNorm', 0) + 1
                    if e['f'] == e['f2'] or e.get('store') not in ('formulas', 'solvedFormulas', 'lemmas'):
                        errs.append('%s: formulaNorm' % where)
                if ev == 'rename' and 'eliminated' in e:
                    mk = {key(b[0]) if isinstance(b, list) else key(b.get('v')) for b in e['map']}
                    if not {key(x) for x in e['eliminated']} <= mk:
                        errs.append('%s: rename eliminated not in map' % where)
                if ev == 'split':
                    stats['splits'] += 1
                    if 'arm' in e or 'substs' in e:
                        errs.append('%s: split with arm or substs' % where)
                if ev == 'eqs' and 'later' in e:
                    laters.add(e['later'])
                if ev == 'eqSimp':
                    if 'kept' in e:
                        kept = e.get('kept')
                        if kept != sorted(set(e.get('from') or [])) or \
                                set(kept) & {x['k'] for x in e.get('dropped', [])}:
                            errs.append('%s: eqSimp kept %r from %r' % (where, kept, e.get('from')))
                    if set(e) & {'substs', 'applied', 'locals', 'removed'} or \
                            any(set(dr) - {'k', 'why'} for dr in e.get('dropped', [])):
                        errs.append('%s: eqSimp with fields format 7 does not write' % where)
                if ev == 'eqs' and 'matcher' in e:
                    stats['matchers'] += 1
                    if e['matcher'] is None:
                        stats['null matchers'] += 1
                    else:
                        sub = {key(b['v']): b['t'] for b in e['matcher']}
                        ch = {key(b['v']): canon(b['t']) for b in e['chosen']}
                        for b in e['unifiers'][e['k']]:
                            got = apply(b['t'], sub)
                            if ch.get(key(b['v']), canon({'v': b['v']})) != got:
                                errs.append('%s: chosen is not unifier k under matcher' % where)
                                break
                if ev == 'eqs' and 'permuted' in e:
                    stats['permutes'] += 1
                    pm = e.get('permutes')
                    n = len(e['unifiers'])
                    if pm is not None and (sorted(x['k'] for x in pm) != sorted(e['permuted'])
                                           or any(not isinstance(x['of'], int) or not 0 <= x['of'] < n
                                                  or x['of'] == x['k'] for x in pm)):
                        errs.append('%s: permutes %r vs permuted %r' % (where, pm, e['permuted']))
                    for x in pm or []:
                        if x.get('by') in ('swapUpToRenaming', 'upToRenaming'):
                            bad = perm_renaming_bad(e, x)
                            if bad == 'null':
                                stats['null renamings'] = stats.get('null renamings', 0) + 1
                            elif bad:
                                errs.append('%s: permutes k=%r: %s' % (where, x.get('k'), bad))
                            else:
                                stats['renamings'] = stats.get('renamings', 0) + 1
                                if not all(isinstance(b['t'], dict) and set(b['t']) == {'v'} for b in x['renaming']) \
                                        or len({key(b['t']) for b in x['renaming']}) != len(x['renaming']):
                                    stats['renamings not injective on variables'] = \
                                        stats.get('renamings not injective on variables', 0) + 1
                if ev == 'chainUnion':
                    bad = chain_union_bad(e)
                    if bad:
                        errs.append('%s: chainUnion %s' % (where, bad))
                    stats['chainUnion'] = stats.get('chainUnion', 0) + 1
                    nw = sum(x['node'] is None for x in e['known'] or [])
                    if nw:
                        stats['chainUnion var components without KU'] = \
                            stats.get('chainUnion var components without KU', 0) + nw
                if ev in NEW_EVENTS and not isinstance(e.get('new'), list):
                    errs.append('%s: %s without new' % (where, ev))
                if ev == 'eqs' and isinstance(e.get('k'), int) and e.get('chosen') is not None \
                        and isinstance(e.get('unifiers'), list) and not e.get('dead'):
                    stats['eqs with k'] += 1
                    u = e['unifiers']
                    if not instance(u[e['k']], e['chosen']) and any(instance(x, e['chosen']) for x in u):
                        errs.append('%s: eqs k=%d names another unifier than chosen' % (where, e['k']))
                if ev == 'source' and not isinstance(e.get('refinedIdx'), int):
                    errs.append('%s: source without refinedIdx' % where)
                if e.get('ev') == 'source':
                    stats['source events'] += 1
                    keys = set(e)
                    want = {'ev', 'srcId', 'caseId', 'refinedIdx', 'goal', 'inst', 'app'}
                    # `new` from the next revision on: images of `inst` only
                    if 'new' in keys:
                        keys.discard('new')
                        images = {json.dumps(y, sort_keys=True) for _, y in e['inst']}
                        if not all(json.dumps(v, sort_keys=True) in images for v in e['new']):
                            errs.append('%s: source new is not among the images of inst' % where)
                        stats['source new'] = stats.get('source new', 0) + len(e['new'])
                    if keys != want:
                        errs.append('%s: source keys %s' % (where, sorted(keys ^ want)))
                        continue
                    check_ref(e['srcId'], e['caseId'], where)
                    if e['caseId'] is None:
                        errs.append('%s: source event without case' % where)
                    if not app_start(e['app']):
                        errs.append('%s: app does not start with rename' % where)
                    log(e['app'], where + '/app')

        def pruned(q, where, own=None, node=False, case_names=()):
            if q.get('why') == 'eqStore':
                dead = any(e.get('ev') == 'eqs' and e.get('dead') for e in q.get('log', []))
                if 'clash' in q:
                    stats['eqStore clash'] = stats.get('eqStore clash', 0) + 1
                    bad = clash_bad(q['clash'])
                    if bad or dead:
                        errs.append('%s: clash: %s' % (where, bad or 'with a dead eqs'))
                elif dead:
                    stats['eqStore dead eqs'] = stats.get('eqStore dead eqs', 0) + 1
                else:
                    stats['eqStore unstated'] = stats.get('eqStore unstated', 0) + 1
            elif 'clash' in q:
                errs.append('%s: clash on a %s entry' % (where, q.get('why')))
            if q.get('why') == 'edgeIndex':
                stats['edgeIndex'] = stats.get('edgeIndex', 0) + 1
                bad = edge_clash_bad(q.get('witness'))
                if bad:
                    errs.append('%s: edgeIndex: %s' % (where, bad))
            if q.get('why') == 'deadChain' and own is None:
                errs.append('%s: deadChain outside a source' % where)
            if q.get('why') in (*CHAIN_FILTERS, 'deadChain'):
                stats[q['why']] = stats.get(q['why'], 0) + 1
                bad = dropped_candidate_ok(q)
                if bad:
                    errs.append('%s: %s: %s' % (where, q['why'], bad))
            if q.get('why') == 'redundant':
                stats['redundant'] += 1
                want = 'stepEnd' if node else {'precompute': 'passEnd', 'apply': 'refineEnd'}.get(q.get('phase'))
                if q.get('compared') != want:
                    errs.append('%s: redundant compared %r, expected %r' % (where, q.get('compared'), want))
                rn = q.get('renaming')
                if isinstance(rn, list):
                    xs = [key(x) for x, _ in rn]
                    zs = [key(z) for _, z in rn]
                    if len(set(xs)) != len(xs) or len(set(zs)) != len(zs) or any(x == z for x, z in zip(xs, zs)):
                        errs.append('%s: redundant renaming is not a renaming: %r' % (where, rn))
                if 'keep' not in q or not isinstance(q.get('renaming'), (list, type(None))):
                    errs.append('%s: redundant without keep/renaming' % where)
                elif node:
                    if q['keep'] not in case_names:
                        errs.append('%s: redundant keep %r is not a case' % (where, q['keep']))
                elif q.get('phase') == 'precompute':
                    if not (isinstance(q['keep'], int) and q['keep'] < len(S[own]['cases'])):
                        errs.append('%s: redundant keep %r is not a case of the source' % (where, q['keep']))
                elif not isinstance(q['keep'], int):
                    errs.append('%s: redundant keep %r' % (where, q['keep']))
            if q.get('why') == 'system':
                if 'method' not in q:
                    errs.append('%s: system entry without method' % where)
                else:
                    witness(q, where)
            if 'unsupported' in q:
                unsupported.add(q['unsupported'])
            ph = q.get('phase')
            if node:
                srcev = [e for e in q['log'] if e.get('ev') == 'source']
                if srcev:
                    stats['node pruned tagged'] += 1
                    last = srcev[-1]
                    if (q.get('srcId'), q.get('caseId'), ph) != (last['srcId'], last['caseId'], 'apply'):
                        errs.append('%s: node pruned does not name its last source event' % where)
                elif ph is not None:
                    errs.append('%s: node pruned tagged without source event' % where)
            elif ph == 'precompute':
                stats['pruned precompute'] += 1
                if q['srcId'] != own or q['caseId'] is not None:
                    errs.append('%s: precompute entry of another source' % where)
            elif ph == 'apply':
                stats['pruned apply'] += 1
                if q['caseId'] is None or not app_start(q['log']):
                    errs.append('%s: apply entry %r' % (where, [e.get('ev') for e in q['log'][:2]]))
            else:
                errs.append('%s: pruned without phase' % where)
            if ph is not None:
                check_ref(q.get('srcId'), q.get('caseId'), where)
            log(q['log'], where)

        unsupported = set()
        caseless = []
        nulls = {}
        laters = set()

        other_refs = set()   # indices of prunedOther named by proof nodes

        def node(n, path, seen=frozenset()):
            if 'system' in n:
                stats['snapshots'] = stats.get('snapshots', 0) + 1
                steps = [(c['proof']['log'], '%s/%s' % (path, c['name'])) for c in n['cases']]
                steps += [(q['log'], '%s/pruned%d' % (path, i)) for i, q in enumerate(n['pruned'])]
                for L, where in steps:
                    bad = snapshot_names_bad(n['system'], L)
                    if bad:
                        errs.append('%s: names neither of the snapshot nor new: %s' % (where, bad[:5]))
            if 'prunedOther' in n:
                po = n['prunedOther']
                if not isinstance(po, list) or not po or po != sorted(set(po)) \
                        or not all(isinstance(i, int) and 0 <= i < len(d['prunedOther']) for i in po):
                    errs.append('%s: prunedOther %r' % (path, po))
                else:
                    stats['nodes with prunedOther'] = stats.get('nodes with prunedOther', 0) + 1
                    other_refs.update(po)
                    for i in po:
                        q = d['prunedOther'][i]
                        if q.get('srcId') != n.get('srcId') or q.get('phase') != 'apply':
                            errs.append('%s: prunedOther %d of source %r, phase %r; the node applies %r'
                                        % (path, i, q.get('srcId'), q.get('phase'), n.get('srcId')))
            laters.clear()
            log(n['log'], path)
            seen = seen | laters
            if 'staleGoal' in n:
                stats['stale goals'] = stats.get('stale goals', 0) + 1
                sg = n['staleGoal']
                g = n.get('goal') or {}
                if g.get('ev') != 'premise' or sg.get('nodeFact') == g.get('fact'):
                    errs.append('%s: staleGoal on a goal that is not stale' % path)
                m = sg.get('merge')
                if m is None:
                    stats['stale goals without merge'] = stats.get('stale goals without merge', 0) + 1
                elif m.get('disj') not in seen or not isinstance(m.get('pending'), bool):
                    errs.append('%s: staleGoal merge %r not created on the path' % (path, m))
            if 'unsupported' in n:
                unsupported.add(n['unsupported'])
            leaf = n['method'].startswith('contradiction')
            if leaf:
                if 'srcId' in n:
                    errs.append('%s: leaf with srcId' % path)
                witness(n, path)
            elif 'srcId' not in n:
                errs.append('%s: node without srcId' % path)
            else:
                sid = n['srcId']
                if sid is not None:
                    stats['nodes with srcId'] += 1
                    check_ref(sid, None, path)
                tops = [e['srcId'] for c in n['cases'] for e in c['proof']['log'] if e.get('ev') == 'source']
                tops += [e['srcId'] for q in n['pruned'] for e in q['log'] if e.get('ev') == 'source']
                if any(t != sid for t in tops):
                    errs.append('%s: source events name %s, the node %r' % (path, sorted(set(tops)), sid))
                g = n.get('goal') or {}
                if not n['cases'] and not n['pruned'] and g.get('ev') in ('premise', 'action'):
                    if sid is None:
                        errs.append('%s: goal closed without case and without srcId' % path)
                    elif S[sid]['cases']:
                        stats['closed by a source, none fitting'] += 1
                    else:
                        stats['closed by a source without cases'] += 1
            for i, q in enumerate(n['pruned']):
                pruned(q, '%s/pruned%d' % (path, i), node=True,
                       case_names={c['name'] for c in n['cases']})
            if not n['cases'] and n.get('goal'):
                caseless.append(n['goal'])
            for c in n['cases']:
                node(c['proof'], path + '/' + c['name'], seen)

        node(d['proof'], 'proof')
        for i, q in enumerate(d['prunedOther']):
            if q.get('phase') == 'apply' and i not in other_refs:
                errs.append('prunedOther%d: named by no proof node' % i)
            if q.get('phase') != 'apply':
                errs.append('prunedOther%d: phase %r' % (i, q.get('phase')))
            pruned(q, 'prunedOther%d' % i)
        reach = set(refs)
        for s in S:
            before = set(refs)
            for c in s['cases']:
                log(c['log'], 'src%d/case%d' % (s['id'], c['id']))
            for i, q in enumerate(s['pruned']):
                pruned(q, 'src%d/pruned%d' % (s['id'], i), own=s['id'])
        # reachability from the proof
        nested = {}
        for s in S:
            r = set()
            def scan(L):
                for e in L:
                    if e.get('ev') == 'source':
                        r.add(e['srcId'])
                        scan(e['app'])
            for c in s['cases']:
                scan(c['log'])
            for q in s['pruned']:
                if q.get('phase') == 'apply':
                    r.add(q['srcId'])
                scan(q['log'])
            nested[s['id']] = r
        top = set()
        def scan_top(L):
            for e in L:
                if e.get('ev') == 'source':
                    top.add(e['srcId'])
        def walk(n):
            if n.get('srcId') is not None:
                top.add(n['srcId'])
            scan_top(n['log'])
            for q in n['pruned']:
                scan_top(q['log'])
            for c in n['cases']:
                walk(c['proof'])
        walk(d['proof'])
        top |= {q['srcId'] for q in d['prunedOther']}
        goals = [json.dumps(g, sort_keys=True) for g in caseless]
        seen = set(top)
        todo = list(top)
        while todo:
            k = todo.pop()
            for j in nested[k]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        unreached = [s['id'] for s in S if s['id'] not in seen]
        # a source with no case fitting a goal: reached through no reference
        stats['sources reached only as caseless'] = len(unreached)
        reasons = set(d.get('reasons', []))
        if unsupported != {r for r in reasons if r.startswith('contradiction ')}:
            errs.append('unsupported %s vs reasons %s' % (sorted(unsupported), sorted(reasons)))
        if d.get('fragment') is False and not d.get('forced'):
            errs.append('fragment false with a proof but not forced')
        badk = []
        rule_kinds(d, badk)
        if badk:
            errs.append('rule kinds %s' % sorted(set(badk)))
        # every chain step covers the direct edge and every destructor
        rules = d.get('rules')
        if isinstance(rules, dict):
            required = {r['name'] for r in rules['destruct']}
            dnames = [r['name'] for r in rules['destruct']]
            if len(dnames) != len(required):
                stats['destructor names repeated'] = len(dnames) - len(required)
        else:
            # before the export lists them: the destructors the file uses
            found = []
            rule_names_of_kind(d, 'destr:', found)
            required = set(found)
            stats['destructors inferred'] = True
        cov = {}
        gcov = {}
        nsteps = 0
        gsteps = 0
        for s in S:
            ents = [(c['log'], None) for c in s['cases']] + \
                [(q['log'], q) for q in s['pruned'] if q.get('phase') == 'precompute']
            nsteps += chain_steps(ents, required, cov, 'source %d' % s['id'])
            if isinstance(rules, dict):
                gsteps += goal_steps(ents, rules, gcov, 'source %d' % s['id'])
        def cover_nodes(n, path):
            nonlocal nsteps, gsteps
            ents = [(c['proof']['log'], None) for c in n['cases']] + [(q['log'], q) for q in n['pruned']]
            nsteps += chain_steps(ents, required, cov, path)
            if isinstance(rules, dict):
                gsteps += goal_steps(ents, rules, gcov, path)
            for c in n['cases']:
                cover_nodes(c['proof'], path + '/' + str(c.get('name')))
        cover_nodes(d['proof'], 'proof')
        stats['chain steps'] = nsteps
        stats['chain coverage deferred to Lean'] = cov.get('deferred', 0)
        if isinstance(rules, dict):
            stats['premise/action steps'] = gsteps
            stats['noRule'] = gcov.get('noRule', 0)
            stats['noRule after kdPremise'] = gcov.get('noRule after kdPremise', 0)
            stats['kdPremise Out steps seen'] = gcov.get('kdPremise Out steps seen', 0)
            for where, msg in gcov.get('bad', []):
                errs.append('%s: %s' % (where, msg))
            stats['premise/action steps incomplete'] = len(gcov.get('bad', []))
        if cov.get('chain steps unsupported'):
            stats['chain steps unsupported'] = cov['chain steps unsupported']
        for where, missing, st in cov.get('missing', []):
            errs.append('%s: chain step without %s (has %s)' % (where, missing, st))
        stats['chain steps incomplete'] = len(cov.get('missing', []))
        fresh = check_file(d, p.split('/')[-1])
        stats['new listed'] = fresh['new']
        if fresh['unlisted'] or fresh['not new'] or fresh['missing new'] or fresh['used after restrict']:
            errs.append('new variables: %d eqs with unlisted ones, %d lists of seen ones, '
                        '%d events adding unlisted ones, %d using a variable a restrict dropped'
                        % (fresh['unlisted'], fresh['not new'], fresh['missing new'],
                           fresh['used after restrict']))
        print(p.split('/')[-1], 'OK' if not errs else 'ERRORS', len(S), 'sources', stats,
              'caseless goals', len(goals), 'null witnesses by kind', nulls)
        for e in errs[:8]:
            print('   ', e)
        bad_files += bool(errs)
    print('files with errors:', bad_files)
    return 1 if bad_files else 0


if __name__ == '__main__':
    sys.exit(main())
