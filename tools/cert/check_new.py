#!/usr/bin/env python3
"""Check `new` of eqSimp events against `chosen` of the eqs event before them.

  check_new.py FILE.json ...

Along each path of the proof (the log of a step continues the logs of the
steps above it): for each `eqs` event with `chosen`, a variable of the
images in `chosen` that occurs in no earlier event of the path was
introduced by the unifier (or by a disjunction folded in the same step), so
the `eqSimp` events that follow it (up to the next event of another kind
than eqSimp/eqDisj/subst) must list it in `new`.  Also: a variable listed
in `new` occurs in no earlier event of the path.  A `rename` event renames
the variables it lists; a `source` event's case is read from the `rename`
of its `app`.
"""
import json
import sys


def vars_of(t, out):
    if isinstance(t, dict):
        if 'v' in t and len(t) == 1:
            out.add(json.dumps(t['v'], sort_keys=True))
            return
        for a in t.get('a', []):
            vars_of(a, out)
    elif isinstance(t, list):
        for x in t:
            vars_of(x, out)


# The variables an event adds to the system, by event: each that is not a
# variable of the path before must be in the event's `new` (next revision).
PAYLOAD = {
    'node': lambda e: [e.get('inst'), e.get('id')],
    'chainUnion': lambda e: [e.get('j'), e.get('prems'), e.get('concs')],
    'exploitFr': lambda e: [e.get('j')],
    'exploitIn': lambda e: [e.get('j')],
    'exploitKU': lambda e: [e.get('vk')],
    'requiresKU': lambda e: [e.get('vk')],
    'kdPremise': lambda e: [e.get('vl'), e.get('t')],
    'fex': lambda e: [e.get('vars')],
    'fnegLast': lambda e: [e.get('last')] if e.get('fresh') else [],
    'source': lambda e: [[y for x, y in e.get('inst', [])]],
}


def check(L, seen, where, res, end_of_step=True):
    gone = set()   # variables a `restrict` dropped and no `new` listed since
    for i, e in enumerate(L):
        if not isinstance(e, dict):
            continue
        if e.get('ev') in PAYLOAD:
            added = set()
            deep(PAYLOAD[e['ev']](e), added)
            listed = set()
            vars_of([{'v': v} for v in e.get('new', [])], listed)
            missing = added - seen - listed
            if missing:
                res['missing new'] = res.get('missing new', 0) + 1
                if res['missing new'] <= 3:
                    print(where, e.get('ev'), 'at', i, 'adds unlisted', sorted(missing)[:4])
        if e.get('ev') == 'eqs' and e.get('chosen'):
            fresh = set()
            for b in e['chosen']:
                vars_of(b['t'], fresh)
            fresh -= seen
            known = set()
            deep([e.get('eqs'), e.get('posed')], known)
            fresh -= known
            if fresh:
                listed = set()
                for f in L[i + 1:]:
                    if f.get('ev') == 'eqSimp':
                        vars_of([{'v': v} for v in f.get('new', [])], listed)
                    elif f.get('ev') not in ('eqDisj', 'subst'):
                        break
                res['eqs'] += 1
                if not fresh <= listed:
                    res['unlisted'] += 1
                    if res['unlisted'] <= 3:
                        print(where, 'eqs at', i, 'unlisted', sorted(fresh - listed)[:4])
        if isinstance(e.get('new'), list):
            new = set()
            vars_of([{'v': v} for v in e['new']], new)
            res['new'] += len(new)
            if new & seen:
                res['not new'] += 1
                if res['not new'] <= 3:
                    print(where, e.get('ev'), 'at', i, 'lists seen', sorted(new & seen)[:4])
        if e.get('ev') == 'subst':
            dom = {json.dumps(b['v'], sort_keys=True) for b in e['s']}
            res['dom'] = dom
        if e.get('ev') == 'restrict':
            # the dropped variables leave the system: none may be used
            # again before a `new` lists it
            dropped = set()
            vars_of([{'v': v} for v in e.get('dropped', [])], dropped)
            seen -= dropped
            res['dom'] = res.get('dom', set()) - dropped
            gone |= dropped
            continue
        if gone:
            own = set()
            vars_of([{'v': v} for v in e.get('new', [])], own)
            if e.get('ev') == 'source':
                used = set()
                deep([y for x, y in e.get('inst', [])], used)
            elif e.get('ev') in ('eqs', 'split'):
                used = set()
                deep([e.get('eqs'), e.get('posed')], used)
            elif e.get('ev') == 'subst':
                # `del` names the variables that leave the domain
                used = set()
                deep([e.get('s'), e.get('add')], used)
            elif e.get('ev') in ('eqSimp', 'eqDisj', 'node'):
                used = set()
                deep([e.get('factor'), e.get('inst'), e.get('id')], used)
            else:
                used = set()
                deep(e, used)
            bad = (used - own) & gone
            if bad:
                res['used after restrict'] = res.get('used after restrict', 0) + 1
                if res['used after restrict'] <= 3:
                    print(where, e.get('ev'), 'at', i, 'uses dropped', sorted(bad)[:4])
            gone -= own
        if e.get('ev') == 'rename':
            # every variable it lists has its image as name from here on;
            # at the end of a step the store's substitution is emptied, so
            # its domain leaves the system
            gone = res.pop('dom', set()) if end_of_step else set()
            for x, y in e['map']:
                seen.discard(json.dumps(x, sort_keys=True))
            for x, y in e['map']:
                if json.dumps(x, sort_keys=True) not in gone:
                    seen.add(json.dumps(y, sort_keys=True))
            continue
        if e.get('ev') == 'source':
            # the application works on the refined case, whose variables are
            # renamed away from the goal's (not the system's); `inst` renames
            # them to new variables of the system
            goal = set()
            deep(e['goal'], goal)
            check(e['app'], goal, where + '/app', res, False)
            # every image is a variable of the system from here on (the
            # goal's are already); `new` lists those that were not
            images = set()
            deep([y for x, y in e['inst']], images)
            if 'new' not in e:
                res['new'] += len(images - seen)
            seen |= images
            continue
        here = set()
        if e.get('ev') in ('eqs', 'split'):
            # `chosen` and `subst` name the variables as the eqSimp events
            # after the event leave them; `unifiers` and `substs` have local
            # variables
            deep([e.get('eqs'), e.get('posed')], here)
        elif e.get('ev') in ('eqSimp', 'eqDisj', 'node'):
            # local variables of the disjunctions
            deep([e.get('factor'), e.get('new'), e.get('inst'), e.get('id')], here)
        else:
            deep(e, here)
        seen |= here


def deep(x, out):
    if isinstance(x, dict):
        if 'v' in x and len(x) == 1:
            vars_of(x, out)
        elif set(x) >= {'i', 'n', 's'}:
            out.add(json.dumps(x, sort_keys=True))
        else:
            for v in x.values():
                deep(v, out)
    elif isinstance(x, list):
        for v in x:
            deep(v, out)


def walk(node, seen, where, res):
    check(node['log'], seen, where, res)
    for j, c in enumerate(node.get('cases', [])):
        walk(c['proof'], set(seen), '%s/%d' % (where, j), res)


def check_file(d, where):
    """The counts of one certificate (and prints the first problems)."""
    res = {'eqs': 0, 'unlisted': 0, 'new': 0, 'not new': 0, 'missing new': 0, 'used after restrict': 0}
    walk(d['proof'], set(), where, res)
    res.pop('dom', None)
    # the derivations of the sources: each case's log, from the source's goal
    for s in d.get('sources', []):
        for c in s['cases']:
            seen = set()
            deep(s['goal'], seen)
            check(c['log'], seen, '%s/src%d/case%d' % (where, s['id'], c['id']), res)
            res.pop('dom', None)
    return res


def main():
    tot = {'eqs': 0, 'unlisted': 0, 'new': 0, 'not new': 0, 'missing new': 0, 'used after restrict': 0}
    for p in sys.argv[1:]:
        d = json.load(open(p))
        if 'proof' not in d:
            continue
        res = check_file(d, p)
        for k in tot:
            tot[k] += res[k]
    print('proof paths:', tot)
    return 1 if tot['unlisted'] or tot['not new'] or tot['missing new'] or tot['used after restrict'] else 0


if __name__ == '__main__':
    sys.exit(main())
