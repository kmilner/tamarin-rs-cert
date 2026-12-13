"""Format-7 log tests. Run with python3 tools/cert/test_validate.py."""
import unittest

import validate


class CompactLogs(unittest.TestCase):
    def test_slice_restarts_the_substitution_domain(self):
        table = {
            'vars': [], 'unifiers': [],
            'events': [{'ev': 'subst', 'add': [v]} for v in 'xyz'],
            'entries': [{'ev': [0, 1]}, {'base': 0, 'from': 1, 'n': 1, 'ev': [2]},
                        {'base': 1, 'from': 1, 'n': 1, 'ev': []}],
        }
        errors = []
        logs = validate.resolve_logs(validate.unpack_logs(table), errors, 'test')
        self.assertEqual(errors, [])
        self.assertEqual([[''.join(b['v'] for b in e['s']) for e in log] for log in logs],
                         [['x', 'xy'], ['y', 'yz'], ['z']])

    def test_nested_fields(self):
        x = {'n': 'x', 'i': 0, 's': 'msg'}
        table = {
            'vars': [x], 'unifiers': [[[2], [1]]],
            'events': [{'ev': 'source', 'new': [0], 'inst': [[0, x]], 'app': [
                {'ev': 'eqs', 'unifiers': 0, 'posed': [[1, 2]], 'eqs': 0}]}],
            'entries': [{'ev': [0]}],
        }
        e, = validate.unpack_logs(table)[0]['ev']
        self.assertEqual(e['new'], [x])
        self.assertEqual(e['inst'], [[x, x]])
        self.assertEqual(e['app'][0]['eqs'], [[1, 2]])
        self.assertEqual(e['app'][0]['unifiers'], [[2], [1]])

    def test_only_a_terminal_marker_defers_chain_coverage(self):
        log = [{'ev': 'solveGoal', 'goal': {'ev': 'chain'}}]
        marker = dict(log=log, why='deadChain', phase='precompute')
        self.assertIsNone(validate.dropped_candidate_ok(marker))
        for wrong in [dict(marker, phase='apply'), dict(marker, candidate={}),
                      dict(marker, log=log + [{'ev': 'node'}])]:
            self.assertIsNotNone(validate.dropped_candidate_ok(wrong))
        for why in validate.CHAIN_FILTERS:
            self.assertIsNone(validate.dropped_candidate_ok(dict(marker, why=why)))
            self.assertIsNotNone(validate.dropped_candidate_ok(dict(marker, why=why, witness={})))
        counts = {}
        validate.chain_steps([(log, marker)], {'rule'}, counts, 'test')
        self.assertEqual(counts, {'deferred': 1})
        counts = {}
        validate.chain_steps([(log, None)], {'rule'}, counts, 'test')
        self.assertIn('missing', counts)

    def test_invalid_references_and_headers(self):
        for i in (-1, False, 1, 0.0, [], '0'):
            with self.subTest(index=i), self.assertRaises(ValueError):
                validate.table_ref(['a'], i)
        for field in ('events', 'vars', 'unifiers'):
            table = dict(entries=[], events=[], vars=[], unifiers=[])
            table[field] = [{'ev': 0}]
            with self.subTest(field=field), self.assertRaises(ValueError):
                validate.unpack_logs(table)
        self.assertTrue(validate.current_format({'version': 7}))
        for head in ({'version': 6}, {'version': 7, 'revision': 1}, {'version': 7, 'revision': False}):
            self.assertFalse(validate.current_format(head))


if __name__ == '__main__':
    unittest.main()
