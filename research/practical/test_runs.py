"""Check the infinite family and compare small instances with all divisors."""

import unittest
from dataclasses import replace
from math import factorial

from construct import Product
from runs import build, check_minimum, exclude_next, missing, state_residue
from test_gaps import closest, tiny_table


class TestRuns(unittest.TestCase):
    def test_formula(self):
        for k in range(7):
            n, p, q = build(k).verify()
            t = 9 ** (35 * 3**k)
            self.assertEqual(p, (t + 1) * (17 * t - 12))
            self.assertEqual(n % 24, 12)
            self.assertEqual((p - n, q - p), (6, 12))
            self.assertEqual(t % 9240, 4929 if k else 3609)
            self.assertEqual(p % 4, 2)
            self.assertEqual(q % 4, 2)
            self.assertEqual([d for d in range(1, 9) if (p + 2) % d == 0], [1, 2, 4])

    def test_small(self):
        # Enumerate all small triples with the same hypotheses independently.
        table = tiny_table(200000)
        starts = []
        for p in range(42, 199980, 24):
            if (
                all(table[x] for x in [p - 10, p, p + 12])
                and (p + 2) % 5
                and (p + 2) % 7
            ):
                starts.append(p - 6)
                self.assertEqual(closest(table, p - 6), p)
                self.assertEqual(closest(table, p), p + 12)
                check_minimum(p - 6, p, p - 10)
                check_minimum(p, p + 12, p - 10)
        self.assertEqual(len(starts), 173)
        self.assertEqual(starts[:3], [36, 60, 324])
        for x in range(1, 10001):
            if missing(x):
                self.assertFalse(table[x])

    def test_residues(self):
        for k in range(5):
            _, _, last = build(k).verify()
            for i in range(1, 500):
                self.assertEqual(state_residue(k, i), last % i)
        # Check an entire small period independently of the collision search.
        R = 63
        for i in range(1, R + 1):
            self.assertEqual(state_residue(R, i), state_residue(R + factorial(R), i))

    def test_gap(self):
        hits = exclude_next(24970, 12961, 1586)
        self.assertTrue(all(hits[:1585]))
        self.assertEqual(max(map(abs, hits)), 12961)
        # The next candidate is undecided by this cutoff.
        self.assertEqual(hits[1585], 0)
        self.assertTrue(all(exclude_next(8269, 7689, 1297)))

    def test_rejections(self):
        for args in [(0, 1, 1), (1, 1, 0), (5, 4, 5)]:
            with self.assertRaises(ValueError):
                exclude_next(*args)
        with self.assertRaises(ValueError):
            build(-1)
        good = build(1)
        for product in [Product(1), Product(1, 0, (5,))]:
            with self.assertRaises(ValueError):
                replace(good, low=product).verify()
        with self.assertRaises(ValueError):
            replace(good, second=good.first).verify()
        # 24+12 is a split of 36, but 18+18 is closer.
        with self.assertRaises(ValueError):
            check_minimum(17, 24, 12)


if __name__ == "__main__":
    unittest.main()
