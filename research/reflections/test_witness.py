"""Regression checks for the example finder. Run with python3 -m unittest."""

import unittest
from random import Random
from witness import decompose, enumerate_all, solve, value


class WitnessChecks(unittest.TestCase):
    def check_example(self, n):
        triple = solve(n)
        self.assertIsNotNone(triple, n)
        self.assertGreaterEqual(min(triple), 0)
        self.assertEqual(value(*triple), n)

    def test_all_small(self):
        expected = [set() for _ in range(1001)]
        for i in range(46):
            for j in range(33):
                for k in range(27):
                    n = value(i, j, k)
                    if n <= 1000:
                        expected[n].add((i, j, k))
        for n, witnesses in enumerate(expected):
            got = list(enumerate_all(n))
            self.assertEqual(len(got), len(witnesses))
            self.assertEqual(set(got), witnesses)
            self.assertIn(solve(n), witnesses)

    def test_roots(self):
        for u in range(7, 100000, 6):
            t = decompose(u)
            if t:
                a, b = t
                self.assertEqual(a * a + 3 * b * b, u)

    def test_large(self):
        rng = Random(240088)
        for bits in (40, 64, 96, 128, 256, 512):
            for _ in range(5):
                self.check_example(rng.getrandbits(bits))
        for n in (10**9, 10**9 + 1, 10**18, 10**42 + 240088):
            self.check_example(n)

    def test_bad(self):
        with self.assertRaises(ValueError):
            solve(-1)


if __name__ == "__main__":
    unittest.main()
