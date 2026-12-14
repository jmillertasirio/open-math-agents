"""Boundary and differential checks for the example finder."""

import random
import unittest

from math import isqrt

from binary import root
from witness import last_index, solve, spheres, match


def poly(k, x):
    return ((k - 2) * x * x - (k - 4) * x) // 2


class Examples(unittest.TestCase):
    def check(self, m, n):
        with self.subTest(m=m, n=n):
            answer = solve(m, n)
            self.assertIsNotNone(answer)
            x, y, z, r = answer
            self.assertGreaterEqual(min(x, y, z, r), 0)
            self.assertLessEqual(r, m - 3)
            self.assertEqual(poly(m + 1, x) + poly(m + 2, y) + poly(m + 3, z) + r, n)

    def test_inversion(self):
        for k in (4, 5, 6, 13, 337, 33335, 10**100):
            for x in (0, 1, 2, 3, 100, 10**10, 10**80):
                self.assertEqual(last_index(k - 2, poly(k, x)), x)
                self.assertEqual(last_index(k - 2, poly(k, x + 1) - 1), x)

    def test_small(self):
        for m in range(3, 15):
            for n in range(2048):
                self.check(m, n)

    def test_tables(self):
        for q in range(30000):
            d = 3 if q < 4096 else 334
            self.check(d + 1, q * d)
            self.check(d + 1, q * d + d - 1)
            d = 10**30 + 17
            self.check(d + 1, q * d + q % 101)

    def test_boundary(self):
        for d in (2, 3, 4, 5, 8, 11, 137, 333, 334, 335, 33332, 33333, 33334):
            for n in (10**9 - 1, 10**9):
                self.check(d + 1, n)
            start = d * (4096 if d < 334 else 30000)
            for n in (start - 1, start, start + 1):
                self.check(d + 1, n)

    def test_large(self):
        rng = random.Random(160324)
        for decimals in (5, 6, 9, 20, 50, 100):
            for m in (
                10**decimals,
                10**decimals + 1,
                rng.randrange(10**decimals, 5 * 10**decimals),
            ):
                edge = 100 * m**2 // 49
                for n in (
                    edge - 1,
                    edge,
                    2 * m**2 + 2 * isqrt(m) - 1,
                    2 * m**2,
                    (3 * m**2 + 2 * m - 6) // 2,
                    m**2 - 1,
                    rng.randrange(10**9, edge),
                ):
                    self.check(m, n)

    def test_band(self):
        for d in range(3, 15):
            for n in range(2048):
                triple = spheres(d, n)
                self.assertIsNotNone(triple, (d, n))
                x, y, z = triple
                r = n - poly(d + 2, x) - poly(d + 3, y) - poly(d + 4, z)
                self.assertIn(r, range(d - 1))
        self.assertEqual(match(3, 0, 1, 1, 1), (0, 0, 0))

    def test_roots(self):
        for p in (3, 5, 7, 11, 17, 29, 37, 41, 97, 193, 257, 1009):
            for x in range(1, p):
                y = root(x * x, p)
                self.assertIn(y, (x, p - x))

    def test_binary(self):
        for m in (3, 4, 5, 6, 7, 12, 13, 27, 49, 96, 140, 335):
            for n in (10**9 + 1, 10**21 + 159):
                self.check(m, n)
        self.check(3, 10**100 + 173)
        self.check(4, 10**50 + 1)

    def test_invalid(self):
        for m, n in [(2, 0), (3, -1)]:
            with self.assertRaises(ValueError):
                solve(m, n)


if __name__ == "__main__":
    unittest.main()
