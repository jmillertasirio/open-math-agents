"""Cross-check the arithmetic in witness.py against direct computations."""

from itertools import combinations, product
from math import gcd, prod
from random import Random
import unittest
from unittest.mock import patch

import witness as w


class WitnessTests(unittest.TestCase):
    def check(self, n, exhaustive=False):
        result = w.search(n, exhaustive)
        self.assertIsNotNone(result, n)
        x, y, z = result
        self.assertGreaterEqual(min(y, z), 0)
        self.assertEqual(
            n, sum((k - 2) * (t * (t - 1) // 2) + t for k, t in zip((7, 6, 7), result))
        )
        a, b, c = 3 - 10 * x, 3 - 10 * z, 1 - 4 * y
        self.assertEqual(gcd(a, b, c), 1)
        self.assertEqual(a * a + b * b + 5 * c * c, 40 * n + 23)

    def test_initial(self):
        for n in range(16385):
            self.check(n)

    def test_large(self):
        self.assertEqual(w.condition(10**100 + 1), "split")
        self.assertEqual(w.condition(10**100 + 3), "ramified")
        for k in (16, 32, 64, 100):
            for j in (0, 1, 2, 3):
                self.check(10**k + j)
        rng = Random(255916)
        for i in range(1, 100):
            self.check(rng.randrange(10**i))

    def test_fallback(self):
        with patch.object(w, "two_squares", return_value=None):
            self.assertIsNone(w.search(100_001))
            for n in (0, 1, 95, 43861, 100_000, 100_001, 1_000_000):
                self.check(n, True)

    def test_rejection(self):
        with self.assertRaises(ValueError):
            w.search(-1)
        self.assertFalse(w.valid(w.seven(-1), 0, 0, -1))
        self.assertFalse(w.valid(3, 0, -1, 0))
        self.assertFalse(w.valid(1, 0, 0, 0))
        self.assertFalse(w.valid(1, 0, 1, 0))  # gcd(3,3,3) = 3

    def test_criteria(self):
        for p in w.PRIMES:
            for n in range(2 * p):
                expected = any((t * t + 5 * (40 * n + 23)) % p == 0 for t in range(1, p))
                self.assertEqual(w.hit(p, n), expected)
        pairs = [*combinations(w.PRIMES[:5], 2), (7, 23)]
        for bits in product((0, 1), repeat=7):
            hits = {p for p, b in zip(w.PRIMES, bits) if b}
            for r in range(9):
                expect = None
                if r in (2, 5, 8) and hits:
                    expect = "split"
                if r in (4, 7) and any(set(pair) <= hits for pair in pairs):
                    expect = "ramified"
                self.assertEqual(w.case(r, bits), expect)

    def test_counts(self):
        counts = w.class_counts()
        self.assertEqual(9 * prod(w.PRIMES), 2_074_763_691)
        self.assertEqual(sum(counts.values()), 2_074_763_691)
        self.assertEqual(counts["split"] + counts["ramified"], 1_038_920_287)
        self.assertEqual(counts["split"], 682_878_777)
        self.assertEqual(counts["ramified"], 356_041_510)


if __name__ == "__main__":
    unittest.main()
