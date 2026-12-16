"""Independent multiplier, residue and boundary checks for construct.py."""

import unittest
from itertools import chain, repeat
from random import Random

from construct import Product, Split, construct, small_slope


class TestConstruction(unittest.TestCase):
    def expand(self, p):
        value = 1
        for factor in chain(repeat(2, p.twos), repeat(3, p.threes), p.rest):
            self.assertTrue(1 <= factor <= 2 * value)
            value *= factor
        return value

    def check(self, z):
        split = construct(z)
        x = self.expand(split.first)
        y = self.expand(split.second)
        self.assertEqual(x + y, 2 * z)
        self.assertLessEqual(abs(y - z) ** 24, 44544**24 * z**23)
        self.assertEqual(split.verify(z), (x, y))
        if split.method in {"quadratic", "shared"}:
            self.assertGreaterEqual(x, z)
        return split.method

    def test_inputs(self):
        for z in [-1, 0]:
            with self.assertRaises(ValueError):
                construct(z)
        for p in [
            Product(-1),
            Product(0, 1),
            Product(1, -1),
            Product(2, 0, (0,)),
            Product(2, 0, (9,)),
        ]:
            with self.assertRaises(ValueError):
                p.checked_value()
        with self.assertRaises(ValueError):
            Split("bad", Product(1), Product(2)).verify(4)
        with self.assertRaises(ValueError):
            Split("wide", Product(1), Product(840)).verify(2**839 + 1)

    def test_small(self):
        for z in range(1, 20001):
            self.check(z)

    def test_slope(self):
        rnd = Random(0x198472)
        for k in range(1, 101):
            K = 2**k
            B = K**12
            L = K**11
            for c in [
                0,
                1,
                -1,
                L - 1,
                L,
                L + 1,
                B,
                B // 2,
                B - 1,
                *[rnd.randrange(-B, B) for _ in range(20)],
            ]:
                d, e = small_slope(c, K, B)
                self.assertTrue(1 <= abs(d) <= K)
                self.assertTrue(0 <= e < L)
                self.assertEqual(c * d % B, e)

    def test_boundaries(self):
        methods = set()
        for k in [
            1,
            2,
            7,
            8,
            9,
            13,
            19,
            23,
            27,
            29,
            30,
            31,
            32,
            33,
            35,
            40,
            60,
            84,
            100,
            150,
        ]:
            for cutoff in [348 << (23 * k), 1 << (24 * k)]:
                for delta in [-1, 0, 1]:
                    methods.add(self.check(cutoff + delta))
            for h in [0, 1, 6 * k - 1, 6 * k, 6 * k + 1, 12 * k, 24 * k - 1]:
                methods.add(self.check(2 ** (24 * k) - 2**h))
        for t in [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 61, 114, 215, 300, 301]:
            bits = t + (t + 1) // 2
            for cutoff in [348 << (6 * t - t // 4), 1 << (6 * t)]:
                for delta in [-1, 0, 1]:
                    methods.add(self.check(cutoff + delta))
            for h in [0, 1, bits - 1, bits, bits + 1]:
                methods.add(self.check(2 ** (6 * t) - 2**h))
        self.assertEqual(methods, {"basic", "shared", "quadratic"})

    def test_random(self):
        rnd = Random(198472)
        for k in range(8, 65):
            for h in [0, 1, 6 * k - 1, 6 * k, 6 * k + 1, rnd.randrange(24 * k - 1)]:
                for _ in range(4):
                    size = 24 * k - h
                    w = rnd.getrandbits(size) | (1 << (size - 1)) | 1
                    self.check(w << h)

    def test_thousand_digits(self):
        z = 10**1000 - 1
        self.assertEqual(self.check(z), "quadratic")
        x, y = construct(z).verify(z)
        self.assertLess(abs(x - y) * 10**38, 2 * z)


if __name__ == "__main__":
    unittest.main()
