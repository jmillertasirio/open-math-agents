"""Independent multiplier, residue and boundary checks for construct.py."""

import unittest
from itertools import chain, repeat
from math import gcd
from random import Random

from construct import (
    Product,
    Split,
    close_seed,
    construct,
    original,
    refined,
    slope,
    small_slope,
)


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
        self.assertLessEqual(abs(x - z) ** 18, 144**18 * z**17)
        self.assertEqual(split.verify(z), (x, y))
        if split.method in {"progression", "quadratic", "shared"}:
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

    def test_fractions(self):
        rnd = Random(758)
        seen = set()
        for Q in (1, 2, 4, 8, 16, 64, 128, 1024, 2**92):
            for L in (Q, Q * 4032, (2**17 + 1) * Q**4):
                for c in [
                    0,
                    1,
                    -1,
                    L - 1,
                    L,
                    L + 1,
                    L // 2,
                    *[rnd.randrange(-10 * L, 10 * L) for _ in range(80)],
                ]:
                    s, q, p, err = slope(c, Q, L)
                    self.assertIn(s, {-1, 1})
                    seen.add((s, q == 1))
                    self.assertEqual(gcd(p, q), 1)
                    self.assertTrue(1 <= q <= Q)
                    self.assertTrue(0 <= err * Q < L)
                    self.assertEqual(s * q * c, L * p + err)
        self.assertEqual(len(seen), 4)
        for args in [(1, 3, 8), (1, 0, 16), (0, 1, 0)]:
            with self.assertRaises(ValueError):
                small_slope(*args)

    def test_close_seed(self):
        for t in range(10, 1000, 3):
            for h in [0, 1 if t > 10 else 0, t // 2 if t >= 20 else 0, t - 10]:
                W, g = 2**t, 2**h
                j, r = close_seed(W, g)
                self.assertEqual(r % 2, 1)
                self.assertTrue(1 <= r <= 4 * 3**j)
                A = 3**j * r * g
                self.assertLessEqual(W, A)
                self.assertLessEqual(15 * A, 16 * W)

    def test_switch(self):
        # Exercise the cutoff in W/g and both sides of each change of modulus.
        seen = set()
        for b in [*range(51, 91), 130, 269, 575, 1254]:
            t = (b + 2) // 3
            S = t + (b - 2 * t + 1) // 2
            for k in [1, 2, 3]:
                base = 1 << (2 * b + k)
                for h in [0, 1, S - 11, S - 10, S - 9, S - 1, S, S + 1, 2 * b - 1]:
                    for sign in [-1, 1]:
                        z = base + sign * (1 << h)
                        a = refined(z)
                        seen.add(a.method)
                        x, y = a.verify(z)
                        self.assertEqual(
                            (self.expand(a.first), self.expand(a.second)), (x, y)
                        )
                        if a.method == "progression":
                            u = (z.bit_length() - 2) // 2
                            t = (u + 2) // 3
                            P = 1 << ((u - 2 * t + 1) // 2)
                            W = (1 << t) * P
                            extra, R, T = a.first.rest
                            odd = 3**a.first.threes * extra
                            self.assertLessEqual(9 * W, 8 * R)
                            self.assertLessEqual(R, 4 * W)
                            self.assertEqual(
                                odd * R * T % (1 << u), (z >> h) % (1 << u)
                            )
                        other = original(z)
                        old_x, _ = other.values(z)
                        x_best, _ = construct(z).verify(z)
                        self.assertEqual(
                            abs(x_best - z), min(abs(old_x - z), abs(x - z))
                        )
        self.assertEqual(seen, {"basic", "shared", "progression"})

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
        self.assertEqual(methods, {"basic", "shared", "progression"})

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
        self.assertEqual(self.check(z), "progression")
        old = original(z)
        self.assertEqual(old.method, "quadratic")
        u, _ = old.values(z)
        self.assertLess(abs(u - z) * 10**40, z)
        x, y = construct(z).verify(z)
        self.assertLess(abs(x - y) * 10**56, 2 * z)


if __name__ == "__main__":
    unittest.main()
