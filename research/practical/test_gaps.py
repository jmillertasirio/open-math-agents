"""Test the two constructions and provide small, directly enumerable examples."""

import unittest

from gaps import examples, parameters


def ruled_out(n, limit):
    """Find a missing subset sum in the divisors of n without assuming a modulus."""
    covered = 0
    for d in range(1, limit + 1):
        if d > covered + 1:
            break
        if n % d == 0:
            covered += d
    return covered + 1 <= min(limit, n)


def tiny_table(size):
    # Process all divisors in increasing order. Once a gap appears, subsequent
    # divisors exceed the first missing sum and can never fill it.
    cover = [0] * (size + 1)
    for d in range(1, size + 1):
        for n in range(d, size + 1, d):
            if cover[n] + 1 >= d:
                cover[n] += d
    return [n > 0 and total >= n for n, total in enumerate(cover)]


def closest(table, n):
    return next(i for i in range(n + 1, 2 * n + 2) if table[i] and table[2 * n + 2 - i])


class TestGaps(unittest.TestCase):
    def test_small_examples(self):
        good = tiny_table(68000)
        for n, q, x, v in [
            (18440, 18450, 18450, 18774),
            (33470, 33480, 16740, 16952),
            (33974, 33984, 16992, 17298),
            (33128, 33138, 33138, 33536),
        ]:
            self.assertTrue(18000 < n <= 36000)
            self.assertEqual(closest(good, n), q)
            self.assertEqual(q - n, 10)
            self.assertEqual(q if q % 4 else q // 2, x)
            self.assertEqual(closest(good, x), v)
            self.assertGreater(v - x, 200)

    def test_each_smaller_candidate(self):
        for k, H in [(2, 0), (2, 7), (2, 10), (2, 32), (3, 13), (3, 100)]:
            step, _, minimum = parameters(k, H)
            radius = step + H
            limit = radius * radius.bit_length() + 1
            n0, pairs = examples(k, H)
            self.assertEqual(n0, minimum)
            for ex in pairs:
                n, q, x = ex.check(k, H, n0)
                self.assertEqual(q - n, 3**k + 1)
                for i in range(n + 1, q):
                    self.assertTrue(ruled_out(i, limit))
                for i in range(x + 1, x + H + 1):
                    j = 2 * x + 2 - i
                    candidate = i if i % 3 else j
                    self.assertTrue(ruled_out(candidate, limit))

    def test_varied_scales(self):
        for k, H in [(2, 50), (3, 30), (4, 10)]:
            step, c, minimum = parameters(k, H)
            for n0 in [
                minimum + 1,
                minimum * 2,
                minimum * 13,
                (step * c * 2 ** (c.bit_length() + 40)) ** 2,
                (step * 3 ** (2 * c.bit_length() + 40)) ** 2,
            ]:
                bound, pairs = examples(k, H, n0)
                self.assertEqual(bound, n0)
                self.assertEqual(len(pairs), 2)
                for ex in pairs:
                    ex.check(k, H, n0)

    def test_bad_inputs(self):
        for args in [(1, 20), (2, -1), (3, 0, 128)]:
            with self.assertRaises(ValueError):
                examples(*args)


if __name__ == "__main__":
    unittest.main()
