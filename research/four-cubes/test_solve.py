"""Independent small-range and boundary checks for solve.py."""

from itertools import combinations_with_replacement
import unittest

from solve import solve


class FourCubesTests(unittest.TestCase):
    def test_exact_small_heights(self):
        # Brute force every signed choice, with no restriction modulo 3.
        reference = {}
        for xs in combinations_with_replacement(range(-14, 15), 4):
            n = sum(x**3 for x in xs)
            reference[n] = min(reference.get(n, 15), max(map(abs, xs)))
        for n in range(-4 * 14**3, 4 * 14**3 + 1):
            if n % 9 not in (4, 5):
                continue
            result = solve(n, 14)
            if n not in reference:
                self.assertIsNone(result, n)
            else:
                self.assertIsNotNone(result, n)
                self.assertEqual(len(result), 4)
                self.assertEqual(sum(x**3 for x in result), n)
                self.assertEqual(max(map(abs, result)), reference[n], n)

    def test_repeated_bases(self):
        self.assertEqual(solve(4, 1), (1, 1, 1, 1))
        self.assertEqual(solve(-4, 1), (-1, -1, -1, -1))
        self.assertIsNone(solve(4, 0))

    def test_exceptions(self):
        for n in (0, 3, -10, -6):
            with self.assertRaises(ValueError):
                solve(n)
        with self.assertRaises(ValueError):
            solve(5, -1)

    def test_sharp_bounds(self):
        for n, h in ((72190030, 955), (969949102, 1285)):
            for target in (n, -n):
                self.assertIsNone(solve(target, h - 1))
                result = solve(target, h)
                self.assertIsNotNone(result)
                self.assertEqual(sum(x**3 for x in result), target)
                self.assertEqual(max(map(abs, result)), h)


if __name__ == "__main__":
    unittest.main()
