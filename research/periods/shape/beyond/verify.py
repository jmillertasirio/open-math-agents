"""Rational checks for the discrete continuation of the period-set bounds."""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "range"))
from prices import GROWTH, Price, UNIT, phi, read, up  # noqa: E402


def below(base, exponent, upper):
    """Test base**exponent < upper for positive rationals."""
    exponent = Q(exponent)
    return Q(base) ** exponent.numerator < Q(upper) ** exponent.denominator


def binary(exponent):
    """Upper dyadic enclosure of 2**exponent by integer bisection."""
    exponent = Q(exponent)
    j = exponent.numerator // exponent.denominator
    t = exponent - j
    a = 1 << 24
    b = 2 * a
    while b - a > 1:
        z = (a + b) // 2
        if below(2, t, Q(z, 1 << 24)):
            b = z
        else:
            a = z
    return Q(2) ** (j - 24) * b


def chord(y, j, q):
    assert y**j > 2 * factorial(j) * 2 ** comb(j, 2) * (2 * y) ** q


def heavy():
    # Height Section 3. The rates for the three switch terms are
    # decreasing before rounding u to the next integer.
    assert 2**5 < Q(3, 2) ** 9
    assert 4 < Q(8, 5) ** 3
    assert 2 < Q(3, 2) ** 4
    t = 48
    k, w, u = 2**t, 2 ** (t // 6), 3 * t // 2 + 4
    fresh = w**2 * Q(2, 3) ** u * (1 + Q(3, u - 1))
    switch = (
        3 * k * (Q(2, 3) ** u / w + Q(5, 8) ** u + Q(w**2, 2**u) * (1 + Q(4, u - 1)))
    )
    assert fresh < Q(1, 10) and switch < Q(1, 2)
    assert Q(11, 4) ** 33 < 32**10
    for t in (48, 49):
        u = (3 * t + 1) // 2 + 4
        # Cube to eliminate fractional exponents.
        d = Q(2) ** (3 * (18 - u * t + comb(u, 2)) + 19 * t) * factorial(u) ** 3
        ratio = ((u + 1) * (u + 2) * (u + 3)) ** 3 * Q(2) ** (3 * (u - 3 * t) + 29)
        assert d < Q(1, 2**60) and ratio < Q(1, 8)
        assert (u + 6) ** 3 < 2 * (u + 1) ** 3
    assert Q(4, 2**20) < Q(1, 1000)


def height():
    env = read(HERE.parent / "range" / "envelope.tsv")
    weights = [env[96][2], *env[96][11:16]]
    total = sum(comb(5, j) * 247 ** (5 - j) * c for j, c in enumerate(weights))
    assert total < 2**46
    assert phi(1, 2)[1] < 2 * UNIT and phi(2, 1)[1] < 6 * UNIT
    chord(2**95, 24, 12)
    chord(2**15, 10, 4)
    assert 256**5 * 1000 < 2**47 * 2**96  # Phi(N) >= N.
    assert below(2, -Q(1, 8), Q(936, 1000) * Q(256, 257) ** 5)
    assert 8 * 2**48 * Q(257, 256) ** 5 * Q(2, 3) ** 89 * Q(6, 89) < Q(35, 1000)
    # The finite sum in the Lean recurrence, evaluated at x = 96 with A >= 89.
    assert Q(3, 2) ** 49 > 2**25
    B = 128
    grid = sum(Q(2 * B - j, 3 * B - j) ** 89 for j in range(B))
    assert 8 * 2**48 * Q(257, 256) ** 5 * grid / B < Q(35, 1000)
    assert Q(258, 256) ** 5 * Q(5, 3) < 2
    assert Q(16 * 98, 2**48) + 2 * Q(2, 3) ** 89 < Q(1, 1000)
    assert 1 + 936 + 35 + 1 + 1 < 1000
    heavy()
    print("Fifth moment base", total, "below", 2**46)


def signs():
    # The first integer in each interval is one beyond the previous row.
    with (HERE.parent / "discrete" / "bounds.tsv").open() as f:
        next(f)
        data = [tuple(map(int, z.split())) for z in f]
    assert len(data) == 50
    for i, (n, a, b, *_) in enumerate(data, 11):
        assert n == 1 << i and min(a, b) > 0
        if i >= 32:
            assert min(a, b) >= 1100000
    assert phi(65536, 1)[1] < 160 * phi(131072, 3)[0]
    assert Q(5, 2) * (1 + Q(1, 256)) < 4
    assert below(2, Q(58, 100), Q(3, 2))
    assert Q(58, 100) * Q(97, 100) - Q(1, 8) > Q(4, 10)
    assert below(2, 25 - 54 * Q(58, 100), Q(126, 10000))
    assert Q(131, 2**54) + Q(126, 10000) < Q(13, 1000)
    assert below(2, -Q(4, 10), 1 - Q(13, 60))
    print("Cumulative sign loss below 0.06.")


def moving():
    # Motion per cutoff. These are upper bounds at x=96 and A>=86.
    assert below(2, Q(4, 5), Q(14, 8))
    assert below(2, Q(39, 100), Q(21, 16))
    assert below(2, Q(49, 100), Q(45, 32))
    assert below(2, Q(57, 100), Q(381, 256))
    assert Q(3, 2) ** 1000 < 2**586
    assert below(2, Q(99, 100), 2 - Q(1, 2**33))
    assert Q(98, 100) * Q(57, 100) > Q(1, 8) + Q(586, 3000)
    assert Q(98, 100) * Q(99, 100) > Q(1, 8) + Q(2, 3)
    assert Q(98, 100) * Q(8, 10) > Q(1, 8) + Q(1, 3)
    free = 2**39 * binary(-Q(4, 5) * 86)
    paid = 2**25 * (
        binary(-Q(39, 100) * 86)
        + 9 * binary(-Q(49, 100) * 86)
        + 2 * binary(Q(586, 1000) * 32 - Q(57, 100) * 86)
    )
    last = 2**15 * (1 + Q(2**64, 28)) * binary(-Q(99, 100) * 86)
    result = free + paid + last
    assert result < Q(7, 100)
    return up(result.numerator * UNIT, result.denominator)


class Tail(Price):
    """Use the range argument with uniform prices and five moments."""

    def __init__(self):
        super().__init__(96, None)
        majorants = [2 ** (7 + 8 * j) for j in range(6)]
        # Layout as in the intermediate calculation. Area columns and
        # orders six to eight are deliberately unavailable here.
        self.upper = [None, None, *majorants, None, None, None, *majorants[1:]]
        self.scales = set()

    @cache
    def basic(self, b, p):
        denom = 4 << p
        assert b >= 9 * denom
        self.scales.add((b, p))
        # beta=b/denom, scale ratio <= (8/min(128,beta))^80.
        return up(
            UNIT * b**p * (8 * denom) ** 80, denom**p * min(b, 128 * denom) ** 80
        ), self.upper

    def slope(self, a, b, p):
        assert a >= 1 and 9 * (4 << p) <= b <= 128 * (4 << p)
        return 30

    @cache
    def run(self, a, d, s, p, fixed, j, deep):
        # Decline the option of stopping after this number of switches
        # if we need more than five moments or the scale is too small.
        if s + j - int(deep and fixed) > 5:
            return None
        size = GROWTH[j] if deep else 2 * max(GROWTH[j], d + 1)
        divisor = 1 if fixed or deep else 2
        if 2 * a * size < 9 * (4 << p) * divisor:
            return None
        return super().run(a, d, s, p, fixed, j, deep)

    def moving(self, depth):
        return 3 * moving()

    def five(self, depth):
        return super().five(3)


def proper():
    # n from 2^34 onwards, using the range bound at k = 4*n.
    env = read(HERE.parent / "range" / "envelope.tsv")
    worst = 0
    for level in range(36, 96):
        item = Price(level, env).many(4, 2, 1, fixed=True)
        assert item is not None and 100 * item < 26 * UNIT
        if level >= 42:
            assert item * 25 < UNIT
        worst = max(worst, item)
    top = Tail().many(4, 2, 1, fixed=True)
    assert top is not None and top * 10**7 < UNIT
    with (HERE.parent / "discrete" / "bounds.tsv").open() as f:
        next(f)
        for e, line in enumerate(f, 11):
            if e >= 33:
                assert min(map(int, line.split()[4:])) > 10**6
    print(
        "Proper-border cost through 2^94 at most",
        up(worst * 10**6, UNIT),
        "millionths of Phi(n/2).",
    )
    print("Proper-border cost above 2^94 below one ten-millionth of Phi(n/2).")


def calculation():
    assert below(2, Q(1, 8) * Q(10, 9), Q(9, 8))
    assert 2 ** (89 * 72) > 2 * factorial(72) * 2 ** (comb(72, 2) + 96 * 30)
    tail = Tail()
    data = tail.bounds()
    assert min(data.values()) > 0 and 2 * data["total"] == sum(data.values())
    assert data["total"] - data["moving"] < UNIT // 500
    assert data["total"] * 1000 < 212 * UNIT
    print("Checked", len(tail.scales), "dilations and integration depths.")
    return "term\tupper_millionths\n" + "".join(
        f"{name}\t{up(cost * 10**6, UNIT)}\n" for name, cost in data.items()
    )


if __name__ == "__main__":
    assert __debug__
    height()
    signs()
    proper()
    text = calculation()
    print(text, end="")
    assert (HERE / "costs.tsv").read_text() == text
