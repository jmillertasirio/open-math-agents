"""Independent integer interval computation for the 94 smooth periods.

Uses closed intervals of possible residues. No discretisation or bit masks.
The two exchanges are verified with rational intervals for logarithms.
The Lean proofs use no input from this program.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import re

UNIT = 109 * 2**146
PERIODS = [(3**i) << ((UNIT - 1) // (3**i)).bit_length() for i in range(94)]


def merge(intervals):
    ans = []
    for start, r in sorted(intervals):
        if r < start:
            continue
        if ans and ans[-1][1] + 1 >= start:
            ans[-1] = (ans[-1][0], max(ans[-1][1], r))
        else:
            ans.append((start, r))
    return ans


def overlap(A, B):
    return merge(
        (max(a, c), min(b, d)) for a, b in A for c, d in B if a <= d and c <= b
    )


def allow(p):
    # A closed version of each one-sided cap, as in Screened.
    ok = [(0, p - 13 * UNIT // 20)]
    for j in range(1, 6):
        t, r = divmod(p, 2**j)
        assert r == 0
        w = 7 * t * t // (20 * UNIT)
        assert 0 < w < t
        ok = overlap(ok, [(k * t, (k + 1) * t - w) for k in range(2**j)])
    return ok


def walk(order):
    states = {}
    prior = None
    for i in order:
        p = PERIODS[i]
        assert (
            UNIT <= p < 2 * UNIT
            and p % 64 == 0
            and p % 3**i == 0
            and p // 3**i == 1 << ((p // 3**i).bit_length() - 1)
        )
        ok = allow(p)
        if prior is not None:
            g = PERIODS[max(prior, i)] // 3
            q = PERIODS[prior]
            assert g > 0 and p % g == 0 and q % g == 0
            # Adjacent residues agree modulo g. Retain an interval whenever
            # one of the possible translations meets this site's local caps.
            reachable = merge(
                (a + d * g, b + d * g)
                for a, b in states[prior]
                for d in range(1 - q // g, p // g)
            )
            ok = overlap(ok, reachable)
        assert ok and ok[0][0] == 0
        states[i] = ok
        prior = i
    return states


def periods():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    left = walk(range(94))
    right = walk(reversed(range(94)))
    caps = []
    for i in range(50, 63):
        possible = overlap(left[i], right[i])
        h = possible[-1][1]
        assert 20 * h < UNIT
        caps.append(h)
    for i in range(50, 62):
        g = PERIODS[i + 1] // 3
        assert 20 * g > UNIT
    print("Largest central residue bound", max(caps))
    print(
        "As a fraction of Q it is at most",
        f"{(10**9 * max(caps) + UNIT - 1) // UNIT}/1000000000",
    )
    # Exact coverage of the interval for 20*K/D in the proof of twelve.
    scales = sorted(
        2**a * 3**b
        for a, b in product(range(19), range(12))
        if 14 * (2**a * 3**b) >= 20 * 2**16 and 13 * (2**a * 3**b) <= 20 * 2**17
    )
    top = 20 * 2**16
    for s in scales:
        assert 13 * s <= top
        top = 14 * s
    assert top >= 20 * 2**17
    print("Checked all central positions and", len(scales), "scale intervals.")


def arithmetic():
    # Scale, availability of enough layers, and the joint divisibility bound.
    assert UNIT * 2**22 <= 2**79 * 3**61
    assert UNIT <= 2**153
    assert 20 * 400 * (109 * 2**133) <= UNIT
    c0 = 2 * 3**65 * 3 * 2**79
    assert c0 <= 2**185
    assert 33 * 18 * c0 <= 32 * 2**189
    assert 32 * 2**189 == 2**194
    assert 50 * 4 <= 49 * 8
    sigma = sum(x for x in range(1, 5185) if 5184 % x == 0)
    assert (sigma, 2**6 * 3**4) == (15367, 5184)
    assert 147 * 5184 <= 50 * sigma
    print("Arithmetic at both ends of the stable range passed.")


def log_bounds(v, count=240):
    """Enclose log((v+1)/(v-1)) by integrating a geometric series."""
    assert v > 1
    lo = sum(Fraction(2, j * v**j) for j in range(1, 2 * count, 2))
    j = 2 * count + 1
    rem = Fraction(2 * v * v, j * v**j * (v * v - 1))
    return lo, lo + rem


def exchanges():
    lean = Path(__file__).with_name("Reduction.lean").read_text()

    def number(name):
        text = re.findall(r"let " + name + r" : ℕ := (\d+)\n", lean)
        assert len(text) == 1
        return int(text[0])

    u, v, r, s = map(number, ("leftTwo", "leftThree", "rightTwo", "rightThree"))
    assert all(0 < t < 2**208 for t in [u, v, r, s])
    for name, x in [("u", u), ("s", s)]:
        assert lean.count(f"let {name} : ℕ := {x}\n") == 2
    a, b = log_bounds(3)  # ln 2
    c, d = log_bounds(2)  # ln 3
    e, f = log_bounds(9)  # ln(5/4)
    C = 8 * 2**189
    # log(1+1/C) is at least 1/(C+1).
    assert 0 < v * c - u * b <= v * d - u * a < Fraction(1, C + 1)
    assert 0 < r * a - s * d <= r * b - s * c < Fraction(1, C + 1)
    print("Both exchanges verified using rational logarithm bounds.")
    # For M = 2**(269+u) * 3**(65+s), U(M) = 6 M^2 (1-5/(6M)).
    # Since M>2**269, the contribution of the last factor to log U(M)
    # lies between -2**(-260) and 0, via 0<=-log(1-y)<=y/(1-y).
    x, y = 2 * (269 + u) + 1, 2 * (65 + s) + 1
    lo = (x * a + y * c - Fraction(1, 2**260)) / (3 * b + f)
    hi = (x * b + y * d) / (3 * a + e)
    assert 0 < lo <= hi and int(lo) == int(hi)
    print("Decimal digits in the explicit cutoff", 1 + int(lo))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    periods()
    arithmetic()
    exchanges()
