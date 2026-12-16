"""Independent integer interval computation for the 99 smooth periods.

Uses closed intervals of possible residues. No discretisation or bit masks.
The Lean proofs do not read this program or its output.
"""

from itertools import product

UNIT = 2**168
PERIODS = [(3**i) << (169 - (3**i).bit_length()) for i in range(99)]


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


def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    left = walk(range(99))
    right = walk(reversed(range(99)))
    caps = []
    for i in range(52, 65):
        possible = overlap(left[i], right[i])
        h = possible[-1][1]
        assert 20 * h < UNIT
        caps.append(h)
    for i in range(52, 64):
        g = PERIODS[i + 1] // 3
        assert 20 * g > UNIT
    print("Largest central residue bound", max(caps))
    print(
        "As a fraction of 2^168 it is at most",
        f"{(10**9 * max(caps) + UNIT - 1) // UNIT}/1000000000",
    )
    # Exact coverage of the interval for 20*K/D in the proof of twelve.
    scales = sorted(
        2**a * 3**b
        for a, b in product(range(23), range(12))
        if 14 * (2**a * 3**b) >= 20 * 2**20 and 13 * (2**a * 3**b) <= 20 * 2**21
    )
    top = 20 * 2**20
    for s in scales:
        assert 13 * s <= top
        top = 14 * s
    assert top >= 20 * 2**21
    print("Checked all central positions and", len(scales), "scale intervals.")


if __name__ == "__main__":
    audit()
