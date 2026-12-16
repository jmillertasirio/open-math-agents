"""Independent checks of the terminal separation and the explicit cutoff.

Use exact closed integer intervals. No bit masks, Lean, or logarithms are used.
"""

from math import gcd

from residues import merge, overlap

Q = 2**200
T = 3**126


def cap(a, p):
    """Lower bound for sigma(m)/(6m) times p squared, rounded down."""
    return (2**a - 1) * 121 * p**2 // (243 * 2**a)


def final_states(bucket):
    low = bucket * (Q // 8)
    high = low + Q // 8
    last = 1 << (low.bit_length() - 1)
    states = [(0, high // 665)]
    assert last <= low < high < last * 665
    for i in range(1, 127):
        a = 2
        p = 4 * 3**i
        while cap(a, p) < high**2:
            a += 1
            p *= 2
        assert p <= 8 * low
        g = gcd(last, p)
        assert g == p // 3 and last <= 4 * g
        states = merge(
            (max(0, x + j * g), min(p - low, y + j * g))
            for x, y in states
            for j in range(1 - last // g, p // g)
        )
        for j in range(1, min(a - 2, 4) + 1):
            t = p // (1 << j)
            d = min(low, cap(a - j, t) // (2 * high))
            assert 0 < d < t
            states = overlap(states, [(z, z + t - d) for z in range(0, p, t)])
        assert states and states[0][0] == 0
        last = p
    assert last % (2 * T) == 0 and last <= 8 * T
    return states


def distance(A, B):
    """Distance between two nonempty finite unions of closed intervals."""
    return min(max(0, x - v, u - y) for x, y in A for u, v in B)


def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gaps = []
    for k in range(8, 24):
        states = final_states(k)
        for j in [1, 3, 5, 7]:
            shifted = [(x + j * T, y + j * T) for x, y in states]
            gaps.append(distance(states, shifted))
    assert min(gaps) > 0
    print(f"All {len(gaps)} separation checks passed.")
    print(
        "The smallest gap, in units of 2^200, exceeds",
        f"{(min(gaps) * 10**10 - 1) // Q}/10000000000",
    )
    for lower, upper in [(2**1054, 3**665), (3**10281, 2**16295)]:
        assert lower < upper and 2720 * upper <= 2721 * lower
    assert 50 * 665 * 4 <= 49 * 2720
    bound = 665 * 2**1255 * 3**10348
    cutoff = bound * (3 * bound - 1) // 2
    assert 10**10635 < cutoff < 10**10636
    print("Both power exchanges passed. The exact cutoff has 10,636 digits.")


if __name__ == "__main__":
    audit()
