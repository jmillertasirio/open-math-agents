"""Enumerate the finite part of the proposed A373421 proof.

All intervals in the search have integer endpoints and include both endpoints.
Use --save witnesses.tsv for comparison with the independent C++ implementation.
Run without -O. No third-party packages are needed.
"""

import argparse
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt
from multiprocessing import Pool
from pathlib import Path

from witness import P, check, find

LAST = 799
FIRST = 5
WIDTH = 32
DEPTH = 4


def boundary(n):
    """Least nonnegative k with P(k) >= n."""
    return 0 if n <= 0 else (1 + isqrt(24 * (n - 1) + 1)) // 6 + 1


def capacity(m, t):
    """m (sigma(m) + 1) for m an even power-of-two multiple of t=3^b."""
    return m * ((2 * (m // t) - 1) * ((3 * t - 1) // 2) + 1)


def divisors(top):
    """Smallest m=2^a*3^b with a>=1 and capacity at least top, for successive b."""
    t = 1
    m = 2
    while capacity(m, t) < top:
        m *= 2
    while True:
        assert m >= 2 * t and capacity(m, t) >= top
        assert m == 2 * t or capacity(m // 2, t) < top
        yield m, t
        if m == 2 * t:
            return
        # Tripling m more than suffices for the next row.
        m *= 3
        t *= 3
        while m >= 4 * t and capacity(m // 2, t) >= top:
            m //= 2


def union(intervals):
    out = []
    for lo, hi in sorted(intervals):
        if hi < lo:
            continue
        if out and lo <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(hi, out[-1][1]))
        else:
            out.append((lo, hi))
    return out


def intersect(left, right):
    i = j = 0
    out = []
    while i < len(left) and j < len(right):
        a, b = left[i]
        c, d = right[j]
        if c <= b and a <= d:
            out.append((max(a, c), min(b, d)))
        if b <= d:
            i += 1
        if d <= b:
            j += 1
    return out


def local_constraints(low, high):
    """Compute permitted remainder intervals separately for each period."""
    top = P(high)
    periods = []
    sets = []
    for m, t in divisors(top):
        p = 2 * m
        periods.append(p)
        assert low < p <= 16 * low and p % 4 == 0
        possible = [(0, p - low - 1)]
        for _ in range(DEPTH):
            m //= 2
            if m < 2 * t:
                break
            cap = capacity(m, t)
            distance = min(low, high - boundary(top - cap))
            assert 0 <= distance <= low and top - P(high - distance) <= cap
            if distance == 0:
                break
            q = 2 * m
            assert p % q == 0
            if distance >= q:
                possible = []
                break
            possible = intersect(
                possible, [(u, u + q - distance - 1) for u in range(0, p, q)]
            )
        sets.append(possible)
    assert periods[-1] == 4 * t
    return sets, periods, t


def shifted(values, p, q):
    """Lift the projection of values modulo gcd(p,q) to the new interval [0,q)."""
    g = gcd(p, q)
    return union(
        (lo + j * g, hi + j * g) for lo, hi in values for j in range(1 - p // g, q // g)
    )


def tighten(sets, periods, t, low, high, sums):
    # The other initial remainder must add up with this one to S - 2K.
    reflected = union(
        (s - 2 * high - b, s - 2 * low - a) for a, b in sets[0] for s in sums
    )
    sets[0] = intersect(sets[0], reflected)
    for i in range(1, len(periods)):
        reach = shifted(sets[i - 1], periods[i - 1], periods[i])
        sets[i] = intersect(sets[i], reach)
        if not sets[i]:
            return False
    # At the last period the two remainders differ by an odd multiple of t.
    neighbors = union(
        (a + j * t, b + j * t) for a, b in sets[-1] for j in (-3, -1, 1, 3)
    )
    sets[-1] = intersect(sets[-1], neighbors)
    if not sets[-1]:
        return False
    for i in reversed(range(len(periods) - 1)):
        reach = shifted(sets[i + 1], periods[i + 1], periods[i])
        sets[i] = intersect(sets[i], reach)
        if not sets[i]:
            return False
    return True


def routes(sets, periods):
    """A triple a,b,s includes every r in [a,b] reached from r-s at the start."""
    links = [(a, b, 0) for a, b in sets[0]]
    for i in range(1, len(periods)):
        g = gcd(periods[i - 1], periods[i])
        left = [a for a, b in sets[i]]
        right = [b for a, b in sets[i]]
        if right[-1] < g and sets[i] == sets[i - 1]:
            continue
        result = []
        for a, b, offset in links:
            # All shifts that bring [a,b] into contact with this level.
            jmin = (left[0] - b + g - 1) // g
            jmax = (right[-1] - a) // g
            for j in range(jmin, jmax + 1):
                delta = j * g
                start = bisect_right(right, a + delta - 1)
                stop = bisect_right(left, b + delta)
                for k in range(start, stop):
                    result.append(
                        (
                            max(a + delta, left[k]),
                            min(b + delta, right[k]),
                            offset + delta,
                        )
                    )
        links = result
    return sorted(links)


def block(low, high):
    """All remaining candidates with K in this closed interval."""
    sets, periods, t = local_constraints(low, high)
    m = periods[0] // 2
    R = pow(3, -1, 2 * m)
    sums = (R, R + 2 * m)
    if not tighten(sets, periods, t, low, high, sums):
        return set()
    links = routes(sets, periods)
    # Row starts are sorted. Prefix maxima skip rows that cannot meet [a+z,b+z].
    first = [i[0] for i in links]
    last = []
    largest = 0
    for a, b, s in links:
        largest = max(b, largest)
        last.append(largest)
    inv = pow(m, -1, t)
    out = set()
    for a, b, d in links:
        for z in (t, 3 * t):
            for j in range(bisect_right(last, a + z - 1), bisect_right(first, b + z)):
                c, f, e = links[j]
                u = max(a, c - z)
                v = min(b, f - z)
                if v < u:
                    continue
                for S in sums:
                    # The last two absolute indices are x and x+z.
                    # The first two are x-d and x+z-e, whose sum is S.
                    x = (S - z + d + e) // 2
                    if x < low + u or x > high + v:
                        continue
                    if x + z >= 4 * t or x - d >= 2 * m or x + z - e >= 2 * m:
                        continue
                    assert (
                        x >= low
                        and x - d >= low
                        and x + z - e >= low
                        and x - d + x + z - e == S
                    )
                    nmin = max(2672, P(max(low, x - v) - 1) + 1)
                    nmax = P(min(high, x - u))
                    # CRT for the target modulo m from the first period and t from the last.
                    base = P(x - d)
                    base += m * ((P(x) - base) * inv % t)
                    n = nmin + (base - nmin) % (m * t)
                    while n <= nmax:
                        assert low <= boundary(n) <= high
                        assert (P(x + z - e) - n) % m == 0 and (P(x + z) - n) % t == 0
                        out.add(n)
                        n += m * t
    return out


def solve(z):
    step = 1 << (z - 5)
    rows = []
    for i in range(WIDTH, 2 * WIDTH):
        for n in sorted(block(i * step, (i + 1) * step - 1)):
            cert = find(n, 257)
            if cert is None or not check(n, cert):
                raise ValueError(f"Unresolved input {n}")
            rows.append((n, *cert))
    return z, rows


def run(jobs, save):
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    summary = Counter()
    digest = sha256()
    group_count = LAST - FIRST + 1
    previous = 0
    length = 0
    # Run the most expensive groups first, then serialize in increasing order.
    results = {}
    with Pool(jobs) as workers:
        for j, (z, rows) in enumerate(
            workers.imap_unordered(solve, range(LAST, FIRST - 1, -1)), 1
        ):
            assert z not in results
            results[z] = rows
            if j % 50 == 0:
                print(f"Computed {j} of {group_count} groups", flush=True)
    assert len(results) == group_count
    for z in range(FIRST, LAST + 1):
        for n, a, b, c, r, k in results[z]:
            assert n > previous and n > 2671 and (1 << z) <= boundary(n) < (2 << z)
            previous = n
            summary[c] += 1
            length += 1
            digest.update(f"{n}\n".encode())
            if save:
                print(n, a, b, c, r, k, sep="\t", file=save)
    print(group_count, "groups,", length, "candidates verified")
    print("Multipliers", sorted(summary.items()))
    print("SHA256 of candidate list", digest.hexdigest())
    if (
        length != 62247
        or digest.hexdigest()
        != "15114daa93ade48552e569c8a90834a4e622a48ca737a7a8a39c37030c49a0db"
    ):
        raise ValueError("Results changed, please review the calculation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument(
        "--save", type=Path, help="write the witness table to a new file"
    )
    args = parser.parse_args()
    if args.save:
        with args.save.open("x", encoding="ascii", newline="\n") as output:
            run(args.jobs, output)
    else:
        run(args.jobs, None)
