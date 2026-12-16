"""Check individual late meetings in short windows, independently of the big table."""

from argparse import ArgumentParser
from math import isqrt


def primes(limit):
    flags = bytearray(b"\1") * (limit + 1)
    for p in range(2, limit + 1):
        if flags[p]:
            yield p
            for d in range(p * p, limit + 1, p):
                flags[d] = 0


def practical_in(lo, hi):
    """Factor every even integer of a short interval by a segmented sieve."""
    if not 2 <= lo <= hi or lo % 2:
        raise ValueError("expected an even left endpoint of at least two")
    rest = list(range(lo, hi + 1, 2))
    sigma = [1] * len(rest)
    for p in primes(isqrt(hi)):
        first = 0 if p == 2 else (-(lo // 2)) % p
        for i in range(first, len(rest), 1 if p == 2 else p):
            if not sigma[i]:
                continue
            if p > sigma[i] + 1:
                sigma[i] = 0
                continue
            layer = 1
            while rest[i] % p == 0:
                rest[i] //= p
                layer = layer * p + 1
            sigma[i] *= layer
    return {lo + 2 * i for i, s in enumerate(sigma) if s and rest[i] <= s + 1}


def path(x, target, lo, present):
    if x not in present:
        raise ValueError("start is not practical")
    result = [x]
    while x < target:
        for q in range(x + 2, target + 1, 2):
            y = 2 * (x + 1) - q
            if y < lo:
                raise ValueError("local table too short")
            if q in present and y in present:
                result.append(q)
                x = q
                break
        else:
            return None
    return result


def example(n, target, width=20000):
    lo = n - 2 * width
    present = practical_in(lo, target)
    first = path(n, target, lo, present)
    if not first:
        raise ValueError("first path misses the proposed endpoint")
    one = set(first)
    for x in sorted((y for y in present if n - width <= y < n), reverse=True):
        second = path(x, target, lo, present)
        if second and one.intersection(second) == {target}:
            return first, second
    raise ValueError("no second path found")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="print every vertex")
    args = parser.parse_args()
    for n, target in [
        (10**8, 100001370),
        (10**10, 10000007490),
        (10**11, 100000004922),
        (94358147800, 94358147800 + 45376),
    ]:
        a, b = example(n, target)
        print(a[0], b[0], a[-1], len(a) - 1, len(b) - 1, sep="\t")
        if args.show:
            print(*a)
            print(*b)
