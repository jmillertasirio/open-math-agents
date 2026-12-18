"""Check the three families against direct factor counts up to a sample limit."""

from math import isqrt


def count(limit):
    # Count distinct prime factors >= 5 by sieving. Mark 2 and 3 in the
    # composite table without incrementing counts for their multiples.
    composite = bytearray(limit)
    hits = bytearray(limit)
    for p in range(2, limit):
        if composite[p]:
            continue
        for m in range(2 * p, limit, p):
            composite[m] = 1
        if p >= 5:
            for m in range(p, limit, p):
                hits[m] += 1
    candidates = [s for s in range(4, limit) if s % 12 not in (0, 4)]
    covered = 0
    for s in candidates:
        use_three = s % 4 != 0 and (s - 2) % 3 == 0
        found = hits[s - 2] + int(use_three) >= 2
        if found != check(s):
            raise AssertionError(s)
        covered += found
    return len(candidates), covered


def check(s):
    # Independent trial division for each side count.
    if s % 12 in (0, 4):
        return False
    b = s - 2
    odd_factors = set()
    for p in range(2, isqrt(b) + 1):
        while b % p == 0:
            if p != 2:
                odd_factors.add(p)
            b //= p
    if b > 2:
        odd_factors.add(b)
    return len(odd_factors) >= (3 if s % 12 == 8 else 2)


if __name__ == "__main__":
    for limit in (100, 1000, 10000, 100000, 1000000):
        total, covered = count(limit)
        print(limit, total, covered)
