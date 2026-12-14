"""First free gap decomposition with an ordered set of prefix positions."""

from collections import Counter
from functools import cache
from itertools import combinations

# With r prescribed positions, the output is a sequence of r+1 coefficient
# vectors. Its first entry describes the output length except for the old
# length, and the other entries describe the prescribed prefix sums.


@cache
def templates(limit, r=0):
    rows = Counter()
    for h in range(r + limit.bit_length()):
        # Test on a tail of h unit gaps. The first free gap P is h+1.
        free = (1,) + (0,) * h
        units = tuple(tuple(int(i == j) for i in range(h + 1)) for j in range(1, h + 1))
        prices = (h + 1, *range(1, h + 1))

        def value(v):
            return sum(i * c for i, c in zip(prices, v, strict=True))

        def add(a, b):
            return tuple(x + y for x, y in zip(a, b, strict=True))

        def visit(prefix):
            total = prefix[-1]
            d = total[0]
            # If k positions end no later than P, the rest use positive
            # prefixes of the old tail, possibly shared with the instructions.
            used = sum(bool(t) for t in total[1:])
            for k in range(max(0, r - h), min(r, len(prefix), r + used - h) + 1):
                for first in combinations(prefix, k):
                    for last in combinations(units, r - k):
                        forms = (total, *first, *(add(total, x) for x in last))
                        if all(any(col) for col in list(zip(*forms, strict=True))[1:]):
                            rows[d, forms] += 1

            if d + prefix[0][0] > limit:
                return
            head = value(prefix[0])
            for v in (*prefix, *(add(total, x) for x in units)):
                if d + v[0] > limit:
                    continue
                gap = value(v)
                if gap == head or gap % head:
                    visit((v, *(add(v, x) for x in prefix)))

        visit((free,))
    return rows


@cache
def expand(a, coeff, lo, hi):
    """Put P=m+y. Return the coefficients of y, m and the marked prefixes."""
    result = Counter()
    for (d, forms), count in templates(hi, len(coeff)).items():
        if d < lo:
            continue
        w, *old = tuple(
            sum(c * v for c, v in zip((a, *coeff), col, strict=True))
            for col in zip(*forms, strict=True)
        )
        if not w or any(v <= 0 for v in old):
            raise ArithmeticError("unused prefix")
        result[w, a + w, tuple(old)] += count
    return tuple((*key, count) for key, count in sorted(result.items()))
