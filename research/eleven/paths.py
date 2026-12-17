"""Independent arithmetic checks for Sparse.lean.

Use ordinary lists of counts. There are no packed bit vectors, no path
enumeration and no dependence on Lean output. Python 3.10 or later.
"""

from functools import reduce
from math import isqrt
from operator import or_

UNIT = 2**14
LOW = 394 * UNIT // 1000
HIGH = 2 * UNIT // 5
SUPPLY = 2**104 * 3**61

# Maximum exponent handled, powers removed, steps and log2 cost.
LEFT = [
    (10, 0, 0, 0),
    (20, 11, 11, 11),
    (30, 21, 21, 20),
    (41, 31, 31, 29),
    (52, 42, 42, 39),
]
RIGHT = [
    (17, 0, 0, 0),
    (31, 17, 11, 11),
    (45, 31, 20, 19),
    (60, 45, 29, 27),
    (74, 60, 38, 36),
    (84, 68, 43, 40),
]


def require(condition, *args):
    if not condition:
        raise ArithmeticError(args)


def periods(q, length):
    result = []
    for i in range(length + 1):
        p = 3**i
        while 256 * p < 251 * UNIT * q:
            p *= 2
        require(p // q + i + 4 < 2**16, q, i, p)
        if i:
            g = p // 3
            require(p == 3 * g and result[-1] in (2 * g, 4 * g), q, i, g)
        result.append(p)
    return result


def cutoff(q, m, i):
    """Use the actual sum of divisors of 2m."""
    twos = 2 * m // 3**i
    require(twos * 3**i == 2 * m and twos > 0 and twos & (twos - 1) == 0, m, i)
    sigma = (2 * twos - 1) * sum(3**j for j in range(i + 1))
    need = 18 * (HIGH * q) ** 2 - m * sigma // 2
    cut = 0 if need <= 0 else isqrt(need // 18) + 2
    require(cut * (18 * cut - 7) >= need, q, m, i)
    return cut


def remove_successes(counts, q, i, p):
    for j in range(6):
        m = p // (1 << j)
        require(m > 0 and p == m * (1 << j) and SUPPLY % m == 0, q, i, j)
        cut = cutoff(q, m, i)
        for start in range(0, p, m):
            edge = start + cut
            # The entire possible interval for the remainder must work.
            first = 0 if edge == 0 else edge // q + 1 + i + 4
            last = (start + min(LOW * q, m)) // q
            if first < last:
                require(last <= len(counts), q, i, j)
                counts[first:last] = [0] * (last - first)


def verify(name, q, length, upper, pad=0):
    p = periods(q, length)
    require(
        0 <= length <= 53 and p[0] <= 32768 * q and 2 * 8**length + pad < 2**161, name
    )
    counts = []
    for i in range(length, -1, -1):
        size = p[i] // q + i + 5
        if i == length:
            counts = [1] * size
        else:
            following = counts
            counts = [0] * size
            g = p[i + 1] // 3
            for step in range(-3, 3):
                offset = -((-step * g) // q)
                for cell in range(max(0, -offset), min(size, len(following) - offset)):
                    counts[cell] += following[cell + offset]
        remove_successes(counts, q, i, p[i])
    folded = reduce(or_, (x + pad for x in counts), pad)
    require(max(counts) + pad <= folded <= upper + pad, name, folded, upper, pad)
    print(f"{name:>10} {length:>4} {max(counts):>17,} {folded:>17,} {upper:>17,}")
    return p[0], p[-1]


def endpoints():
    for side, rows, base, first, last in (
        ("left", LEFT, 3, 0, 52),
        ("right", RIGHT, 2, 1, 84),
    ):
        for maximum, k, n, f in rows:
            q = base**k
            cost = 2**f
            a, b = verify(f"{side}-{k}", q, n, cost)
            require(
                first <= maximum <= last and k <= first - (side == "right"), side, k
            )
            if side == "left":
                require(
                    a & (a - 1) == 0
                    and a <= 2**104
                    and b == UNIT * q
                    and b <= a <= 2 * b,
                    k,
                )
                require(
                    n == k
                    and cost**12 * (3 ** (maximum - k)) ** 5 * UNIT**7 <= 2**80 * a**7,
                    k,
                )
            else:
                require(a == UNIT * q and b == UNIT * 3**n and a <= b, k)
                require(
                    cost**12 * (2 ** (maximum - k) * UNIT) ** 5 * UNIT**7
                    <= 2**155 * a**7,
                    k,
                )
            first = maximum + 1
        require(first == last + 1, side)


def core():
    for r, n, cost, pad in ((84, 53, 2**49, 0), (65, 41, 2**38 - 2**35, 2**35)):
        a, b = verify(f"core-{r}", 2**84, n, cost, pad)
        require(a == UNIT * 2**84 and b == UNIT * 2 ** (84 - r) * 3**n, r)
        require(n <= r and cost**12 <= 2 ** (7 * r), r)
    require(2**19 * 3**41 <= 2**84 <= 3**53)
    require(1001 * (LOW * 3**53) ** 2 <= 1000 * (HIGH * 2**19 * 3**41) ** 2)


def initial_scales():
    scales = []
    for b in range(53):
        z = 2 * 3**b
        while z <= 3**52:
            z *= 2
        scales.append(z)
    scales.sort()
    require(scales[0] == 2**65 * 3**11)
    scales.append(2 * scales[0])
    for x, y in zip(scales, scales[1:]):
        require(1001 * (LOW * y) ** 2 <= 1000 * (HIGH * x) ** 2, x, y)
    return 18 * (LOW * scales[0]) ** 2


def main():
    print(
        f"{'block':>10} {'n':>4} {'max paths':>17} {'OR with padding':>17} {'cost':>17}"
    )
    core()
    endpoints()
    start = initial_scales()
    volume = 5 * 10**19
    require(18 * HIGH**2 <= 3 * UNIT**2 and (2 * UNIT) ** 2 <= 2 * 18 * LOW**2)
    require((32768**2 * 4 // 256) ** 12 * 2 ** (2 * (80 + 155) + 7) <= volume**12)
    require(2000**12 * 1000**7 <= 1999**12 * 1001**7)
    require(2000 * volume == 10**23)
    require((11 * start // 10) ** 5 <= (26 * 10**23) ** 12)
    print("First scale starts at", start)
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    main()
