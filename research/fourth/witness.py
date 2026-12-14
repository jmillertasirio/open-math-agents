"""Search for a direct integral certificate at each prime."""

from math import isqrt


def probable_pair(m):
    # Try a modular square root of -1, then use Euclidean remainders.
    if m == 1:
        return (1, 0)
    if m % 4 != 1:
        return None
    if m < 5:
        return None
    for a in (3, 2, 5, 7, 11, 13, 17, 19):
        c = pow(a, (m - 1) // 4, m)
        if c == 0:
            continue
        if c == 1 or c + 1 == m:
            continue
        if (c * c + 1) % m != 0:
            return None
        k = m
        while c * c > m:
            k, c = c, k % c
        t = isqrt(m - c * c)
        return (c, t) if t * t + c * c == m else None
    return None


def pair(m):
    if m < 0:
        return None
    if m == 0:
        return (0, 0)
    x = 1
    y = 0
    for a, b in (
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 1),
        (5, 2),
        (6, 1),
        (5, 4),
        (7, 2),
        (6, 5),
        (8, 3),
        (8, 5),
        (9, 4),
    ):
        d = a * a + b * b
        while m % d == 0:
            m //= d
            x, y = a * x - b * y, b * x + a * y
    for q in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71):
        if m % q == 0:
            while m % (q * q) == 0:
                m //= q * q
                x, y = x * q, y * q
            if m % q == 0:
                return None
    raw = probable_pair(m)
    if not raw:
        return None
    z, w = raw
    r = abs(x * z - y * w)
    s = abs(x * w + y * z)
    return (min(r, s), max(r, s))


def witness(n):
    m = 3 * n**4
    for a in range(1, min(n * 4 // 3, 100) + 1):
        for b in range((a + 1) % 2, isqrt(3 * a * a) + 1, 2):
            if a % 3 == b % 3 == 0:
                continue
            owed = m - a**4 - (3 * a * a - b * b) ** 2
            v = pair(owed)
            if v:
                z, w = v
                if z * z + w * w != owed:
                    raise ArithmeticError((n, a, b, z, w))
                return a, b, z, w
    raise ValueError(n)


def table(n):
    f = [0] * (n + 1)
    for d in range(2, isqrt(n) + 1):
        if f[d]:
            continue
        for m in range(d * d, n + 1, d):
            if not f[m]:
                f[m] = d
    return f


if __name__ == "__main__":
    from sys import argv
    from time import monotonic

    start = monotonic()
    M = int(argv[1])
    f = table(M)
    peak = 0
    cnt = 0
    with open("direct" + str(M) + ".txt", "w") as out:
        for n in range(5, M + 1, 2):
            if f[n]:
                continue
            a, b, z, w = witness(n)
            cnt += 1
            if a > peak or cnt % 10000 == 0:
                peak = max(a, peak)
                print(n, cnt, peak, b, round(monotonic() - start, 2), flush=True)
            print(n, a, b, z, w, file=out)
    print("total", cnt, peak, round(monotonic() - start, 2))
