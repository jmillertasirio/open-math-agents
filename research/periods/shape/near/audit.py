"""Separate small integer checks for signed prices and ordered cutoffs."""

import argparse
from collections import Counter, defaultdict
from ctypes import c_longdouble, sizeof
from functools import lru_cache
import importlib.util
from itertools import accumulate, combinations
from math import prod, factorial, gcd
from pathlib import Path
import struct

from plans import delta, odd, designated, inner, free, independent, jobs, compute_rows

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "gap_model", here.parent / "bridge" / "audit.py"
)
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)


def ranks():
    # Uniform spacings in a simplex. At each cut, count assignments
    # using the upper endpoint of each of h equal subintervals.
    tested = 0
    for s in (1, 2, 3):
        for values in combinations(range(1, 12), s):
            nodes = (*reversed(values), 0)
            b = [x - y for x, y in zip(nodes, nodes[1:])]
            den = [prod(y - x for y in nodes if x != y) for x in nodes]
            common = abs(prod(x - y for x, y in combinations(nodes, 2)))
            assert all(common % v == 0 for v in den)
            bins = 96
            cdf = [
                sum(
                    max(0, nodes[0] * j - bins * x) ** s * (common // d)
                    for x, d in zip(nodes, den, strict=True)
                )
                for j in range(bins + 1)
            ]
            assert cdf == sorted(cdf) and cdf[0] == 0 and cdf[-1] == common * bins**s
            for h in (s, s + 1, 6, 10, 17):
                count = [0] * (bins + 1)
                for v in combinations(range(1, h + 1), s):
                    j = (
                        sum(x * y for x, y in zip(b, v, strict=True))
                        * bins
                        // (h * nodes[0])
                    )
                    count[j] += 1
                for j, t in enumerate(accumulate(count)):
                    assert t * cdf[-1] * factorial(s) <= h**s * cdf[min(j + 1, bins)]
                    tested += 1
    print("Ordered cutoff checks", tested, flush=True)


def alternating():
    # Check the alternating free and step-two identities without a floating-point bound.
    M = 100
    a = [0] * (M + 1)
    by = defaultdict(Counter)
    singles = Counter()
    for B, d, _ in model.visits(M):
        m = B[-1]
        a[m] += 1
        by[d][m] += 1
        if 4 * m <= 2 * M:
            for v in B:
                singles[4 * m - v] += model.sign(v)
    for n in range(1, M + 1):
        assert sum(model.sign(i) * by[1][i] for i in range(1, n + 1)) == -(n % 2) * sum(
            a[: n // 2 + 1]
        )
        got = sum(model.sign(i) * by[2][i] for i in range(1, n + 1))
        want = sum(
            y for z, y in singles.items() for j in range(2, n + 1, 2) if z + j <= n
        )
        assert got == want
    print("Alternating identities verified through", M, flush=True)


@lru_cache(None)
def lists(m):
    return tuple(B for B, _, _ in model.visits(m) if B[-1] == m)


@lru_cache(None)
def marks(m, w):
    # Include zero and the full border. Multiply the polynomials directly.
    data = Counter()
    for B in lists(m):
        p = {0: 1}
        for a in w:
            q = Counter()
            for b, value in p.items():
                for v in B:
                    q[b + a * v] += value
            p = q
        data.update(p)
    assert sum(data.values()) == sum(len(B) ** len(w) for B in lists(m))
    return data


def prices(d, w, c, k, sgn, role):
    pulse = [model.pulse(i, d) for i in range(k + 1)]

    def u(j):
        return pulse[j] if j >= 0 else 0

    if role == delta:
        loss = [u(j - 1) - u(j) for j in range(k + 1)]
    elif role == odd:
        loss = [u(j - 6) - u(j) for j in range(k + 1)]
    else:
        loss = [-model.K(j, d) for j in range(k + 1)]
    if role in (inner, designated, free):
        # Carry out the extra positive sum explicitly.
        loss = [
            sum(loss[i] for i in range(j - c // 2, -1, -c // 2)) for j in range(k + 1)
        ]
    at = Counter()
    for m in range(k // (c - sum(w)) + 1):
        for j, v in marks(m, w).items():
            t = m * c - j
            if t <= k:
                at[t] += v
    return [
        sgn * sum(v * loss[z - t] for t, v in at.items() if t <= z)
        for z in range(k + 1)
    ]


def direct(rows):
    tests = 0
    for a, *w in rows:
        d = abs(a)
        key = "A" + "_".join(map(str, (a, *w)))
        with open(key + ".peak") as f:
            for p in range(19):
                m, *v = map(int, next(f).split())
                assert len(v) == m + 1 and v == sorted(v) and v[0] == 0
                if p not in (0, 2):
                    continue
                c = (2 * d) << p
                t = min(m, 5)
                y = prices(d, tuple(w), c, c * t, 1 if a > 0 else -1, None)
                for n in range(t + 1):
                    assert max(y[: c * n + 1]) == v[n], (key, p, n)
                    tests += 1
            assert not f.read()
    print("Signed prefix maxima checked", tests, flush=True)


def layers(groups):
    assert sizeof(c_longdouble) == 16
    expected = defaultdict(list)
    for (r, d, e, w), a, v in groups:
        weights = (*v, *([0] * (3 - len(v)))) if r == free else (0, 0, 0)
        expected[(r, d, e, w, *weights)].append((a, v))
    tests = 0
    for r in range(5):
        with open(f"layer{r}.bin", "rb") as f:
            for _ in range(struct.unpack("i", f.read(4))[0]):
                k = struct.unpack("7i", f.read(28))
                assert k[0] == r
                _, d, e, w, *_ = k
                rows = expected.pop(k)
                raw = f.read(3073 * 32)
                assert len(raw) == 3073 * 32

                def price(i, j):
                    return c_longdouble.from_buffer_copy(raw, (2 * i + j) * 16).value

                top = min(1024, 10 * w)
                values = [
                    (abs(a), prices(d, v, 2 * w, top, 1 if a > 0 else -1, r))
                    for a, v in rows
                ]
                high = [0, 0]
                for i in range(1, top + 1):
                    j = i % 2
                    high[j] = max(high[j], sum(a * p[i] for a, p in values))
                    assert price(i, j) >= high[j], (k, i, j, price(i, j), high[j])
                    if i % (2 * w) == 0 and (
                        r not in (inner, designated, free) or 12 % gcd(d, w) == 0
                    ):
                        for j in (0, 1):
                            direct = sum(
                                a * max([0, *p[2 - j : i + 1 : 2]]) for a, p in values
                            )
                            assert price(i, j) == direct, (k, i, j, direct, price(i, j))
                    tests += 1
            assert not f.read()
    assert not expected
    print("Signed cell tests", tests, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full", action="store_true", help="also read the numerical checkpoints"
    )
    args = parser.parse_args()
    signed = independent(64)
    tasks = list(jobs(signed))
    assert len(tasks) == 102
    data = list(compute_rows(signed))
    assert len(data) == 245
    assert list(Path("compute.txt").read_text().splitlines()) == [
        " ".join(map(str, row)) for row in data
    ]
    ranks()
    alternating()
    if args.full:
        layers(tasks)
        direct(data)


if __name__ == "__main__":
    main()
