"""Independent integer checks of the finite decompositions used in this interval."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import accumulate, combinations, product
from pathlib import Path
import argparse

from forms import expand

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
N = 128
BORDERS = "9c72872c0f73abbe75eb9aba46aab4ce6d2de32d42938aa2ca50e4a105ea9ad2"
AGES = "e2cbebe0718cdd20720da7d03d6b119815111e23555d7b15a8b0b9961baaeb30"
FORMS = "6a5d2ff62aefc60c7960f423533eb076451f1f6511b78e603d8e8316a71f4206"


def source(path, digest):
    assert sha256(path.read_bytes()).hexdigest() == digest, path


def lists(limit):
    """Construct lists without using the coefficient profiles."""

    def visit(m, gaps, slopes, age):
        yield m, gaps, sum(slopes), age
        for i, p in enumerate(accumulate(gaps), 1):
            if m + p > limit:
                break
            if i == 1 or p % gaps[0]:
                yield from visit(
                    m + p,
                    (p, *gaps),
                    (sum(slopes[:i]), *slopes),
                    0 if i == 1 else min(7, age + 1),
                )
        for p in range(m + 1, limit - m + 1):
            yield from visit(
                m + p, (p, *gaps), (1,) + (0,) * len(gaps), min(7, age + 1)
            )

    yield from visit(0, (), (), 0)


def parity(i):
    return 1 if i % 2 == 0 else -1


def compare_inputs(ages, borders):
    marks = [Counter() for _ in range(N + 1)]
    tracks = [Counter() for _ in range(N + 1)]
    runs = defaultdict(lambda: [0] * 9)
    for m, g, d, r in lists(N):
        tracks[d][m] += 1
        marks[m].update((0, *accumulate(reversed(g))))
        if d >= 2:
            y = runs[m, len(g)]
            y[r + 1] += 1
            if r == 0:
                # Count the legal switches themselves.
                y[0] += sum(p % g[0] != 0 for p in accumulate(g))
    with ages.open() as f:
        next(f)
        for line in f:
            m, h, *v = map(int, line.split())
            if m > N:
                break
            assert v == runs.pop((m, h))
    assert not runs
    with borders.open() as f, (SHAPE.parent / "compact" / "starts.tsv").open() as data:
        next(data)
        for m, line in enumerate(f):
            a, *row = map(int, line.split())
            b, _, _, count, charge, height = map(int, next(data).split())
            assert m == a == b and len(row) == m + 1 and min(row) >= 0
            assert row[0] == row[m] == count
            assert (
                sum(row[:-1]) == height
                and sum(row[::2]) - sum(row[1::2]) - parity(m) * count == charge
            )
            if m <= N:
                assert row == [marks[m][v] for v in range(m + 1)]
    assert m == 4096
    print(
        sum(sum(x.values()) for x in tracks),
        "lists and all 4097 single-mark rows checked.",
    )
    return tracks


def at(f, i):
    return 0 if i < 0 else f[i]


def G(f, k):
    return at(f, k) - at(f, k - 1) - at(f, k - 12) + at(f, k - 13)


def test_profiles(tracks):
    for d in range(1, 32):
        goal = Counter()
        for m, L, _, _ in lists((N - d) // (d + 1)):
            for _, a, b, num in expand(1, (), d, d):
                for u in combinations(accumulate(L), len(b)):
                    v = d + a * m + sum(x * y for x, y in zip(u, b, strict=True))
                    for n in range(v, N + 1, d):
                        goal[n] += num
        assert tracks[d] == goal, d
    print("The 31 step counts agree through length", N)


def test_windows(tracks):
    # Histograms before convolving with the short signed kernels.
    hist = defaultdict(Counter)
    for m, L, d, _ in lists(N // 3):
        B = (0, *accumulate(reversed(L)))
        A = B[:-1]
        hist["full2"][3 * m] += 1
        hist["full3"][4 * m] += 1
        hist["full4"][5 * m] += 1
        if d >= 3:
            hist["late2"].update(4 * m - v for v in A)
        if d >= 2:
            hist["late3"].update(6 * m - 2 * v for v in A)
            hist["late4"].update(7 * m - 2 * v for v in A)
            hist["late4"].update(6 * m - v for v in A)
        hist["both4"].update(8 * m - u - 2 * v for u in A for v in A)
        hist["old2"].update(16 * m - 4 * u - v for u in A for v in B)
        for v in B:
            hist["Q"][8 * m - v] += parity(v)
            hist["sk0"][12 * m - v] += 1
            hist["sk1"][14 * m - 4 * v] += 1
            hist["sk2"][12 * m - 2 * v] += 1
            hist["sk3"][12 * m - v] += 1
            hist["sk4"][14 * m - 2 * v] += 1
            hist["sk5"][10 * m - 4 * v] += 1
        if 8 * m + 7 <= N:
            hist["seven"].update(
                14 * m - 2 * u - 4 * v for u, v in product(B, repeat=2)
            )
        if 9 * m + 8 <= N:
            hist["eight"].update(
                16 * m - u - 2 * v - 4 * w for u, v, w in product(B, repeat=3)
            )

    def pulse(z, d):
        return int(z >= d and z % d == 0)

    def kernel(z, d):
        return pulse(z, d) - pulse(z - 1, d) - pulse(z - 12, d) + pulse(z - 13, d)

    for k in range(N + 1):

        def price(tag, d, r=0):
            return sum(
                num * kernel(k - z - y, d)
                for z, num in hist[tag].items()
                for y in (range(r, k - z + 1, r) if r else (0,))
            )

        q = sum(
            num * parity(k)
            for w in (6, 10, 14)
            for z, num in hist["Q"].items()
            if z <= k - w
        )
        a = q + price("full2", 2) + price("late2", 2) + price("old2", 2, 8)
        a += price("sk0", 2, 8) + price("sk1", 2, 7)
        b = price("full3", 3) + price("late3", 3) + price("sk2", 3, 6)
        c = (
            price("full4", 4)
            + price("late4", 4)
            + price("both4", 4)
            + price("sk3", 4, 6)
            + price("sk4", 4, 7)
        )
        for d, v in (
            (2, a),
            (3, b),
            (4, c),
            (5, price("sk5", 5)),
            (7, price("seven", 7)),
            (8, price("eight", 8)),
        ):
            assert v == G(tracks[d], k), (d, k, v, G(tracks[d], k))
    print("Six window decompositions agree at all", N + 1, "arguments.")


def test_bounds():
    with (SHAPE / "discrete" / "bounds.tsv").open() as f:
        next(f)
        for line in f:
            n, plus, minus, *_ = map(int, line.split())
            assert plus >= 1_100_000 and minus >= 2_000_000
            if n >= 1 << 33:
                break
    assert n == 1 << 33
    with (HERE / "costs.tsv").open() as f:
        next(f)
        for power in range(24, 36):
            i, *parts, even, odd = map(int, next(f).split())
            assert i == power and 0 < even < 3_300_000 and even <= odd < 6_000_000
            assert (
                len(parts) == 12
                and min(parts) >= 0
                and even <= sum(parts[:-1])
                and odd <= sum(parts)
            )
        assert not f.read()
    print("Signed lower bounds and all twelve interval margins passed.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = argparse.ArgumentParser()
    for name in ("ages", "borders", "forms"):
        p.add_argument(name, type=Path)
    args = p.parse_args()
    source(args.ages, AGES)
    source(args.borders, BORDERS)
    source(args.forms, FORMS)
    tracks = compare_inputs(args.ages, args.borders)
    test_profiles(tracks)
    test_windows(tracks)
    test_bounds()


if __name__ == "__main__":
    main()
