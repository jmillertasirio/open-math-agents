"""Check the uniform sign bounds, using integer enclosures for the exact rows."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import file_digest
from itertools import accumulate
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
sys.path.insert(0, str(SHAPE / "range"))
from prices import phi, UNIT, up  # noqa: E402

CENSUS = SHAPE / "census.tsv"
CHARGE = SHAPE.parent / "compact" / "charge.tsv"
TWO = SHAPE / "discrete" / "step2.tsv"
FLOORS = SHAPE / "bridge" / "charges.tsv"
ENV = SHAPE / "range" / "envelope.tsv"
TABLE = HERE / "bounds.tsv"
WANTED = {
    TABLE: "2d519e482fe1adb3eaee042f58b90943c452034c84fda78463d226fca2432d5d",
    CENSUS: "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167",
    CHARGE: "ef4f634fa5c91494ab7e7d7fbfa21150ee9d208a3413659458d72314e47b2a10",
    TWO: "e08c02f1aac69eaf964dc18526160f598489079dbbbf30f3be640f9814c40b56",
    FLOORS: "36e81de59773448637e2d1532e3484aa8c15b770f92093358d8c29c448aafdc0",
    ENV: "4a51d8f2f76fe47d7d3803ac5f1c0461774af8deb986968ae39c79b46c23a1ba",
}
MARKED = "5961e7411e7250abe8fb219c4619488c56f7baa5ddf10509b3f3c1d3abcab9ee"
UNIT6 = 10**6
LIMIT = 23040


def expect(ok, *data):
    if not ok:
        raise ValueError(data)


def check(path, digest):
    with path.open("rb") as f:
        expect(file_digest(f, "sha256").hexdigest() == digest, path.name)


def base():
    # Strict lower comparisons on the stated range and an upper comparison
    # at the immediately preceding index establish each exact threshold.
    thresholds = [
        [(200, 660), (222, 1722)],
        [(300, 1691), (315, 3155)],
        [(100, 448), (111, 532)],
        [(200, 733), (202, 753)],
    ]
    plus = minus = 0
    data = []
    for n, line in enumerate(CHARGE.read_bytes().splitlines()[1:]):
        m, c, s, h = map(int, line.split()[:4])
        expect(m == n and s == h + (-1) ** n * c, n)
        data.append((c, s))
        plus += s
        minus += c - s
        expect(min(plus, minus) >= 0, n)
        if not n:
            continue
        p = phi(n + 2, 1)
        q = phi(n, 2)
        for x, (lo, hi), tests in zip(
            (plus, minus, h, c - h), (p, p, q, q), thresholds, strict=True
        ):
            for z, start in tests:
                if n >= start:
                    expect(100 * UNIT * x > z * hi, n, z)
                elif n == start - 1:
                    expect(100 * UNIT * x < z * lo, n, z)
    expect(len(data) == 7681)
    print("Checked the exact starting points of all eight estimates through 7,680.")
    return data


def audit(count, proper, k=88):
    # Enumerate legal lists directly and retain just the two required cases.
    actual = [0] * (k + 1)
    value = actual.copy()

    def add(word=(), m=0, s=1, free=False, inner=False):
        for p in range(m + 1, k - m + 1):
            add((p,) + word, m + p, s + (-1) ** (m + p), True, free)
        for p in accumulate(word):
            n = m + p
            if n > k:
                break
            if p > word[0] and p % word[0] == 0:
                continue
            if free and (p == word[0] or inner):
                actual[n] += 1
                value[n] += s
            add((p,) + word, n, s + (-1) ** n, False, free)

    add()
    expect(actual == count[: k + 1] and value == proper[: k + 1], "two subfamilies")
    print("Direct enumeration matched partial counts and signs through", k)


def lift(v, d, sign=1):
    a = v.copy()
    for i in range(d, len(v)):
        a[i] += sign * a[i - d]
    return a


def partial(borders, data):
    check(borders, MARKED)
    a, s = ([0] * (LIMIT + 1) for _ in range(2))
    with borders.open("rb") as f:
        for m in range(3841):
            b, *t = map(int, next(f).split())
            expect(
                b == m
                and len(t) == 2 * m + 2
                and tuple(t[:2]) == tuple(t[-2:]) == data[m],
                m,
            )
            for v in range(max(0, 8 * m + 6 - LIMIT), m + 1):
                n = 8 * m + 6 - v
                a[n] += t[2 * v]
                s[n] += t[2 * v + 1]
        expect(not f.read())
    # Proper mark on a free tail. A fresh excess has stride four here.
    count = lift(lift(a, 4), 2)
    w = lift(lift(s, 4), 2)
    u = lift(lift(a, 4, -1), 2)
    v = lift(lift(a, 4), 2, -1)
    proper = [x - y - z for x, y, z in zip(w, u, v, strict=True)]
    # Full mark, on an arbitrary tail.
    a, s = ([0] * (LIMIT + 1) for _ in range(2))
    for m, (c, t) in enumerate(data):
        if 3 * m + 2 <= LIMIT:
            a[3 * m + 2] = c
            s[3 * m + 2] = t
    for n, (c, t, e) in enumerate(
        zip(lift(a, 2), lift(s, 2), lift(a, 2, -1), strict=True)
    ):
        count[n] += c
        proper[n] += t - e
    audit(count, proper)
    high = [(0, 0), (0, 0)]
    for n in range(11521, LIMIT + 1):
        den = phi(n, 2)[0]
        for j, raw in enumerate((-proper[n], proper[n] - count[n])):
            loss = max(0, raw) * UNIT
            expect(loss * 32 < den * (4 - j), n, j)
            high[j] = max(high[j], (up(loss * UNIT6, den), n))
    print("Partial step-two upper losses in millionths and one attaining index", high)


def continuation():
    # Forced weight at each scale using the table for all smaller arguments.
    lines = ENV.read_bytes().splitlines()
    expect(lines[0].split()[11:13] == [b"shifted1", b"shifted2"] and len(lines) == 98)
    total = Q()
    for j in range(60, 96):
        n = 1 << j
        row = list(map(int, lines[j + 2].split()))
        expect(row[0] == j + 1 and row[2] <= 10)
        total += Q(
            30 * phi(n, 2)[1] + 5 * (row[11] + row[12]) * phi(2 * n, 3)[1],
            2 * phi(n, 1)[0],
        )
    expect(total < Q(110, UNIT6))
    # The same geometric tail as in beyond/Signs.md with a larger
    # coefficient of Phi(n/2), starting 36 scales later.
    expect(Q(133, 2**54) + Q(126, 10000) < Q(13, 1000))
    expect(Q(6, 100) * Q(1, 2**14) < Q(4, UNIT6))
    expect(2220500 - 114 > 2220000 and 3157000 - 114 > 3150000)
    print("Cumulative loss beyond 2^60 is below 114 millionths.")
    run([sys.executable, "-B", SHAPE / "beyond" / "verify.py"], check=True, stdout=PIPE)


def saved():
    lines = TABLE.read_bytes().splitlines()
    end = sorted([1 << j for j in range(13, 61)] + [11520, 23040])
    lo = 7680
    for hi, line in zip(end, lines[1:], strict=True):
        left, right, a, b, h, t = map(int, line.split())
        expect((left, right) == (lo, hi), lo, hi)
        expect(a >= 2220500 and b >= 3157000 and h > 1110000 and t > 2020000, hi)
        if lo >= 1 << 19:
            expect(h > 2000000 and t > 3000000, hi)
        lo = hi
    print("Checked all", len(end), "intervals in the saved table through 2^60.")


def rebuild(sanitize):
    flags = [
        "-std=c++20",
        "-O3",
        "-D_GLIBCXX_ASSERTIONS",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wconversion",
        "-Wshadow",
        "-frounding-math",
        "-fno-fast-math",
        "-fno-associative-math",
        "-ffp-contract=off",
    ]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    with TemporaryDirectory(prefix="period-uniform-") as name:
        exe = Path(name) / "Uniform"
        run(["g++", *flags, HERE / "Uniform.cpp", "-o", exe], check=True)
        output = run([exe, CENSUS, CHARGE, TWO, FLOORS], check=True, stdout=PIPE).stdout
        expect(output == TABLE.read_bytes(), "recalculation")
        print("Reproduced every finite interval from the input tables.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--borders", type=Path, help="weighted 7680 --borders output")
    parser.add_argument(
        "--run", action="store_true", help="recalculate the finite induction"
    )
    parser.add_argument(
        "--sanitize", action="store_true", help="recalculate with UBSan"
    )
    args = parser.parse_args()
    if args.run or args.sanitize:
        if args.borders is None:
            parser.error(
                "for a full run use --borders with the weighted recurrence file"
            )
    for path, digest in WANTED.items():
        check(path, digest)
    data = base()
    saved()
    continuation()
    if args.borders:
        partial(args.borders, data)
    else:
        print("The partial step-two calculation needs --borders and was not replayed.")
    if args.run or args.sanitize:
        rebuild(args.sanitize)
