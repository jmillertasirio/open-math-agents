"""Losses in units of Phi(k/8) for comparison with the quarter-length count."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
sys.path.insert(0, str(SHAPE))
from beyond.verify import Tail  # noqa: E402
from prices import UNIT, Price, read, up  # noqa: E402

M = 10**6
START = 24
MASS = 6109000


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def extend(env):
    total = 0
    for j in range(36, 93):
        p = Price(j + 3, env)
        total += p.forced(8, (), 0, 2)
        Price.clear()
    require(total * M < 82 * UNIT)
    # The geometric estimate of the signed continuation, starting 33 levels later.
    require(60000 < 8 * 2**13)
    require(6108500 + 82 + 8 < MASS)
    print(
        "Added at most", up(total * M, UNIT), "and 8 millionths to the count envelope."
    )


class Quarter(Price):
    def __init__(self, level, env, shift):
        super().__init__(level, env)
        self.motion = shift

    def moving(self, depth):
        if self.level == 37:
            return up(UNIT * self.motion, M)
        return super().moving(min(20, self.level // 2 - 3))

    def five(self, depth):
        if self.level >= 44:
            return super().five(depth)
        require(depth == 12)
        cost = 0
        for j in range(1, depth + 1):
            a = 10 * (1 << j) - 4
            z = 3 * self.raw(2 * a, j) + 2 * self.forced(a, (), j, 3)
            if j < depth:
                z += self.forced(a, (4,), j, 3)
            cost += up(z, 10**j)
        # One common cutoff in each of the two first differences.
        require(self.limit // (a + 4) <= 2**36)
        common = 22 * self.basic(40, 0)[0]
        # Change in the cutoff, dropping the excess with coefficient ten.
        p = depth - 1
        boundary = up((5 * a + 2 * self.limit) * self.raw(a, p, 1), 5 * a * 20**p)
        return 2 * (cost + common + boundary)


def cells(path):
    vals = {}
    for level, row in enumerate(path.read_text().splitlines()[1:], 24):
        n, *v = [None if i == "-" else int(i) for i in row.split()]
        require(level == n and len(v) == 5)
        for i, u in enumerate(v):
            missing = (level == 37 and i in (1, 2)) or (level >= 36 and i == 3)
            require(missing == (u is None) and (missing or u > 0), level, i)
        vals[n] = v
    require(len(vals) == 14)
    return vals


def report(level, a, b, e):
    require(0 <= a <= b and e >= 0, level, a, b, e)
    even = 6660000 - a
    odd = 9450000 - b
    bound = MASS + e
    gap = even - bound
    extra = 48 * even - 49 * bound
    alt = 8 * odd - 9 * bound
    i = 96 if level == "96+" else level
    require(alt > 0 and (i < 28 or gap > 0) and (i < 29 or extra > 0), "slack", level)
    return (level, even, odd, bound, gap, extra, alt)


def fixed(p):
    return up(M * p.many(4, 2, 0, fixed=True), UNIT)


def solve(path):
    for r in range(8):
        require(8 * sum((r - 6 - 4 * i) // 8 + 2 for i in range(3)) >= 3 * r, r)
    env = read(SHAPE / "range" / "envelope.tsv")
    extend(env)
    for row in env:
        row[2] = min(7, row[2])
    finite = cells(path)
    for level in range(START, 37):
        _, a, b, h, e = finite[level]
        if level == 36:
            p = Price(level, env)
            h = up(2 * M * p.many(1, 32, 0, fixed=True), UNIT)
        yield report(level, a + h, b + h, e)
    for level in range(37, 96):
        p = Quarter(level, env, finite[37][0])
        v = p.bounds()
        # Each retained component is charged once. The shift vanishes by convexity.
        odd = v["total"] - v["shift"]
        even = odd - v["odd"]
        yield report(level, up(M * even, UNIT), up(M * odd, UNIT), fixed(p))
        Price.clear()
    t = Tail()
    total = up(M * t.bounds()["total"], UNIT)
    yield report("96+", total, total, fixed(t))


def render(data):
    header = "level\teven_floor_1e6\todd_floor_1e6\tquarter_ceil_1e6\teven_gap\teven_48_49\todd_8_9"
    return "\n".join([header, *("\t".join(map(str, row)) for row in data)]) + "\n"
