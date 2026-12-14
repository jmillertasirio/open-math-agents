"""Independent integer checks for the Lean angular certificates.

Read the expressions directly. Use quadratic evaluations and polarization
instead of the generator's formulas for pairs of rays.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re

ZONES = {
    "Central": ("central", 0, 240, 0),
    "Inner": ("inner", 251, 658, 100),
    "Shoulder": ("shoulder", 177, 638, 100),
    "LocalGap": ("localGap", 10, 470, 100),
    "FarGap": ("farGap", 510, 970, 400),
    "OuterBand": ("outer", 342, 732, 400),
}
DIRECTIONS = (".x", ".y", ".z", ".all")
RAYS = ((0, 0, 1), (0, 1, 1), (1, 1, 1))


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def norm(v):
    return sum(x * x for x in v)


def bilinear(v, w):
    return (norm(add(v, w)) - norm(v) - norm(w)) // 2


def normal(direction):
    check(direction in DIRECTIONS, direction)
    return tuple(-1 if direction == "." + d else 1 for d in "xyz")


def turn(point, direction):
    axis = normal(direction)
    factor = 2 * bilinear(point, axis)
    result = tuple(factor * a - 3 * p for p, a in zip(point, axis))
    check(norm(result) == 9 * norm(point), "non-orthogonal step")
    return result


def nonnegative(form, rays):
    values = [form(ray) for ray in rays]
    check(min(values) >= 0, ("negative diagonal", rays))
    for i, j in combinations(range(3), 2):
        check(form(add(rays[i], rays[j])) >= values[i] + values[j], ("mixed term", rays))


class Reader:
    def __init__(self, name, source):
        key, self.lo, self.hi, self.k = ZONES[name]
        zone = f"def {key} : Zone := ⟨{self.lo},{self.hi},{self.k}⟩"
        check(source.count(zone) == 1, "zone")
        header = f"def {key}Tree : Tree :="
        check(source.count(header) == 1, "tree")
        body = source.split(header)[1].split("set_option")[0]
        self.tokens = list(reversed(re.findall(r"\.\w+|⟨\d+,\d+,\d+⟩|\S", body)))
        self.stats = Counter()

    def token(self, expected=None):
        check(self.tokens, "incomplete term")
        token = self.tokens.pop()
        check(expected is None or expected == token, (token, expected))
        return token

    def branch(self, rays, d):
        self.wall([turn(v, d) for v in rays])

    def wall(self, rays):
        self.token("(")
        kind = self.token()
        self.stats[kind] += 1
        if kind == ".three":
            omitted = self.token()
            check(omitted in DIRECTIONS, "missing move")
            for d in DIRECTIONS:
                if omitted != d:
                    self.branch(rays, d)
        else:
            check(kind == ".hit", kind)
            slot = self.token()
            check(re.fullmatch(r"\.[xyz]{2}", slot) and slot[1] != slot[2], slot)
            i, j = map("xyz".index, slot[1:])

            def diff(v):
                return 1000 * (v[j] ** 2 - v[i] ** 2)

            nonnegative(lambda v: diff(v) - self.lo * norm(v), rays)
            nonnegative(lambda v: self.hi * norm(v) - diff(v), rays)
        self.token(")")

    def tag(self, rays):
        raw = self.token()
        check(re.fullmatch(r"⟨\d+,\d+,\d+⟩", raw), raw)
        a = tuple(map(int, raw[1:-1].split(",")))
        check(
            (self.k == 100 and a in ((1, 1, 3), (0, 1, 1)))
            or (self.k == 400 and norm(a) in (17, 50)),
            a,
        )
        check(all(bilinear(v, a) >= 0 for v in rays), "sign")
        nonnegative(lambda v: self.k * bilinear(v, a) ** 2 - (self.k - 1) * norm(v) * norm(a), rays)
        blocked = [self.token(), self.token()]
        wanted = {d for d in DIRECTIONS if any(x % 3 for x in turn(a, d))}
        check(set(blocked) == wanted, "incompatible turns")
        for d in blocked:
            self.branch(rays, d)

    def tree(self, rays):
        self.token("(")
        kind = self.token()
        if kind == ".stop":
            self.wall(rays)
        else:
            self.stats[kind] += 1
            if kind == ".split":
                edge = self.token()
                check(edge in (".ab", ".bc", ".ca"), edge)
                i = "abc".index(edge[1])
                a, b, c = rays[i:] + rays[:i]
                center = add(a, b)
                for v in (a, b):
                    self.tree((add(v, v), center, add(c, c)))
            else:
                check(kind == ".tag", kind)
                self.tag(rays)
        self.token(")")

    def run(self):
        self.tree(RAYS)
        check(not self.tokens, "trailing tokens")
        return self.stats


def audit(mutants=False):
    # A valid point has two steps, even after any of the accepted moves.
    for v in product(range(3), repeat=3):
        if norm(v) % 3 == 2:
            count = sum(all(x % 3 == 0 for x in turn(v, d)) for d in DIRECTIONS)
            check(count == 2, ("step count", v))
    total = Counter()
    errors = 0
    for name in ZONES:
        data = Path(__file__).with_name(name + ".lean").read_text()
        stats = Reader(name, data).run()
        print(f"{name} passed with {stats.total()} nodes.", flush=True)
        total.update(stats)
        if not mutants:
            continue
        wrong = [
            re.sub(r"\.hit \.(.)(.)", r".hit .\2\1", data, count=1),
            data.replace(".three", ".hit", 1),
            data.replace(".split .ca", ".split .ab", 1),
            data.replace(".stop", ".tag", 1),
        ]
        if stats[".tag"]:
            wrong.append(re.sub(r"\.tag ⟨[^⟩]*⟩", ".tag ⟨0,0,0⟩", data, count=1))
        for damaged in wrong:
            check(damaged != data, "empty mutation")
            try:
                Reader(name, damaged).run()
            except ValueError:
                errors += 1
            else:
                raise ValueError(f"Accepted a damaged certificate in {name}")
    print(f"{total.total():,} nodes passed. {dict(total)}", flush=True)
    if mutants:
        print(f"Rejected {errors} damaged certificates.", flush=True)


if __name__ == "__main__":
    audit(True)
