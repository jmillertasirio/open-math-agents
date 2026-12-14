"""Audit the data in the generated Lean modules using independent integer tests.

No search code is run. The input must be the output directory of generate.py.
Each column is processed separately. The checker tracks excluded cells and
recomputes local projections by spanning the image of the matrix columns.
"""

import argparse
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import re
import time

from generate import check as check_hashes, columns

IDENTITY = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
KEYS = ((1, 0, 1), (1, 0, 2), (0, 1, 1), (0, 1, 2))
PARITY = ((1, 1, 1), (3, 1, 1), (1, 3, 1), (3, 3, 1))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def row(values):
    return tuple(tuple(values[j : j + 3]) for j in (0, 3, 6))


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def apply(M, x):
    return tuple(dot(r, x) for r in M)


def multiply(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(dot(u, v) for v in cols) for u in A)


def det(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return a * e * i + b * f * g + c * d * h - c * e * g - a * f * h - b * d * i


def norm(v):
    a, b, c = v
    return a * a + b * b + 5 * c * c


def signed(v):
    a, b, c = v
    return a % 10 == b % 10 == 3 and c % 4 == 1 and b <= 3 and c <= 1 and gcd(*v) == 1


def fields(bits, width, count):
    return tuple((bits >> (width * i)) % (1 << width) for i in range(count))


def span(M, e):
    """Enumerate the actual image of the matrix modulo e."""
    if e == 1:
        return [(0, 0, 0)]
    points = {(0, 0, 0)}
    for column in zip(*M):
        if tuple(t % e for t in column) not in points:
            points = {
                tuple((v + t * u) % e for v, u in zip(p, column)) for p in points for t in range(e)
            }
    require(len(points) == e, "unexpected size of modular image")
    return list(points)


class Chart:
    def __init__(self, literal, q):
        p, mod, size, data, invs, ids, twins = [int(n, 0) for n in literal.split(",")]
        require(mod == q and p == (3 if q in (9, 27) else q), "wrong local modulus")
        self.p, self.q = p, q
        frame = data.to_bytes(3 * size, "little")
        self.rays = list(zip(frame[::3], frame[1::3], frame[2::3]))
        self.size = size
        self.position = {v: i for i, v in enumerate(self.rays)}
        self.twins = fields(twins, 16, size)
        self.inverse = [0 if i % p == 0 else pow(i, -1, q) for i in range(q)]
        require(fields(invs, 8, q) == tuple(self.inverse), "chart inverses")
        table = fields(ids, 16, 3 * q * q)
        # Go through all residue triples without choosing charts first.
        squares = {j * j % p for j in range(1, p)}
        expected = {
            self.normalize(v) for v in product(range(q), repeat=3) if -5 * norm(v) % p in squares
        }
        require(len(expected) == size and expected == set(self.rays), "projective chart")
        for i, (x, y, z) in enumerate(self.rays):
            require(self.find((y, x, z)) == self.twins[i], "reflected chart")
            v = self.rays[i]
            k = next(j for j in range(3) if v[j] % p)
            addr = (k * q + v[(k + 1) % 3]) * q + v[(k + 2) % 3]
            require(table[addr] == i, "chart lookup")

    def normalize(self, v):
        t = next((x for x in v if x % self.p), None)
        require(t is not None, "nonprimitive direction")
        s = self.inverse[t % self.q]
        return tuple(x * s % self.q for x in v)

    def find(self, v):
        t = self.normalize(v)
        require(t in self.position, "unknown local image")
        return self.position[t]


class Projection:
    def __init__(self, chart, e, M, factors):
        self.chart, self.e, self.M = chart, e, M
        require(e > 0 and chart.q % e == 0, "incompatible denominator")
        for i, j in product(range(3), repeat=2):
            require((M[i][j] - factors[i] * factors[3 + j]) % e == 0, "modular factorization")
        self.offsets = span(M, e)
        self.checked = set()
        self.cache = {}

    def legal(self, i):
        if self.e != 1 and i not in self.checked:
            require(
                all(x % self.e == 0 for x in apply(self.M, self.chart.rays[i])), "fractional image"
            )
            self.checked.add(i)

    def images(self, i):
        if i not in self.cache:
            step = self.chart.q // self.e
            v = apply(self.M, self.chart.rays[i])
            self.cache[i] = {
                self.chart.find(tuple(x // self.e + step * y for x, y in zip(v, t)))
                for t in self.offsets
            }
        return self.cache[i]


def ram_image(M, h, k, j):
    target = {tuple(a * x % 3 for x in KEYS[j]) for a in range(3)}
    for v in (KEYS[k], (3, 0, 0), (0, 3, 0), (0, 0, 3)):
        w = apply(M, v)
        require(all(x % h == 0 for x in w) and tuple(x // h % 3 for x in w) in target, "line at 3")


class Move:
    def __init__(self, data, left, right, ram):
        e, f = fields(data, 8, 2)
        h = data >> 229 if ram else 1
        require(h in (1, 3), "wrong factor of three")
        self.h = h
        self.den = d = e * f * h
        require(d > 0 and gcd(d, 10) == 1, "wrong parity or factor of five")
        self.matrix = M = row([x - 4096 for x in fields(data >> 16, 13, 9)])
        for v in (*IDENTITY, (0, 1, 1), (1, 0, 1), (1, 1, 0)):
            require(norm(apply(M, v)) == d * d * norm(v), "Gram matrix")
        for x, y, z in M[:2]:
            require((x + y - d) % 5 == z % 5 == 0, "orientation at 5")
        self.left = Projection(left, e, M, fields(data >> 133, 8, 6))
        self.right = Projection(right, f, M, fields(data >> 181, 8, 6))
        self.ram = ram
        self.orientations = {}

    def legal(self, i, j, k, out):
        if k not in self.orientations:
            require(out < (16 if self.ram else 4), "tag range")
            got = apply(self.matrix, PARITY[k % 4])
            require(
                all((x - self.den * y) % 4 == 0 for x, y in zip(got, PARITY[out % 4])),
                "orientation at 4",
            )
            if self.ram:
                ram_image(self.matrix, self.h, k // 4, out // 4)
            self.orientations[k] = out
        require(self.orientations[k] == out, "conflicting orientation")
        self.left.legal(i)
        self.right.legal(j)


class Reader:
    def __init__(self, n):
        self.data = n.to_bytes((n.bit_length() + 7) // 8 + 10, "little")
        self.bits = n.bit_length()
        self.used = 0

    def take(self, w):
        # Coefficients of zero are allowed, including at the high end.
        i, r = divmod(self.used, 8)
        self.used += w
        return (int.from_bytes(self.data[i : i + (r + w + 7) // 8], "little") >> r) % (1 << w)


def contradiction(reader, pairs, path, stats):
    require(len(path) < 32, "tree depth")
    tag = reader.take(5)
    if tag:
        require(tag <= len(pairs), "tree clause")
        for v in pairs[-tag]:
            contradiction(reader, pairs, [v, *path], stats)
        return
    width = reader.take(6) + 1
    x = y = z = 0
    for i, (a, b, c) in enumerate(path):
        t = reader.take(width)
        if i == 0:
            require(t > 0, "zero leading weight")
        x += t * a
        y += t * b
        z += t * c
    require(path and x == y == z == 0, "invalid positive dependence")
    stats["leaves"] += 1


def axis_test(M, d, certificate):
    inv, D, C = certificate[:3]
    a, u, b, w = (tuple(certificate[i : i + 3]) for i in (3, 6, 9, 12))
    require(det(M) == d**3, "proper rotation")
    require(D >= 2 and inv * C % D == 1, "nonintegral trace")
    require(sum(M[i][i] for i in range(3)) * D == C * d, "trace mismatch")
    require(dot(a, u) == 1 and apply(M, a) == tuple(x * d for x in a), "primitive fixed axis")
    if norm(a) % 40 == 23:
        require(norm(b) == norm(a) and dot(b, w) == 1 and signed(b), "exceptional representation")
        return (norm(a) - 23) // 40
    return None


class Grid:
    def __init__(self, ram, L, R, book, prev, stats):
        self.ram, self.L, self.R, self.stats = ram, L, R, stats
        self.tags = 16 if ram else 4
        self.ref_width = 20 if ram else 18
        self.width = R.size * self.tags
        self.count = self.width * L.size
        self.bits = bytearray((self.count + 7) // 8)
        if prev is not None:
            for i, v in enumerate(L.rays):
                j = prev.L.find(v)
                for u in range(self.width):
                    if prev.marked(j * self.width + u):
                        self.mark(i * self.width + u)
        self.moves = []
        w = 231 if ram else 229
        reader = Reader(book)
        while reader.used < reader.bits:
            self.moves.append(Move(reader.take(w), L, R, ram))
        stats["matrices"] += len(self.moves)
        stats["cells"] += self.count

    def where(self, h):
        require(0 <= h < self.count, "cell out of range")
        i, u = divmod(h, self.width)
        return (i, *divmod(u, self.tags))

    def number(self, c):
        i, j, k = c
        require(
            0 <= i < self.L.size and 0 <= j < self.R.size and 0 <= k < self.tags, "invalid cell"
        )
        return i * self.width + j * self.tags + k

    def mark(self, h):
        self.bits[h // 8] |= 1 << (h % 8)

    def marked(self, h):
        return self.bits[h // 8] & (1 << (h % 8))

    def eliminate(self, c):
        i, j, k = c
        other = ((k & 1) << 1) + ((k >> 1) & 1)
        if self.ram:
            other += 4 * ((k // 4 + 2) % 4)
        h = self.number(c)
        twin = self.number((self.L.twins[i], self.R.twins[j], other))
        require(h <= twin and not self.marked(h) and not self.marked(twin), "repeat elimination")
        self.mark(h)
        self.mark(twin)
        self.stats["excluded"] += 1 + (twin != h)

    def resolve(self, c, ref):
        idx = ref % 65536
        require(idx < len(self.moves), "unknown move")
        move = self.moves[idx]
        move.legal(*c, ref >> 16)
        return move

    def transfer(self, c, ref, target=-1):
        move = self.resolve(c, ref)
        left = move.left.images(c[0])
        right = move.right.images(c[1])
        for i in left:
            for j in right:
                h = i * self.width + j * self.tags + (ref >> 16)
                require(h == target or self.marked(h), "open target")
        self.stats["projected"] += len(left) * len(right)
        return move

    def batch(self, num, packed, scan):
        reader = Reader(packed)
        width = self.ref_width
        for _ in range(num):
            c = self.where(reader.take(28))
            count = reader.take(5)
            if not count:
                self.transfer(c, reader.take(width))
                self.stats["transfers"] += 1
            else:
                link = count == 31 and scan
                if link:
                    require(self.ram, "unexpected link")
                    target = reader.take(28)
                    next_cell = self.where(target)
                    A = self.transfer(c, reader.take(width), target).matrix
                    count = reader.take(5)
                    self.stats["links"] += 1
                pairs = []
                for _ in range(count):
                    ref, side = reader.take(width), reader.take(1)
                    if link and reader.take(1):
                        M = multiply(self.resolve(next_cell, ref).matrix, A)
                    else:
                        M = self.resolve(c, ref).matrix
                    pairs.append((M[side], M[2]))
                contradiction(reader, pairs, [], self.stats)
                self.stats["trees"] += 1
            self.eliminate(c)
        require(reader.bits <= reader.used, "unused batch data")

    def route(self, raw, exceptions):
        data = [int(n) for n in re.findall(r"-?\d+", raw)]
        require(len(data) > 18 and (len(data) - 18) % 13 == 0, "route length")
        start = c = tuple(data[:3])
        product_matrix = IDENTITY
        denom = 1
        for i in range(18, len(data), 13):
            target = tuple(data[i : i + 3])
            move = self.transfer(c, data[i + 3], self.number(target))
            product_matrix = multiply(move.matrix, product_matrix)
            denom *= move.den
            require(product_matrix == row(data[i + 4 : i + 13]), "route product")
            c = target
        require(c == start, "open cycle")
        n = axis_test(product_matrix, denom, data[3:18])
        if n is not None:
            exceptions.add(n)
        self.eliminate(start)
        self.stats["cycles"] += 1


EQUATION = re.compile(
    r"theorem e(\d+) : (batch|scan|routes) F book (\d+|\[r\d+\]) (\w+) (0x[0-9a-f]+ )?= some (\w+) :="
)
MASK = re.compile(r"def (s\d+|last) : ℕ := (0x[0-9a-f]+)")
BOOK = re.compile(r"def (small|large) : Book := ⟨(.*)⟩")
ROUTE = re.compile(r"def (r\d+) : Route := (.*)")


def level(directory, files, ram, p, q, prev, stats, exceptions):
    masks, routes, equations = {}, {}, {}
    L = None
    R = prev.R if prev else None
    moves = None
    for name in files:
        with (directory / (name + ".lean")).open() as lines:
            for line in lines:
                if m := MASK.match(line):
                    require(m[1] not in masks, "duplicate checkpoint")
                    masks[m[1]] = int(m[2], 16)
                elif m := BOOK.match(line):
                    if m[1] == "small":
                        L = Chart(m[2], p)
                    else:
                        R = Chart(m[2], q)
                elif line.startswith("def book : ℕ := "):
                    moves = int(line.split()[-1], 16)
                elif m := ROUTE.match(line):
                    routes[m[1]] = m[2]
                elif m := EQUATION.match(line):
                    index = int(m[1])
                    require(index not in equations, "duplicate batch")
                    equations[index] = m.groups()[1:]
    require(L and R and moves, "missing chart or moves")
    g = Grid(ram, L, R, moves, prev, stats)
    last = "0"
    if prev is not None:
        last = "s0"
        require(int.from_bytes(g.bits, "little") == masks.pop(last), "promotion failed")
    for i in range(1, len(equations) + 1):
        kind, num, start, raw, stop = equations[i]
        require(start == last, "broken chain")
        if kind == "routes":
            require(num == f"[r{i}]", "invalid route index")
            g.route(routes.pop(num[1:-1]), exceptions)
        else:
            g.batch(int(num), int(raw, 16), kind == "scan")
        require(int.from_bytes(g.bits, "little") == masks.pop(stop), "checkpoint mismatch")
        last = stop
    require(last == "last" and not masks and not routes, "incomplete chain")
    stats["batches"] += len(equations)
    return g


def audit(directory, key):
    ram = key.startswith("A")
    a, b = (int(v) for v in key[1:].split("P"))
    stats = Counter()
    exceptions = set()
    grid = None
    files = columns()[key]
    for modulus, modules in [(a, files)] if ram else zip((3, 9, 27), ([f] for f in files)):
        grid = level(directory, modules, ram, modulus, b, grid, stats, exceptions)
    require(int.from_bytes(grid.bits, "little") == (1 << grid.count) - 1, "open final mask")
    stats["final cells"] += grid.count
    return stats, exceptions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--only", nargs="+", choices=columns())
    args = parser.parse_args()
    keys = args.only or list(columns())
    check_hashes(args.directory, keys)
    start = time.monotonic()
    total = Counter()
    W = set()
    for key in keys:
        stats, exceptions = audit(args.directory, key)
        W.update(exceptions)
        total.update(stats)
        print(f"{key}  {dict(stats)}  {time.monotonic() - start:.1f} s", flush=True)
    print("Totals", dict(total))
    print(f"Checked {len(W)} distinct exceptional inputs, largest {max(W, default=None)}.")


if __name__ == "__main__":
    main()
