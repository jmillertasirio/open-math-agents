"""Check the arithmetic certificate for the oriented ternary-form lemma.

Run with Python 3.11 or later. The proof in README.md explains why this
finite check suffices for all integers. No third-party packages are used.
"""

from collections import Counter
from math import gcd
from pathlib import Path
import sys

D = (15, 5, 3)
ID = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mul(A, B):
    return tuple(tuple(sum(x*y for x, y in zip(r, c)) for c in zip(*B)) for r in A)


def mix(a, A, b, B):
    return tuple(tuple(a*x+b*y for x, y in zip(r, s)) for r, s in zip(A, B))


def cross(r, s):
    x, y, z = r
    a, b, c = s
    return y*c-z*b, z*a-x*c, x*b-y*a


def det(A):
    r, s, t = A
    return sum(x*y for x, y in zip(cross(r, s), t))


def gram(A):
    return tuple(tuple(sum(d*x*y for d, x, y in zip(D, r, s))
                       for s in zip(*A)) for r in zip(*A))


def norm(x):
    return sum(d*i*i for d, i in zip(D, x))


def cell(q, a, b):
    return (a, q, 0), (1, 0, 0), (b, 0, q)


def image(A, B):
    """The three columns use parameters v, x, y. Check a legal move."""
    require(gram(A) == gram(B), "norm")
    require(det(B) and 6**24 % det(B) == 0, "inverse denominator")
    for u, w, m in zip(B, A, (2, 6, 10)):
        require(all((x-y) % m == 0 for x, y in zip(u, w)), "orientation")


def projections(q, B):
    """Enclose (U/V,W/V) modulo q. V is a unit since it is 1 mod 6."""
    U, V, W = B
    t = pow(V[0], -1, q)
    a, b = (U[0]*t) % q, (W[0]*t) % q
    points = {(a, b)}
    for j in (1, 2):
        du, dw = U[j]-a*V[j], W[j]-b*V[j]
        new = set()
        for x, y in points:
            while (x, y) not in new:
                new.add((x, y))
                x, y = (x+du) % q, (y+dw) % q
        points = new
    return points


def normal(q, a, b):
    require(a % 2 and b % 2, "parity")
    return (a if a % 4 == 1 else (-a) % q, b)


def vector(stream):
    return tuple([next(stream) for _ in D])


def matrix(stream):
    return tuple([vector(stream) for _ in D])


def end(stream):
    require(next(stream, None) is None, "trailing data")


def cone(stream, pairs, path, stats):
    """Choose one negative row from each disjunction. Refute each branch."""
    i = next(stream)
    if i:
        require(1 <= i <= len(pairs), "pair index")
        stats["branches"] += 1
        for r in pairs[i-1]:
            cone(stream, pairs, [r]+path, stats)
    else:
        stats["dependencies"] += 1
        s = [0, 0, 0]
        k = next(stream)
        require(1 <= k <= 4, "dependency length")
        for _ in range(k):
            j, w = next(stream), next(stream)
            require(0 <= j < len(path) and w > 0, "dependency entry")
            s = [x+w*y for x, y in zip(s, path[j])]
        require(s == [0, 0, 0], "strict inequalities cannot sum to zero")


def read(line):
    data = line.split()
    return data[0], map(int, data[1:])


class Auditor:
    def __init__(self, stream):
        self.stream = iter(stream)
        self.modulus = 0
        self.live = set()
        self.stats = Counter()
        self.axes = set()

    def change(self, q):
        require(q in (144, 432) and q > self.modulus, "resolution")
        m = self.modulus
        if m:
            require(q % m == 0, "incompatible resolutions")
        self.live = {(x, y) for x in range(1, q, 4) for y in range(1, q, 2)
                     if not m or (x % m, y % m) in self.live}
        self.modulus = q
        self.stats[f"candidates at {q}"] = len(self.live)

    def jump(self, A, B, target=None):
        image(A, B)
        q = self.modulus
        for x, y in projections(q, B):
            if normal(q, x, y) in self.live:
                require((x, y) == target, "unresolved projection")
        self.stats["jumps"] += 1

    def exclude(self, A):
        op, args = read(next(self.stream))
        if op == "I":
            self.jump(A, matrix(args))
        elif op == "P":
            p, s = next(args), next(args)
            require(p in (2, 3) and 0 <= s <= p, "split")
            self.stats["splits"] += 1
            for j in range(p):
                if s == p:
                    F = ((1, 0, 0), (0, 1, 0), (j, 0, p))
                else:
                    F = ((1, 0, 0), (j, p, s), (0, 0, 1))
                self.exclude(mul(A, F))
        elif op == "G":
            self.stats["covers"] += 1
            pairs = []
            for _ in range(next(args)):
                B = matrix(args)
                image(A, B)
                pairs.append(B[1:])
            cone(args, pairs, [], self.stats)
        else:
            raise ValueError("unknown elimination")
        end(args)

    def cycle(self, n):
        q = self.modulus
        require(n > 0, "cycle length")
        path = []
        P, h, last = ID, 1, None
        for _ in range(n):
            op, args = read(next(self.stream))
            require(op == "J", "cycle step")
            src, dst = (next(args), next(args)), (next(args), next(args))
            require(src in self.live and (last is None or src == last), "cycle order")
            B, k, R = matrix(args), next(args), matrix(args)
            end(args)
            A = cell(q, *src)
            self.jump(A, B, dst)
            require(k > 0 and mul(R, A) == mix(k, B, 0, ID), "rational transition")
            P, h = mul(R, P), k*h
            last = dst
            path.append(src)
        require(last == path[0], "closed path")
        op, args = read(next(self.stream))
        require(op == "A", "cycle axis")
        d, T, c = next(args), matrix(args), next(args)
        x, y = vector(args), vector(args)
        end(args)
        require(d > 0 and c % d != 0, "nonintegral recurrence")
        require(mix(d, P, -h, T) == ((0,)*3,)*3, "cycle product")
        K = mix(1, T, -d, ID)
        F = mix(1, mix(1, mul(T, T), -c, T), d*d, ID)
        require(mul(F, K) == ((0,)*3,)*3, "recurrence")
        require(any(any(cross(r, s)) for r in K for s in K), "kernel dimension")
        require(gcd(*x) == 1 and all(sum(a*b for a, b in zip(x, r)) == 0 for r in K),
                "primitive fixed direction")
        N = norm(x)
        self.axes.add(N)
        if N % 120 == 47:
            require(norm(y) == N and gcd(*y) == 1, "axis witness")
            require(y[0] % 2 == 1 and y[1] % 6 == 1 and y[2] % 10 == 3
                    and y[1] <= 1 and y[2] <= 3,
                    "ordinary polygonal witness")
        self.stats["cycles"] += 1
        self.stats["cycle cells"] += len(path)
        self.live.difference_update(path)

    def run(self):
        for row in self.stream:
            op, args = read(row)
            if op == "B":
                q, x, y = next(args), next(args), next(args)
                if q != self.modulus:
                    self.change(q)
                require((x, y) in self.live, "invalid cell")
                self.exclude(cell(q, x, y))
                self.live.remove((x, y))
                self.stats[f"eliminations at {q}"] += 1
            elif op == "C":
                self.cycle(next(args))
            else:
                raise ValueError("unknown row")
            end(args)
        require(self.modulus > 0 and not self.live, "remaining cells")
        return self.stats


if __name__ == "__main__":
    p = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificate.txt")
    with p.open() as data:
        test = Auditor(data)
        for name, value in sorted(test.run().items()):
            print(f"{name} = {value}")
        print("fixed norms =", sorted(test.axes))
        print("all cells checked")
