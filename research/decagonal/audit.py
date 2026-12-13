"""Independent integer replay of the prime certificates in Reduction.lean.

This reads the submitted tables. It reconstructs primitive directions modulo
p**e from products, so it need not trust a supplied map of path indices.
"""
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import re

SOURCE = Path(__file__).with_name("Reduction.lean").read_text()
CASES = {
    3: [(1, 1)], 7: [(2, 1)], 11: [(1, 1)], 13: [(2, 2), (3, 3)],
    17: [(1, 1)], 19: [(1, 1)], 23: [(2, 1)], 31: [(1, 1)],
    37: [(1, 1), (2, 1)], 43: [(1, 1)], 47: [(1, 1)],
    53: [(1, 1), (2, 1), (2, 2)], 71: [(1, 1)]
}
A, B = (1, 2, 2), (0, 0, 2)
BASE = (((3, -4, 0), (-4, -3, 0), (0, 0, 5)),
        ((3, 0, -4), (-4, 0, -3), (0, 5, 0)),
        ((3, 4, 0), (-4, 3, 0), (0, 0, 5)))


def scale(k, v):
    return tuple(k*a for a in v)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def det(u, v, w):
    return sum(u[i]*(v[(i+1) % 3]*w[(i+2) % 3]-v[(i+2) % 3]*w[(i+1) % 3])
               for i in range(3))


def apply(M, v):
    return tuple(dot(r, v) for r in M)


def multiply(M, N):
    return tuple(apply(tuple(zip(*N)), r) for r in M)


TURN = [W for x, y, z in BASE for W in ((x, y, z), (scale(-1, x), scale(-1, y), z))]


def field(n, i, bits=7):
    return (n >> (bits*i)) & ((1 << bits)-1)


def read(name):
    return SOURCE.split("private def "+name+" ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0].strip()


def read_index(body):
    head, rest = body.split("[", 1)
    values, tail = rest.split("]", 1)
    kind, left, right = head.split()
    L, R = int(left, 0), int(right, 0)
    rows = [int(h, 0) for h in values.split(",") if h.strip()]
    if kind == "sparse":
        fst, snd, cols, data = (int(x, 0) for x in tail.split())
    else:
        assert kind == "plain"

    def lookup(i, j, bits):
        a, b = field(L, i, 12), field(R, j, 12)
        if not a or not b:
            return 0
        if kind == "sparse":
            c, offset = divmod(field(snd, b, 16), 256)
            k = field(data, field(fst, a, 8)*cols+c, 12)
            if not k:
                return 0
            b = k+offset
        return field(rows[a-1], b-1, bits)
    return lookup


def certificate(name):
    text = read(name)
    bits = int(text.split(",", 1)[0][1:])
    yes, rest = text.split("if a then", 1)[1].split(" else\n")
    no, points = rest.split("),\n   [")
    access = {A: read_index(yes), B: read_index(no)}
    axes = []
    for x, y in re.findall(r"⟨⟨([^⟩]*)⟩,⟨([^⟩]*)⟩⟩", points):
        v, w = (tuple(map(int, s.split(","))) for s in (x, y))
        assert dot(v, w) == 1
        axes.append(v)
    return lambda x, i, j: access[x](i, j, bits), axes


def audit(p, levels):
    assert all(p % q for q in range(2, isqrt(p)+1))
    size = p+1
    prefix, pages = read(f"b{p}").split("[")
    n, u, v, keys, skip = map(lambda a: int(a, 0), prefix.split()[1:])
    assert n == p and (u*u+v*v+1) % p == 0
    pages = [int(x) for x in pages.split("]")[0].split(",")]
    assert len(pages) == size
    T = int(read(f"t{p}"), 0)

    def primitive(x, q):
        z = next(a for a in x if a % p)
        return tuple(a*pow(z, -1, q) % q for a in x)

    def line(M, q):
        r = next(x for x in M if any(a % p for a in x))
        return primitive(r, q)

    base = {}
    for i, t in enumerate(pages):
        w = t >> 20
        assert w < size and field(keys, w) == i
        h, k = (1, w-1) if w else (0, 1)
        D = (-(h*h+k*k), u*(h*h-k*k)+2*v*h*k, v*(k*k-h*h)+2*u*h*k)
        a, x, y, z = (field(t, j, 5)-16 for j in range(4))
        assert a*a+x*x+y*y+z*z == p
        M = ((p-2*(y*y+z*z), 2*(x*y-a*z), 2*(x*z+a*y)),
             (2*(x*y+a*z), p-2*(x*x+z*z), 2*(y*z-a*x)),
             (2*(x*z-a*y), 2*(y*z+a*x), p-2*(x*x+y*y)))
        assert line(M, p) == primitive(D, p)
        assert det(*M) == p**3
        assert all(dot(r, s) == (p*p if j == k else 0)
                   for j, r in enumerate(M) for k, s in enumerate(M))
        base[i] = M
    assert len({line(M, p) for M in base.values()}) == size
    ranks, support, transport = {}, {}, {}
    total = 0
    for e in range(1, max(max(t) for t in levels)+1):
        q = p**e
        if e == 1:
            mats = base
        else:
            table = int(read(f"u{p}_{e}"), 0)
            mats = {i*size+j: multiply(N, M) for i, M in ranks[e-1].items()
                    for j, N in base.items() if j != field(skip, i % size)}
        ranks[e] = mats
        ids = {line(M, q): i for i, M in mats.items()}
        assert len(ids) == len(mats) == size*p**(e-1)
        for x in (A, B):
            support[e, x] = [i for i, M in mats.items() if
                             (dot(M[0], x)**2-4*q*q) % 5 and
                             (e == 1 or i//size in support[e-1, x])]
        for i in set(support[e, A]+support[e, B]):
            direction = line(mats[i], q)
            for k, W in enumerate(TURN):
                b = ids[primitive(apply(W, direction), q)]
                if e == 1:
                    assert b == field(T, size*k+i)
                else:
                    a, j = divmod(i, size)
                    assert b == transport[e-1, k, a]*size+field(table, size*(6*a+k)+j)
                transport[e, k, i] = b

    old = None
    for j, (l, r) in enumerate(levels):
        name = f"c{p}" + (f"x{j}" if len(levels) > 1 else "")
        label, axes = certificate(name)
        final = j == len(levels)-1
        vertices = set()
        for x in (A, B):
            for i, z in product(support[l, x], support[r, x]):
                if p != 3 and i//size**(l-1) == z//size**(r-1):
                    continue
                if old is not None and (x, i//size**(l-l0), z//size**(r-r0)) not in old:
                    continue
                vertices.add((x, i, z))
        old = {s for s in vertices if label(*s) >= 64}
        for s in vertices:
            x, i, z = s
            value = label(*s)
            assert value > 0
            if value >= 64 and final:
                v = axes[value-64]
                n = dot(v, v)
                if p == 3:
                    assert n % 40 != 9
                else:
                    assert n <= 40000000009 or n % 120 != 49
                assert det(BASE[0][0], BASE[1 if x == A else 2][0], v) % 5
            for side in (0, 1):
                k = 0 if not side else 2 if x == A else 4
                survivors = 0
                for turn, y in [(k, A), (k+1, A), (k, B)]:
                    t = y, transport[l, turn, i], transport[r, turn, z]
                    dest = label(*t)
                    if value < 64 and value % 2 == side:
                        assert dest < value
                    if value >= 64 and dest >= 64 and final:
                        survivors += 1
                        w = axes[dest-64]
                        assert apply(TURN[turn], v) in (scale(5, w), scale(-5, w))
                if value >= 64 and final:
                    assert survivors == 1
        print(f"p={p:2d}  depths {l},{r}  {len(vertices):6d} states  {len(old):4d} survivors")
        l0, r0 = l, r
        total += len(vertices)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = sum(audit(p, levels) for p, levels in CASES.items())
    print(total, "states checked")
    missed = Fraction(1, 3)*prod(Fraction(p+1, 2*p) for p in CASES if p != 3)
    print("Fraction of classes covered:", 1-missed, f"({1-float(missed):.9%})")
