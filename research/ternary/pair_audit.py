"""Independent arithmetic checks for the prime pairs in ElevenReduction.lean.

The computations below use projective points. Lean checks separate tables
using coordinates with the first entry 0 or 1. No Lean output is needed.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, prod


def require(test, *detail):
    if not test:
        raise ValueError(*detail)


def F(x, y, z):
    return 11*(x*x+y*y)+3*z*z


def G(x, y, z):
    return 22*(x*x+x*y+y*y)+z*z


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def apply(A, v):
    return tuple(dot(row, v) for row in A)


def multiply(A, B):
    return tuple(tuple(dot(row, col) for col in zip(*B)) for row in A)


def inner(Q, u, v):
    return (Q(*(x+y for x, y in zip(u, v)))-Q(*u)-Q(*v))//2


def vectors(Q, n):
    # Both forms dominate 11(x^2+y^2). Recover z from an exact square.
    a = 3 if Q == F else 1
    r = isqrt(n//11)
    for x, y in product(range(-r, r+1), repeat=2):
        t = n-Q(x, y, 0)
        if t < 0:
            continue
        z = isqrt(t//a)
        if a*z*z == t:
            yield x, y, z
            if z:
                yield x, y, -z


def normalize(p, v):
    s = pow(next(x for x in v if x % p), -1, p)
    return tuple(x*s % p for x in v)


def planes(p, Q):
    """Enumerate integral similitudes G -> Q of multiplier p^2."""
    rows = {}
    long = list(vectors(Q, 22*p*p))
    for w in vectors(Q, p*p):
        short = [v for v in long if inner(Q, v, w) == 0]
        for u, v in product(short, repeat=2):
            if inner(Q, u, v) != 11*p*p:
                continue
            A = tuple(zip(u, v, w))
            normals = {normalize(p, t) for t in A if any(x % p for x in t)}
            if not normals:
                continue
            require(len(normals) == 1, A)
            normal = normals.pop()
            rows.setdefault(normal, A)
    return rows


def points(p):
    yield from ((1, y, z) for y, z in product(range(p), repeat=2))
    yield from ((0, 1, z) for z in range(p))
    yield 0, 0, 1


@cache
def data(p):
    to_F, to_G = planes(p, F), planes(p, G)
    require(len(to_F)+len(to_G) == p+1 and not to_F.keys() & to_G.keys(), p)
    avoid = {}
    for v in points(p):
        if any(dot(c, v) % p == 0 for c in to_F):
            continue
        norm = -3*G(*v) % p
        if pow(norm, (p-1)//2, p) not in (0, 1):
            continue
        options = [A for c, A in to_G.items() if dot(c, v) % p == 0]
        require(len(options) == 1+(norm != 0), p, v)
        avoid[v] = options
    return avoid


def orbit(p, q, v):
    x, y, z = v
    forms = [x, y, -x-y]
    return {(normalize(p, w), normalize(q, w))
            for i, j in product(range(3), repeat=2) if i != j
            for w in ((forms[i], forms[j], z), (forms[i], forms[j], -z))}


def check(p, q, allow_p_zero, allow_q_zero, axes):
    U = {x: moves for x, moves in data(p).items() if allow_p_zero or G(*x) % p}
    V = {y for y in data(q) if allow_q_zero or G(*y) % q}
    left = {(x, y) for x in U for y in V
            if all(normalize(q, apply(A, y)) in V for A in U[x])}
    expected = set()
    if p == 7 and axes:
        expected = {(x, (0, 0, 1)) for x in U}
    else:
        for v in axes:
            expected |= orbit(p, q, v)
    require(left == expected, (p, q), left ^ expected)
    print(f"({p:2d}, {q:2d})   {len(U)*len(V):4d} candidates, {len(left):2d} after one step")


def traces():
    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    for p, t, v, T, V in [
        (17, -16, (1, 1, -3),
         ((0, 5, -4), (17, 6, 2), (0, -66, -5)),
         ((0, 1, 0), (1, 0, 0), (0, 0, 1))),
        (19, -14, (1, 0, -2),
         ((11, 3, -4), (8, -3, 4), (-44, -88, -3)),
         ((-1, -1, 0), (0, 1, 0), (0, 0, -1))),
    ]:
        W = multiply(multiply(V, T), V)
        require(multiply(T, W) == tuple(tuple(p*p*x for x in row) for row in E))
        require(apply(T, v) == tuple(p*x for x in v))
        require(gcd(t, p) == 1 and gcd(G(*v), 24) > 1)
        for e in E:
            w = tuple(a+b-t*c for a, b, c in zip(apply(T, e), apply(W, e), e))
            require(w == tuple(w[0]*x for x in v), w)
        print(f"Trace {t}/{p}, axis {v} of G-norm {G(*v)}")


def coverage():
    primes = [5, 7, 13, 17, 19, 23, 31, 37]
    modulus = prod(primes)
    require(gcd(modulus, 264) == 1)
    # 0 = zero, 1 = nonzero square, 2 = nonsquare.
    hist = []
    for p in primes:
        residues = {x*x % p for x in range(1, p)}
        hist.append(Counter(0 if j == 0 else 1 if -3*j % p in residues else 2
                            for j in range(p)))
    remaining = [0, 0]
    for pattern in product(range(3), repeat=len(primes)):
        c = dict(zip(primes, pattern))
        count = prod(h[b] for h, b in zip(hist, pattern))
        if c[5] != 2 or c[7] == 1:
            continue
        if c[7] == 0:
            if c[17] == c[23] == 2 and all(c[p] != 1 for p in (13, 19, 31, 37)):
                remaining[0] += count
        elif (c[23] == 2 or c[17] == c[37] == 2) and not (c[13] == c[31] == 1):
            if sum(c[p] == 1 for p in (17, 19, 23, 31, 37)) <= 1:
                remaining[1] += count
    fraction = Fraction(modulus-sum(remaining), modulus)
    require(remaining == [3745280, 123648540], remaining)
    print(f"Period {modulus:,}, classes left {remaining}")
    print(f"Covered by the congruences alone: {fraction} ({float(fraction):.8%})")


if __name__ == "__main__":
    axis = (0, 0, 1)
    mixed = (1, 1, 0)
    for p, q in [(17, 23), (17, 7), (23, 7), (23, 37)]:
        check(p, q, True, True, [])
    for q in [13, 19, 31, 37]:
        check(7, q, True, False, [axis])
    for p, q, axes in [
        (13, 31, [axis, mixed]), (17, 19, []), (17, 31, []),
        (19, 31, [axis, mixed]), (23, 19, [mixed]), (23, 31, [mixed]),
        (17, 37, [(1, 1, -3)]), (19, 37, [axis, (1, 0, -2)]),
        (31, 37, [axis]),
    ]:
        check(p, q, False, False, axes)
    traces()
    coverage()
