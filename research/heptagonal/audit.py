"""Independent integer checks for the finite certificates in the A255916 proofs.

Run with Python 3.10 or later. No imports from the search code or from Lean.
A failed test raises an error even when run with python -O.
"""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import re

HERE = Path(__file__).resolve().parent
SHAPES = [(1, 0, 0), (1, -1, 1), (1, -1, -1)]
THREE = [
    ((1, 1, 0), ((1, -8, 0), (-1, -1, 0), (0, 0, -3))),
    ((0, 1, 1), ((3, 2, -4), (0, -1, 8), (0, -1, -1))),
    ((0, 1, -1), ((3, 2, 4), (0, -1, -8), (0, -1, 1))),
]
ROWS = [(0, 1, 1), (-1, 8, 4), (-1, -8, -4)]
BASIS = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def require(test, *context):
    if not test:
        raise ValueError(context)


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def norm(v):
    x, y, z = v
    return x * x + x * y + 9 * y * y + 70 * z * z


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def wedge(v, w):
    return tuple(v[i] * w[j] - v[j] * w[i] for i, j in combinations(range(3), 2))


def cross(v, w):
    a, b, c = wedge(v, w)
    return c, -b, a


def mat(M, v):
    return tuple(dot(row, v) for row in M)


def scale(c, v):
    return tuple(c * x for x in v)


def proj(v, q):
    for a in v:
        if a % q:
            s = pow(a, -1, q)
            return tuple(x * s % q for x in v)
    raise ValueError(("zero point", v, q))


def projective(q):
    for i in range(3):
        for tail in product(range(q), repeat=2 - i):
            yield (0,) * i + (1,) + tail


def split(q, v):
    return pow(-2 * norm(v), (q - 1) // 2, q) == 1


def entries(text, heading):
    body = text.split(heading + " :", 1)[1].split("\n\n", 1)[0]
    return [tuple(map(int, xs)) for xs in re.findall(r"⟨(-?\d+),(-?\d+),(-?\d+)⟩", body)]


def moves(text, q):
    values = entries(text, f"def moves{q}")
    require(len(values) == 4 * (q + 1), "number of rows", q, len(values))
    actions = [(values[i], tuple(values[i+1:i+4])) for i in range(0, len(values), 4)]
    require(len({proj(d, q) for d, _ in actions}) == q + 1, "planes", q)
    for d, M in actions:
        check_matrix(q, d, M)
    return actions


def check_matrix(q, d, M):
    # A quadratic form is determined by its values on this six-point set.
    probes = BASIS + [tuple(a + b for a, b in zip(v, w)) for v, w in combinations(BASIS, 2)]
    for v in probes:
        require(norm(mat(M, v)) == q * q * norm(v), "isometry", q, d, M)
    for row in M:
        require(all(x % q == 0 for x in wedge(d, row)), "integrality", q, d, row)
    a, b, _ = M
    require(b[2] % 2 == 0, "parity", q, M)
    if b[1] % 2:
        require(a[1] % 2 == a[2] % 2 == 0, "parity of x", q, M)
    else:
        require((2 * a[0] + b[0]) % q, "axial image", q, M)


def good(M, b):
    return M[1][1] % 2 and dot(M[0], b) % 3


def admits(q, actions, b, v):
    return all(dot(d, v) % q or good(M, b) for d, M in actions)


def gram_shapes():
    leading = {2 * i * i % 70 for i in range(70)} & set(range(1, 23))
    require(leading == {2, 8, 18, 22}, "leading", leading)
    found = []
    for a in sorted(leading):
        for t in range(1, 11):
            if 3 * a * a > 140 * t or 3 * t * t > 16 * a:
                continue
            for h in range(-(t // 2), t // 2 + 1):
                u, r = divmod(4 * a + h * h, t)
                if r:
                    continue
                for e, f in product(range(-(a // 2), a // 2 + 1), repeat=2):
                    b, i = divmod(35 * t + f * f, a)
                    c, j = divmod(35 * u + e * e, a)
                    d, k = divmod(35 * h + e * f, a)
                    if i == j == k == b % 2 == c % 2 == 0:
                        found.append((a, b, c, d, e, f))
    require(sorted(found) == [(2, 18, 140, 0, 0, f) for f in [-1, 1]], "Gram forms", found)
    print("The two reduced Gram matrices differ only in the sign of f.")


def square_case(text):
    P, Q = moves(text, 11), moves(text, 17)
    for p, R in ((11, P), (17, Q)):
        for v in projective(p):
            if split(p, v):
                require(sum(not dot(d, v) % p for d, _ in R) == 2, "plane count", p, v)
    b = SHAPES[1]

    def passes(a):
        return admits(17, Q, b, a) and sum(
            bool(good(T, b)) and admits(17, Q, mat(T, b), mat(T, a)) for d, T in P
        ) >= 2

    remaining = [a for a in projective(17) if split(17, a) and passes(a)]
    require(remaining == [(0, 1, 0)], "surviving points modulo 17", remaining)
    for x, y, z in remaining:
        for s in (1, -1):
            require(not passes((x - 8 * y, -x - y, 3 * s * z)), "reflection")
    for p, u, v, w in ((11, 3, 1, 1), (17, 1, 2, 1)):
        require(21*u*u + 280*v*v + 15*w*w == 4*p*p and u % 2 == 1, "exception", p)
    print("The prime-square test leaves (0,1,0) modulo 17, removed by the reflection.")


def check_axes(q, W):
    lines = {}
    for a in W:
        x, y, z = a
        require(gcd(*a) == 1, "primitive axis", q, a)
        require(x % 2 or (not y % 2 and z % 2) or any(
            norm(a) % t == 0 and (x % t or z % t) for t in (5, 7)
        ), "axis obstruction", q, a)
        lines.setdefault(proj(a, q), set()).add(a)
    for a in W:
        x, y, z = a
        ok = []
        for i, (d, T) in enumerate(THREE):
            if dot(d, a) % 3:
                continue
            b = mat(T, a)
            U = lines.get(proj(b, q), ())
            if U and all(b == scale(3, u) or b == scale(-3, u) for u in U):
                ok.append(ROWS[i])
        require(any(dot((z, -y, x), cross(r, s)) % 3 for r, s in combinations(ok, 2)),
                "rank of the two lifts", q, a, ok)


def single_prime(text, q):
    require(prime(q) and q > 7, "auxiliary prime", q)
    Q = moves(text, q)
    W = entries(text, f"def axes{q}")
    check_axes(q, W)
    table_text = text.split(f"def table{q} :", 1)[1].split("\n\n", 1)[0]
    pieces = re.findall(r"\(0x([a-f0-9]+) <<< (\d+)\)", table_text)
    require(pieces, "table encoding", q)
    table = sum(int(data, 16) << int(shift) for data, shift in pieces)
    paired = int(re.search(rf"descendTest {q} table{q} (\d+) moves{q}", text).group(1))
    lines = {(proj(w, 3), proj(w, q)) for w in W}

    def cell(v):
        x, y, z = proj(v, q)
        i = y if x else q if y else q + 1
        if i == q + 1:
            z = 0
        j = i * ((q + 1) // 2) + min(z, q-z)
        data = (table >> (20*j)) & 0xfffff
        indices = [(data >> k) & 255 for k in (4, 12)]
        return data & 15, [i ^ 1 if 2*z > q and i < paired else i for i in indices]

    require(all(cell(w)[0] == 15 for w in W), "terminal heights", q)
    counts = [0, 0, 0]
    for a in projective(q):
        if not split(q, a):
            continue
        h, indices = cell(a)
        active = [Q[i] for i in indices]
        require(len(set(indices)) == 2 and all(dot(d, a) % q == 0 for d, _ in active),
                "plane indices", q, a, indices)
        for b in SHAPES:
            if not admits(q, active, b, a):
                counts[0] += 1
            elif any(dot(d, b) % 3 == 0 and cell(mat(T, a))[0] < h for d, T in THREE):
                counts[1] += 1
            else:
                require((proj(b, 3), a) in lines, "unaccounted point", q, a, b, h)
                counts[2] += 1
    require(sum(counts) == 3*q*(q+1)//2, "projective point count", q, counts)
    print(f"{q:>4}   {counts[0]:>7}   {counts[1]:>7}   {counts[2]:>7}   {len(W):>7}")


def local(text):
    for i, (d, M) in enumerate(THREE):
        check_matrix(3, d, M)
        for a, b in product(BASIS, repeat=2):
            image = wedge(mat(M, a), mat(M, b))
            require(image[2 if i == 0 else 0] == 3 * dot(ROWS[i], wedge(a, b)),
                    "exterior product", d, a, b)
    primes = list(map(int, re.search(r"def auxiliaryPrimes .*? := \[([0-9, ]+)\]", text).group(1).split(",")))
    require(len(set(primes)) == len(primes), "duplicate primes")
    print("   q    direct    lower    on line      axes")
    for q in primes:
        single_prime(text, q)
    period = prod(primes)
    remaining = prod((q + 1) // 2 for q in primes)
    coverage = 1 - Fraction(remaining, period)
    print(f"Modulus {period:,}. Remaining classes {remaining:,}.")
    print(f"Coverage by these congruences {coverage} ({float(coverage):.9%}).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=HERE)
    args = parser.parse_args()
    gram_shapes()
    square_case((args.dir / "SquareProof.lean").read_text())
    local((args.dir / "Squarefree.lean").read_text())


if __name__ == "__main__":
    main()
