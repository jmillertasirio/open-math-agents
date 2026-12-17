"""Check the large-input computation in reverse with half-open intervals.

This script does not import large.py. It walks from the two outer ends to
the stable layers and uses rational capacities and a binary search.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import gcd
from pathlib import Path

U0 = 3**67
T0 = 2**200
P3 = 3**126


def room(p, a, b, left):
    two = 2**32 if left else 2**a
    three = 3 ** (b + 1) if left else 2**32
    return Fraction(p * p, 2) * (1 - Fraction(1, two)) * (1 - Fraction(1, three))


def distance(p, a, b, left, L, H):
    v = room(p, a, b, left)
    lo, hi = 0, L + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if H * H - (H - m) ** 2 <= v:
            lo = m
        else:
            hi = m
    return lo


def without(bands, s, t):
    for a, b in bands:
        if a < min(s, b):
            yield a, min(s, b)
        if max(a, t) < b:
            yield max(a, t), b


def conditions(b, left, L, H):
    a = 0 if left else 2
    p = (1 << a) * 3**b
    while room(p, a, b, left) < H**2:
        a += 1
        p += p
    assert H < p <= 8 * L
    bands = [(0, p - L + 1)]
    for j in range(1, 5):
        if a - j < (0 if left else 2):
            break
        q = p >> j
        D = distance(q, a - j, b, left, L, H)
        assert D < q
        # Delete the last D-1 residues of each period q.
        if D >= 2:
            for t in range(q, p + 1, q):
                bands = list(without(bands, t - D + 1, t))
    return p, bands


def backward(left, L, H):
    inds = range(67) if left else range(126, 0, -1)
    edges = [conditions(i, left, L, H) for i in inds]
    p0 = U0 if left else 1 << (L.bit_length() - 1)
    assert H // 78 < p0 <= L
    edges.append((p0, [(0, H // 78 + 1)]))
    final, bands = edges[0]
    rows = {(a, b, 0) for a, b in bands}
    q = final
    for p, bands in edges[1:]:
        # Write next = previous + delta. At this point shift = final - next.
        g = gcd(q, p)
        prev = set()
        assert p % g == q % g == 0
        for delta in range(g - p, q, g):
            for a, b, shift in rows:
                for x, y in bands:
                    start, end = max(x, a - delta), min(y, b - delta)
                    if start < end:
                        prev.add((start, end, shift + delta))
        q, rows = p, prev
    return final, rows


def dyadic():
    triples = set()
    for k in range(32, 64):
        L, H = k * U0 // 32, -(-(k + 1) * U0 // 32)
        p, rows = backward(True, L, H)
        assert (1 << 690) % p == 0
        shifts = {s for _, _, s in rows}
        for x in shifts:
            for y in shifts:
                for j in range(1, 6):
                    if j % 3:
                        F = j * p - 3 * (x + y)
                        if 6 * L <= F <= 6 * 79 * H // 78:
                            triples.add((F, x, p))
    return triples


def ternary():
    caps = {}
    for k in range(32, 96):
        L, H = k * T0 // 32, (k + 1) * T0 // 32
        p, rows = backward(False, L, H)
        assert p % (2 * P3) == 0
        for a, b, x in rows:
            for c, d, y in rows:
                # [a,b) and [c,d) admit differences from c-b+1 to d-a-1.
                first = max(1, c - b + 1)
                # V+y-x ranges over odd multiples of P3 strictly inside (-p,p).
                v0 = first + (x - y + P3 - first) % (2 * P3)
                for V in range(v0, d - a, 2 * P3):
                    if abs(V + y - x) < p and V & 1:
                        cap = 1 + H // 78 - V
                        assert cap > 0
                        if (V, x) not in caps or cap > caps[V, x]:
                            caps[V, x] = cap
    return caps


def compute():
    terms = ternary()
    pairs = dyadic()
    print(len(pairs), "dyadic records,", len(terms), "ternary records")
    out = set()
    for (V, z), cap in terms.items():
        for F, x, p in pairs:
            # Start with the ternary congruence and lift it modulo the power of two.
            start = (-F * z) % P3
            h = (3 * V * x - start) * pow(P3, -1, p) % p
            r = start + h * P3
            while r < F * cap:
                assert not (r + F * z) % P3 and not (r - 3 * V * x) % p
                out.add((F, V, r))
                r += P3 * p
    return out


def check(path):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cert = {}
    for line in path.read_text(encoding="ascii").splitlines():
        F, V, R, c = map(int, line.split())
        assert (F, V, R) not in cert
        assert 0 < c and gcd(6, c) == 1 and (1 << 202) * c * c <= 1 << 800
        assert V % c == R % c == 0 and gcd(c, F) == 1
        cert[F, V, R] = c
    remaining = compute()
    if remaining != set(cert):
        raise ValueError("Certificate and reverse computation differ")
    print("Verified all", len(remaining), "triples by reverse traversal")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("triples", type=Path)
    check(parser.parse_args().triples)
