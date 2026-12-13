"""Independent integer checks for the four classifiers and all seven finite sweeps."""

from pathlib import Path
import re
from math import isqrt

HERE = Path(__file__).resolve().parent


def require(condition, *msg):
    if not condition:
        raise ValueError(*msg)


def classify(A, B, k):
    disc = A*A*B
    minors = {r*r % B for r in range(B)}
    starts = {k*r*r % A for r in range(A)}
    rows = set()
    # Loop over a, T, f, H, e in that order. The analytic bounds are
    # used directly, independently of the constant limits in the Lean table.
    a = 1
    while 27*a**3 <= 64*disc:
        if a % A in starts:
            for T in range(A, isqrt(4*a*disc//3)+1, A):
                if T % B not in minors or 3*a*a > 4*T:
                    continue
                for f in range(-(a//2), a//2+1):
                    b, rem = divmod(T+f*f, a)
                    if rem:
                        continue
                    for H in range(-(T//2), T//2+1):
                        U, rem = divmod(a*disc+H*H, T)
                        if rem or U % A or U % B not in minors:
                            continue
                        for e in range(-(a//2), a//2+1):
                            c, cr = divmod(U+e*e, a)
                            d, dr = divmod(H+e*f, a)
                            if cr or dr:
                                continue
                            require(a*b*c+2*d*e*f-a*d*d-b*e*e-c*f*f == disc)
                            rows.add((a, b, c, d, e, f))
        a += 1
    expected = {(*sorted((A, A, B)), 0, 0, 0)}
    if A in (5, 3):
        expected.update((2, A, 8, 0, s, 0) for s in (-1, 1))
    if A == 11:
        expected.update((1, 22, 22, 11*s, 0, 0) for s in (-1, 1))
    require(rows == expected, (A, B), rows, expected)
    print(f"A = {A:2d}, B = {B}, determinant {disc:3d}  {sorted(rows)}")


def poly(k, i):
    return ((k-2)*i*i - (k-4)*i)//2


def bands(k, m):
    source = (HERE / f"Band{k}{m}.lean").read_text()
    blocks = re.findall(r"exact sweep (.*?)\(by decide \+kernel\)", source, re.S)
    start = 0
    for statement in blocks:
        a, c, b, s, r, x, j, d = map(int, re.findall(r"\([a-z]:=(\d+)\)", statement))
        require((a, c) == (k, m) and start == b+s and r > s, statement)
        start = b+r
        small = 0
        for y in range(x+1):
            small |= 1 << poly(k, -y)
        full = 0
        for z in range(-j, j+1):
            full |= small << poly(m, z)
        full &= (1 << d)-1
        bits = full
        for row in range(b, start):
            width = poly(k, row+1) - poly(k, row)
            if row >= b+s:
                low = (1 << width)-1
                require(bits & low == low, k, m, row)
            bits = full | (bits >> width)
    last = poly(k, start) - 1
    require(last >= 10**9, k, m, last)
    print(f"({k}, {m:2d})  {len(blocks):2d} blocks, ending at {last:,}")
    return len(blocks)


if __name__ == "__main__":
    for row in [(7, 3, 5), (5, 3, 2), (3, 5, 2), (11, 3, 1)]:
        classify(*row)
    total = sum(bands(*pair) for pair in [
        (5, 13), (5, 10), (5, 7), (5, 9), (6, 5), (6, 7), (7, 5)
    ])
    print(f"All four lists and {total} blocks passed.")
