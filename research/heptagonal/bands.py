"""Replay all six finite checks, or get a witness for a single index.

Only the interval parameters are read from the Lean file. The plaintext
identities and coverage are recomputed here with Python integers.
"""

from argparse import ArgumentParser
from pathlib import Path
from math import gcd
import re

HERE = Path(__file__).resolve().parent
PROGRESSIONS = {(a, b): (21*a*a + 15*b*b)//4 + 70
                for a in (1, 3) for b in (1, 3, 5)}
PARAMS = re.compile(
    r"exact sweep \(r:=(true|false)\) \(a:=(\d+)\) \(m:=(\d+)\) "
    r"\(b:=(\d+)\) \(s:=(\d+)\) \(i:=(\d+)\) \(x:=(\d+)\) "
    r"\(j:=(\d+)\) \(d:=(\d+)\)")


def require(test, *context):
    if not test:
        raise ValueError(context)


def index(i, oriented):
    return i if oriented else (i+1)//2 if i % 2 else -(i//2)


def octagon(i, oriented):
    t = index(i, oriented)
    return t*(3*t-2)


def second(b, y):
    return y*(7*y-b)//2


def third(a, z):
    return z*(5*z-a)//2


def blocks(source):
    out = {k: [] for k in PROGRESSIONS}
    for flag, *rest in PARAMS.findall(source):
        a, b, start, skip, length, y, z, size = map(int, rest)
        require((flag == "true") == ((a, b) == (3, 5)), a, b, flag)
        out[a, b].append((start, skip, length, y, z, size))
    for ab, L in out.items():
        last = 0
        for start, skip, length, y, z, size in L:
            require(start + skip == last < start + length, "interval boundary", ab, last)
            last = start + length
        require(octagon(last, ab == (3, 5)) > 10**9, "upper bound", ab, last)
    return out


def verify(segments):
    roots = {k*k % 210 for k in range(210) if gcd(k, 210) == 1}
    require(roots == {v % 210 for v in PROGRESSIONS.values()}, "progressions")
    for (a, b), intervals in segments.items():
        oriented = (a, b) == (3, 5)
        for base, skip, steps, y, z, bits in intervals:
            one = 0
            for j in range(y+1):
                one |= 1 << second(b, index(j, oriented))
            two = 0
            for k in range(-z, z+1):
                two |= one << third(a, k)
            two &= (1 << bits)-1
            mask = 0
            prior = octagon(base, oriented)
            for t in range(base, base + steps):
                left = octagon(t, oriented)
                mask = (mask >> (left-prior)) | two
                prior = left
                if t < base + skip:
                    continue
                gap = octagon(t+1, oriented) - left
                require(gap > 0, "interval length", a, b, t)
                missing = ((1 << gap)-1) & ~mask
                if missing:
                    bad = left + (missing & -missing).bit_length() - 1
                    raise ValueError(("missing", a, b, bad))
        top = octagon(base + steps, oriented) - 1
        print(f"210n + {PROGRESSIONS[a,b]:3d} checked for 0 ≤ n ≤ {top:,} in {len(intervals)} blocks.",
              flush=True)


def example(segments, a, b, n):
    oriented = (a, b) == (3, 5)
    for start, skip, steps, yy, zz, bits in segments[a, b]:
        if not octagon(start+skip, oriented) <= n < octagon(start+steps, oriented):
            continue
        Z = {third(a, t): t for t in range(-zz, zz+1)}
        for i in reversed(range(start, start + steps)):
            gap = n - octagon(i, oriented)
            if gap < 0:
                continue
            if gap >= bits:
                break
            for j in range(yy+1):
                y = index(j, oriented)
                z = Z.get(gap-second(b, y))
                if z is None:
                    continue
                x = index(i, oriented)
                d = 210*n + PROGRESSIONS[a, b]
                u, v, w = 10*z-a, 3*x-1, 14*y-b
                require((21*u*u+280*v*v+15*w*w == 4*d) and u % 2 == 1, "identity")
                print(f"d = {d}, (u, v, w) = ({u}, {v}, {w}).")
                if oriented:
                    require(min(x, y) >= 0, "signs")
                    terms = (third(3, z), x*(3*x-2), second(5, y))
                    require(sum(terms) == n, "sum")
                    print(f"n = {n} has (k, x, y) = ({z}, {x}, {y}).")
                    print(" + ".join(map(str, terms)), "=", n)
                return z, x, y
    raise ValueError(("no witness within the checked range", a, b, n))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int,
                        help="index from 0 to one billion, default is to replay all blocks")
    parser.add_argument("--constant", type=int, default=211, choices=sorted(PROGRESSIONS.values()))
    parser.add_argument("--dir", type=Path, default=HERE)
    args = parser.parse_args()
    segments = blocks((args.dir / "Squarefree.lean").read_text())
    if args.n is None:
        verify(segments)
    elif 0 <= args.n <= 10**9:
        a, b = next(k for k, c in PROGRESSIONS.items() if c == args.constant)
        example(segments, a, b, args.n)
    else:
        parser.error("n must lie in [0, 1000000000]")


if __name__ == "__main__":
    main()
