"""Check the integer data in the A160326 reduction using only the Python standard library."""

from itertools import product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
WEIGHTS = (1, 3, 3)


def require(test, *detail):
    if not test:
        raise ValueError(detail)


def points(p):
    """Represent each projective line with its first nonzero entry equal to one."""
    neg = {-a*a % p for a in range(1, p)}
    for v in product(range(p), repeat=3):
        if next((a for a in v if a), None) == 1:
            if sum(d*x*x for d, x in zip(WEIGHTS, v)) % p in neg:
                yield v


def gram(M, scale):
    cols = list(zip(*M))
    for j, v in enumerate(cols):
        for k, w in enumerate(cols):
            s = sum(d*x*y for d, x, y in zip(WEIGHTS, v, w))
            require(s == (WEIGHTS[j]*scale**2 if j == k else 0), "Gram", M)
    require([a % 3 for a in M[0]] == [scale % 3, 0, 0], "orientation", M)


def circuit(word, u, v):
    acc = [0, 0, 0]
    for j in range(4):
        record = (word >> (80*j) & ((1 << 80)-1)).to_bytes(10, "little")
        w = record[-1]
        require(j or w, "strictness")
        M = [tuple(t-128 for t in record[i:i+3]) for i in (0, 3, 6)]
        gram(M, 35)
        for row in M:
            for p, a in ((5, u), (7, v)):
                require(sum(x*y for x, y in zip(row, a)) % p == 0, "integrality", p, row, a)
        for i, c in enumerate(M[0]):
            acc[i] += w*c
    require(not any(acc), "dependence", acc)


def linear_tests(text):
    P = list(points(7))
    require(len(P) == 28 and len(list(points(5))) == 15)
    seen = []
    for u in ((1, 0, 0), (1, 0, 1), (1, 1, 2)):
        tag = "".join(map(str, u))
        extract = text.split(f"theorem case{tag} ", 1)[1].split("rcases hv with", 1)[1]
        body = re.split(r"\nset_option|\nend SquareOrbit", extract, maxsplit=1)[0]
        entries = body.split("\n  · ")[1:]
        require(len(entries) == len(P), "test count", tag)
        for v, entry in zip(P, entries):
            hit = re.search(r"0x[0-9a-f]+", entry)
            if hit:
                circuit(int(hit[0], 16), u, v)
            else:
                seen.append((u, v))
    require(seen == [
        ((1, 0, 1), (0, 0, 1)), ((1, 0, 1), (1, 3, 4)), ((1, 0, 1), (1, 4, 4)),
        ((1, 1, 2), (1, 2, 3)), ((1, 1, 2), (1, 3, 2)),
    ], seen)
    print("All 79 packed dependencies passed. Two of the five survivors differ by a sign.")


def finite(text):
    end = 0
    runs = re.findall(r"exact sweep (.*?)\(by decide \+kernel\)", text, re.S)
    require(len(runs) == 16)
    for run in runs:
        b, k, i, x, j, d = map(int, re.findall(r"\([bkixjd]:=(\d+)\)", run))
        require(b+k == end and i > k, "continuity", run)
        end = b+i
        small = sum(1 << (a*a) for a in range(x+1))
        A = 0
        for z in range(j+1):
            A |= small << (z*(3*z-1)//2)
        A &= (1 << d)-1
        bits = A
        for y in range(b, b+i):
            width = 2*y+1
            if y >= b+k:
                low = (1 << width)-1
                require(bits & low == low, "missing value", y)
            bits = A | (bits >> width)
    require(end*end > 10**9)
    print(f"All {len(runs)} blocks passed through {end*end-1:,}.")


if __name__ == "__main__":
    source = (HERE / "SquarePentagonal.lean").read_text()
    linear_tests(source)
    finite(source)
