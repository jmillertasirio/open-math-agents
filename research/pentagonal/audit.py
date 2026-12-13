"""Independent checks of the packed data in PentagonalReduction.lean.

Run from this folder with Python 3.11+. Python integers supply the bit sets.
No Lean installation, compiled helpers, or downloaded data are needed.
"""

from collections import Counter
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LIMIT = 10**9


def require(test, *where):
    if not test:
        raise ValueError(where)


def small_primes(text):
    counts = Counter()
    diag = (1, 3, 24)
    for p, chunk in re.findall(r"theorem small_(\d+) (.*?)(?=\ntheorem |\nend |\nset_option )",
                               text, re.S):
        p = int(p)
        for line in re.findall(r"gram_test h0 h1 (.*?) \(by decide\)", chunk):
            a = list(map(int, re.findall(r"-?\d+", line)))
            require(len(a) == 9, "matrix size", p)
            for j in range(3):
                for k in range(3):
                    val = sum(diag[i] * a[3*i+j] * a[3*i+k] for i in range(3))
                    require(val == (36*p*p*diag[j] if j == k else 0), p, a, j, k)
            counts[p] += 1
    primes = {p for p in range(5, 90) if all(p % i for i in range(2, isqrt(p)+1))}
    require(set(counts) == primes and counts.total() == 122, counts)
    print(f"Gram checks on {counts.total()} matrices for {len(counts)} small primes passed.")


def windows(text):
    chunks = re.findall(r"exact apply_window (\d+) (\d+) \((.*?)\(by decide \+kernel\)", text, re.S)
    seen = set()
    triples = gaps = 0
    for size, base, chunk in chunks:
        fields = []
        for word, shift in re.findall(r"(0x[\da-f]+) <<< (\d+)", chunk):
            shift = int(shift)
            if not shift:
                fields.append(0)
            fields[-1] |= int(word, 16) << shift
        header, moves, book = fields
        for row in range(int(size)):
            idx = int(size)*int(base)+row
            require(idx not in seen, idx)
            seen.add(idx)
            r = 3*(idx % 96) + 1 + idx % 2
            sign = -1 if idx < 96 else 1
            data = header >> (32*row) & 0xffffffff
            g, m, off = data & 127, data >> 7 & 1023, data >> 17
            require(g and 12*g*g <= r+288*m, "gap bound", idx)
            for j in range(144):
                step = moves >> (7*(144*row+j)) & 127
                w = j-step
                delta = r-w*w
                require(step < g and (delta % 8 == 3 or delta % 32 in (12, 20, 24)),
                        "shift", idx, j)
                require((w % 3 == 0 and (sign == -1 or r % 3 == 2))
                        or (sign == 1 and delta % 9 == 0), "congruence", idx, j)
                gaps += 1
            for k in range(m):
                p = r+288*k
                if p < 90:
                    continue
                word = book >> (36*(off+k))
                a, i, j, d = [word >> shift & 511 for shift in (0, 9, 18, 27)]
                left, right = 9*a*a + 18*i*i, 2*j*j + d*d
                require(left+right == p and sign*(right-left) > 0
                        and (a, i, j, d).count(0) <= 1, "quaternion", p, sign)
                triples += 1
    require(seen == set(range(192)), "residue coverage")
    print(f"Checked {gaps:,} square-root shifts and {triples:,} quaternion witnesses.")


def prefix():
    counts = [0]*196
    for i in range(196):
        for j in range(196):
            partial = i*(i+1)//2 + 4*j*j
            if partial >= 196:
                break
            for k in range(196):
                n = partial + k*(3*k+1)//2
                if n >= 196:
                    break
                counts[n] += 1
    require(all(counts), "positivity")
    exceptions = [n for n, v in enumerate(counts) if v == 1]
    require(exceptions == [0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188], exceptions)
    print(f"Direct count through 195 passed with exactly {len(exceptions)} exceptions.")


def blocks(text):
    # Work at the original scale, independently of the residue splitting in Lean.
    end = {2: 0, 3: 0, 4: 7}
    count = Counter()
    for row in re.findall(r"exact streak (.*?)\(by decide\)", text, re.S):
        c, b, k, i, x, j, d = map(int, re.findall(r"\([cbkixjd]:=(\d+)\)", row))
        require(b+k == end[c] and k < i and ("two:=true" in row) == (c == 4), row)
        end[c] = b+i
        count[c] += 1
        triangular = sum(1 << (t*(t+1)//2) for t in range(x+1))
        mask = 0
        for z in range(j+1):
            mask |= triangular << (z*(3*z+1)//2)
        # Include the same rounded-up terminal residue group as the Lean proof.
        mask &= (1 << (c*((d+c-1)//c)))-1
        once, twice = mask, 0
        for y in range(b, b+i):
            width = c*(2*y+1)
            if y >= b+k:
                low = (1 << width)-1
                require((twice if c == 4 else once) & low == low, "coverage", c, y)
            once >>= width
            if c == 4:
                twice = (twice >> width) | (once & mask)
            once |= mask
    require(count.total() == 47 and all(c*y*y > LIMIT for c, y in end.items()), count, end)
    for c in sorted(end):
        print(f"Coefficient {c} covered through {c*end[c]**2-1:,} in {count[c]} blocks.")


if __name__ == "__main__":
    source = (HERE / "PentagonalReduction.lean").read_text()
    small_primes(source)
    windows(source)
    prefix()
    blocks(source)
