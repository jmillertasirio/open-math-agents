"""Independent audit of the small multiplicity rows through a billion."""

from math import isqrt
from pathlib import Path
import re
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from finite import pairs  # noqa: E402
from witness import enumerate_all, value  # noqa: E402


def exact():
    rows = [[] for _ in range(10)]
    for n in range(961):
        sol = list(enumerate_all(n))
        if len(set(sol)) != len(sol) or any(value(*s) != n or min(s) < 0 for s in sol):
            raise ValueError(f"Bad enumeration at {n}")
        if len(sol) < 10:
            rows[len(sol)].append(n)
    src = (HERE / "Rows.lean").read_text()
    pattern = r"^  \| (\d+) => \[([\d, ]*)\]$"
    given = [
        (int(k), [int(v) for v in a.split(",") if v.strip()])
        for k, a in re.findall(pattern, src, re.MULTILINE)
    ]
    if given != list(enumerate(rows)):
        raise ValueError("Multiplicity rows disagree with direct enumeration.")
    print("Row lengths from 0 to 9:", *map(len, rows))
    print("Total:", sum(map(len, rows)), "Last input:", max(x for r in rows for x in r))


def sweep(cap, limit):
    # Each bit in front[c] records coverage by at least c+1 different
    # square indices. Update high to low, so a square contributes once.
    usable = pairs(limit)
    front = [0] * 10
    for j in range(isqrt(cap) + 1):
        for c in range(9, 0, -1):
            front[c] |= usable & front[c - 1]
        front[0] |= usable
        width = min(2 * j + 1, cap + 1 - j * j)
        if j >= 31:
            need = (1 << width) - 1
            missing = need ^ (front[9] & need)
            if missing:
                i = (missing & -missing).bit_length() - 1
                raise ValueError(f"Truncated check fails at {j * j + i}")
        front = [mask >> width for mask in front]


if __name__ == "__main__":
    start = monotonic()
    exact()
    sweep(10**9, 6200000)
    print(f"Verified n = 0 to 1,000,000,000 in {monotonic() - start:.1f} s.")
