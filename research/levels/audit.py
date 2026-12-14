"""Independently read and check the data embedded in the Lean certificates."""

import argparse
from collections import defaultdict
from pathlib import Path
import re
import time

import audit_sectors

TABLES = Path(__file__).resolve().parent / "tables"
END = 1_000_000_001
WORD = (1 << 64) - 1
PART = re.compile(
    r" : Part (\d+) (\d+) (\d+) :=\s*verified \(g:=(\d+)\) \(x:=(\d+)\)"
    r" \(b:=(\d+)\) \(k:=(\d+)\) \(z:=(\d+)\)"
)
PACKED = re.compile(r" : Block (\d+) (\d+) :=\s*grouped \(d:=(\d+)\)\s*\[([^\]]+)\]")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def number(d, x):
    """The x-th polygonal number of order d+2."""
    return d * x * (x - 1) // 2 + x


def decode(code):
    return (code & 255, (code >> 8) & 255, (code >> 16) & 255)


def value(d, indices):
    return sum(number(d + i, x) for i, x in enumerate(indices))


def affine_rows():
    for name in ("From0", "From1", "From2", "From3", "Higher"):
        text = (TABLES / (name + ".lean")).read_text()
        yield from (int(x, 16) for x in re.findall(r"0x[0-9a-f]+", text))


def intervals(q, row):
    d = 3 if q < 4096 else 334
    for _ in range(64):
        word, row = row & WORD, row >> 64
        last = word & 65535
        a, b = decode(word >> 16), decode(word >> 40)
        require(max(*a, *b) <= q + 1, ("index", q, d, a, b))
        require(last == 0 or d <= last, ("end", q, d, last))
        yield d, last, a, b
        if last == 0:
            require(row == 0, ("unused", q, d))
            return
        d = last + 1
    raise ValueError(("unterminated", q, d))


def check_row(q, word):
    count = 0
    for d, last, a, b in intervals(q, word):
        count += 1
        # The two distances from dq must cover both ends and leave no gap.
        for t in (d, last) if last else (d,):
            left, right = t * q - value(t, a), value(t, b) - t * q
            require(left >= 0 and right > 0 and left + right < t, ("endpoint", q, t, a, b))
        if not last:
            da = value(d + 1, a) - value(d, a)
            db = value(d + 1, b) - value(d, b)
            require(da <= q <= db <= da + 1, ("ray", q, d, da, db))
    return count


def start(d):
    if d == 2:
        return 0
    return d * (4096 if d < 334 else 30000)


def blocks():
    result = defaultdict(list)
    for path in TABLES.glob("D[0-9]*.lean"):
        text = path.read_text()
        for fields in PART.findall(text):
            d, lo, hi, h, x, b, k, z = map(int, fields)
            result[d].append((lo, hi, h, x, b, k, z))
        for first, last, d, data in PACKED.findall(text):
            nums = [int(s, 16) for s in data.split(",")]
            require(d == first and int(last) - int(d) == len(nums), (path, first))
            for i, v in enumerate(nums, int(d)):
                require(0 < v < (1 << 80), ("encoding", i))
                result[i].append((start(i), END, *((v >> j) & 65535 for j in range(0, 80, 16))))
    require(sorted(result) == list(range(2, 33334)), "Missing orders")
    for d, parts in result.items():
        pos = start(d)
        for lo, hi, *_ in parts:
            require(pos == lo < hi <= END, ("partition", d, pos, lo, hi))
            pos = hi
        require(pos == END, ("short partition", d, pos))
    return result


def check_block(d, record):
    lo, hi, h, x, b, k, z = record
    require(1 <= h and 4 * h <= d + 2 and 0 <= k < z, ("scale", d, record))
    extra = (d + 2) // h - 4
    require(extra * h + 4 * (h - 1) <= d - 2, ("rounding", d, record))

    def up(order, i):
        v = number(order, i)
        r = -(-v // h)
        require(0 <= r * h - v < h, ("ceiling", order, i, h))
        return r

    first, stop = up(d + 2, b + k), up(d + 2, b + z)
    require(first * h <= lo < hi <= stop * h, ("range", d, record))
    # Absolute positions in each tile are independent of the consecutive
    # differences used in the Lean sweep. Check the entire scaled range.
    unit = (1 << (extra + 1)) - 1
    one, two = 0, 0
    for i in range(x + 1):
        one |= unit << up(d, i)
    for i in range(x + 1):
        two |= one << up(d + 1, i)
    stride = max(65536, two.bit_length() // 3)
    base = up(d + 2, b)
    union = 0

    def finish_tile(right):
        left = max(first, base)
        if left < right:
            need = ((1 << (right - left)) - 1) << (left - base)
            missing = need & ~union
            if missing:
                bit = (missing & -missing).bit_length() - 1
                raise ValueError(("uncovered", d, record, base + bit))

    for i in range(b, b + z):
        t = up(d + 2, i)
        while t >= base + stride:
            finish_tile(base + stride)
            union >>= stride
            base += stride
        union |= two << (t - base)
    finish_tile(stop)


def mutations(rows, parts):
    cases = [
        (check_row, (0, 0)),
        (check_row, (0, rows[0] | (255 << 16))),
        (check_row, (1, (rows[1] & ~65535) | 2)),
        (check_block, (2, (*parts[2][0][:2], 2, *parts[2][0][3:]))),
        (check_block, (2, (*parts[2][0][:3], 0, *parts[2][0][4:]))),
        (check_block, (33333, (*parts[33333][0][:-1], 0))),
    ]
    for test, args in cases:
        try:
            test(*args)
        except ValueError:
            continue
        raise ValueError(f"Accepted a damaged input for {test.__name__}")
    print(f"Rejected {len(cases)} damaged inputs.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=2)
    parser.add_argument("--last", type=int, default=33333)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    require(2 <= args.first <= args.last <= 33333, "Invalid range of d")
    audit_sectors.audit(args.mutations)
    rows = list(affine_rows())
    require(len(rows) == 30000, "Missing affine rows")
    count = sum(check_row(q, v) for q, v in enumerate(rows))
    print(f"{count:,} intervals in {len(rows):,} affine rows passed.", flush=True)
    parts = blocks()
    if args.mutations:
        mutations(rows, parts)
    tic = time.monotonic()
    num = total = 0
    for d in range(args.first, args.last + 1):
        for record in parts[d]:
            check_block(d, record)
            num += 1
            total += record[1] - record[0]
        if d <= 10 or d % 1000 == 0 or d == args.last:
            print(f"Through d={d}, {num:,} blocks in {time.monotonic() - tic:.1f} s.", flush=True)
    print(f"Checked {total:,} pairs in {num:,} blocks.")


if __name__ == "__main__":
    main()
