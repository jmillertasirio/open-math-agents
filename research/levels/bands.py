"""Make the Lean certificate files for consecutive intervals of d."""

from collections import defaultdict
from pathlib import Path
import sys


def tree(op, items):
    if len(items) == 1:
        return items[0]
    i = len(items) // 2
    return f"({op} {tree(op, items[:i])} {tree(op, items[i:])})"


opts = "set_option maxHeartbeats 500000000 in\nset_option maxRecDepth 65536 in\n"


def pack(r):
    d, h, x, b, k, z, lo, hi, w = r
    assert max(h, x, b, k, z) < 65536
    return h + (x << 16) + (b << 32) + (k << 48) + (z << 64)


def module(first, last, slices, name):
    text = f"import Bundle\n\n/-! Rounded polygonal sums for {first} ≤ d < {last}. -/\n\nnamespace Levels.Sweep.{name}\n"
    parts = []
    i = first
    while i < last:
        rec = slices[i]
        assert rec[0][6] == (4096 if i < 334 else 30000) * i
        assert rec[-1][7] == 1_000_000_001
        assert all(a[7] == b[6] for a, b in zip(rec, rec[1:]))
        if len(rec) > 1:
            for j, (_, g, x, b, k, z, L, U, _) in enumerate(rec):
                text += f"\n{opts}theorem s{i}_{j} : Part {i} {L} {U} :=\n"
                text += (
                    f"  verified (g:={g}) (x:={x}) (b:={b}) (k:={k}) (z:={z}) (by decide +kernel)\n"
                )
            v = tree("join", [f"s{i}_{j}" for j in range(len(rec))])
            text += f"\ntheorem d{i} : Block {i} {i + 1} := singleton {v}\n"
            parts.append(f"d{i}")
            i += 1
            continue
        s = i
        weight = 0
        count = 0
        words = []
        while i < last and len(slices[i]) == 1:
            r = slices[i][0]
            cost = r[8] * (5 * r[5] + 4 * r[2]) // 5
            if words and (weight + cost > 2300000000 or count + r[5] > 9000):
                break
            weight += cost
            count += r[5]
            words.append(hex(pack(r)))
            i += 1
        vec = ",\n    ".join(", ".join(words[t : t + 4]) for t in range(0, len(words), 4))
        text += f"\n{opts}theorem d{s} : Block {s} {i} :=\n  grouped (d:={s})\n    [{vec}]\n    (by decide +kernel)\n"
        parts.append(f"d{s}")
    text += f"\ntheorem checked : Block {first} {last} :=\n  {tree('merge', parts)}\n\nend Levels.Sweep.{name}\n"
    return text


def read(files):
    slices = defaultdict(list)
    for file in files:
        for line in Path(file).read_text().splitlines():
            r = list(map(int, line.split()))
            assert len(r) == 9
            slices[r[0]].append(r)
    return slices


def generate(slices):
    if 2 in slices:
        Path("D2.lean").write_text(squares(slices[2]))
    first = 3
    weight = 0
    count = 0
    columns = []
    for n in range(3, 33334):
        assert slices[n]
        for r in slices[n]:
            weight += r[8] * (10 * r[5] + 7 * r[2]) // 10
            count += r[5]
        if n == 33333 or weight >= 140000000000 or count >= 220000:
            name = f"D{first}"
            p = Path(name + ".lean")
            p.write_text(module(first, n + 1, slices, name))
            print(name, n, weight // 1000000, count, flush=True)
            columns.append(name)
            first = n + 1
            weight = count = 0
    allmods = "".join(f"import {k}\n" for k in columns)
    allmods += (
        "\n/-! All the small orders, above the affine range. -/\n\nnamespace Levels.Sweep\n\n"
    )
    allmods += (
        "theorem checked : Block 3 33334 :=\n  "
        + tree("merge", [k + ".checked" for k in columns])
        + "\n\nend Levels.Sweep\n"
    )
    Path("Orders.lean").write_text(allmods)
    return columns


def squares(rows):
    assert rows[0][6] == 0 and rows[-1][7] == 1_000_000_001
    assert all(a[7] == b[6] for a, b in zip(rows, rows[1:]))
    text = "import Bundle\n\n/-! Level d=2, with zero remainder. -/\n\nnamespace Levels.Sweep.D2\n"
    for i, (d, g, x, b, k, z, L, U, _) in enumerate(rows):
        assert (d, g) == (2, 1)
        text += f"\n{opts}theorem s{i} : Part 2 {L} {U} :=\n"
        text += f"  verified (g:=1) (x:={x}) (b:={b}) (k:={k}) (z:={z}) (by decide +kernel)\n"
    text += "\ntheorem checked : Part 2 0 1000000001 :=\n  "
    text += tree("join", [f"s{i}" for i in range(len(rows))])
    return text + "\n\nend Levels.Sweep.D2\n"


if __name__ == "__main__":
    data = read(sys.argv[1:])
    generate(data)
