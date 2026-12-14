"""Pack two affine witnesses and an order endpoint in each 64-bit entry."""

from collections import defaultdict
from pathlib import Path
import sys


def group(src, lower, first, last):
    rows = defaultdict(list)
    for line in src:
        q, d, p, a, b = map(int, line.split())
        if first <= q <= last:
            assert 0 <= p < 65536 and 0 <= a < 2**24 and 0 <= b < 2**24
            if not rows[q]:
                assert d == lower
            else:
                assert d == rows[q][-1] % 65536 + 1
            rows[q].append(p + (a << 16) + (b << 40))
    assert sorted(rows) == list(range(first, last + 1))
    assert all(0 < len(r) <= 64 and r[-1] % 65536 == 0 for r in rows.values())
    return [sum(n << (64 * j) for j, n in enumerate(r)) for q, r in sorted(rows.items())]


def assemble(module, first, d, rows, step):
    ns = "Levels.Finite." + module
    s = f"import Segments\n\n/-! Verified affine intervals for levels {first} through {first + len(rows) - 1}. -/\n\nnamespace {ns}\n\n"
    terms = []
    for i in range(0, len(rows), step):
        v = rows[i : i + step]
        data = ",\n  ".join(hex(x) for x in v)
        s += f"private def r{i} : List ℕ :=\n  [{data}]\n\nset_option maxHeartbeats 50000000 in\nset_option maxRecDepth 16384 in\ntheorem c{i} : Section {first + i} {first + i + len(v)} {d} :=\n  section_of r{i} (by decide +kernel)\n\n"
        terms.append(f"c{i}")

    def fold(items):
        if len(items) == 1:
            return items[0]
        m = len(items) // 2
        return f"(merge {fold(items[:m])} {fold(items[m:])})"

    s += f"theorem checked : Section {first} {first + len(rows)} {d} :=\n  {fold(terms)}\n\nend {ns}\n"
    return s


if __name__ == "__main__":
    f, module, d, x, y, step = sys.argv[1:]
    x, y, d, step = map(int, (x, y, d, step))
    rows = group(Path(f).read_text().splitlines(), d, x, y)
    out = assemble(module, x, d, rows, step)
    print(module, x, y, len(out))
    Path(module + ".lean").write_text(out)
