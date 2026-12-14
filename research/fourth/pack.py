from witness import table
from pathlib import Path
import sys


def records(D):
    f = table(D)
    pairs = {}
    for row in open("direct1000000.txt"):
        p, a, b, z, w = map(int, row.split())
        if p > D:
            break
        assert f[p] == 0 and 1 <= a <= 16 and 0 <= b < 32 and 0 <= z < 2**41
        assert (
            b * b <= 3 * a * a
            and 3 * p**4 == a**4 + (3 * a * a - b * b) ** 2 + z * z + w * w
        )
        pairs[p] = ((a + 15) * 32 + b) | z << 10
    out = []
    for i in range(0, 2 * D):
        p = 6 * (i // 2) + 5 + 2 * (i % 2)
        if p > D:
            break
        if not f[p]:
            out.append((pairs[p], 51))
        else:
            assert f[p] % 2 == 1 and 1 < f[p] < 1024
            out.append((f[p] // 2, 10))
    assert out and min(p - D, 1) == 1
    return out


def block(data):
    c = 0
    for w, t in data:
        c = (c << t) | w
    return hex(c)


def cert(rows, n):
    defs = []

    def go(i, size):
        if size <= n:
            return f"(run (i:={i}) (l:={size}) {block(rows[i : i + size])} (by decide +kernel))"
        k = (size + n - 1) // n // 2 * n
        a = go(i, k)
        b = go(i + k, size - k)
        expr = f"(append (i:={i}) (a:={k}) (b:={size - k}) {a}\n    {b})"
        if size <= n * 4:
            return expr
        name = f"range{i}L{size}"
        defs.append(
            f"set_option maxRecDepth 32768 in\nset_option maxHeartbeats 30000000 in\ntheorem {name} : Covers {i} {size} :=\n  {expr}\n"
        )
        return name

    final = go(0, len(rows))
    return "\n".join(defs) + f"\ntheorem window : Covers 0 {len(rows)} := {final}\n"


if __name__ == "__main__":
    D, N = map(int, sys.argv[1:])
    L = records(D)
    src = cert(L, N)
    print(D, N, len(L), len(src))
    Path(f"Window{D}.txt").write_text(src)
