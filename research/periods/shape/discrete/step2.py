"""Compute the exact step-two contribution to the proper sign statistic."""

from argparse import ArgumentParser
from pathlib import Path
from sys import stdout


def check(ok, *where):
    if not ok:
        raise ValueError(where)


def build(marked, charge, starts):
    ref = charge.read_bytes().splitlines()[1:]
    size = len(ref) - 1
    check(size % 2 == 0, "length")
    stop = size // 2 * 3
    counts = [0] * (stop + 1)
    signs = [0] * (stop + 1)
    m = -1
    with marked.open("rb") as f:
        for m, line in enumerate(f):
            check(2 * m <= size, "too many rows", m)
            i, *a = map(int, line.split())
            check(m == i and len(a) == 2 * (m + 1), "width", m)
            j, c, s, h, t, hs, q = map(int, ref[m].split())
            check(i == j and a[:2] == a[-2:] == [c, s], "endpoints", m)
            check(sum(a[::2]) == t + c and sum(a[1::2]) == hs + s, "totals", m)
            check(sum(a[::4]) - sum(a[2::4]) == s == h + (-1) ** m * c, "sign", m)
            check(sum(a[1::4]) - sum(a[3::4]) == q, "second moment", m)
            for v in range(m + 1):
                n = 4 * m + 2 - v
                if n <= stop:
                    counts[n] += a[2 * v]
                    signs[n] += a[2 * v + 1]
    check(2 * m == size, "missing lengths", m, size)
    for n, row in enumerate(starts.read_bytes().splitlines()[1 : stop + 2]):
        j, x, *_ = row.split()
        check(int(j) == n and int(x) == counts[n], "step-two starts", n)
    shift = [0] * (stop + 1)
    rows = []
    for n in range(stop + 1):
        if n >= 2:
            shift[n] = -counts[n] - shift[n - 2]
            counts[n] += counts[n - 2]
            signs[n] += signs[n - 2]
        rows.append((n, counts[n], signs[n] + shift[n]))
    return rows


def render(rows):
    yield "n\tcount\tproper\n"
    for row in rows:
        yield "\t".join(map(str, row)) + "\n"


if __name__ == "__main__":
    top = Path(__file__).resolve().parents[2] / "compact"
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("borders", type=Path, help="from weighted --borders")
    parser.add_argument("--charge", type=Path, default=top / "charge.tsv")
    parser.add_argument("--starts", type=Path, default=top / "starts.tsv")
    args = parser.parse_args()
    stdout.writelines(render(build(args.borders, args.charge, args.starts)))
