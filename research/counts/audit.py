"""Regenerate the balanced Lean certificate and check the full table layout."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def query(first, start, limit, depth=0):
    if not first:
        return ".empty"
    if len(first) == 1:
        i, k = first[0]
        if not start <= i < limit:
            raise ValueError("out-of-range witness")
        return f"(.one {i-start} {k})"
    if start + 1 >= limit:
        raise ValueError("two different values at the same input")
    mid = (start + limit) // 2
    left = query([(i, k) for i, k in first if i < mid], start, mid, depth + 1)
    right = query([(i, k) for i, k in first if mid <= i], mid, limit, depth + 1)
    sep = ("\n" + "  " * (depth + 2)) if len(first) > 10 else " "
    return "(.pair " + left + sep + right + ")"


def require(test, text):
    if not test:
        raise ValueError(text)


def inspect(path):
    cutoff = 134217727
    data = {}
    total = 0
    for idx, line in enumerate(path.read_text().splitlines(), 1):
        k, n, freq = map(int, line.split())
        require(k == idx, f"invalid index at line {idx}")
        if n == -1:
            require(freq == 0, f"invalid gap at {k}")
            continue
        require(0 <= n <= cutoff and 0 < freq <= cutoff + 1 - n, f"invalid row {k}")
        total += freq
        data[k] = n
    require(total == cutoff + 1, "total frequency")
    require(len(data) == len(set(data.values())) == 11817, "distinct counts")
    require(idx == 12225 and max(data) == 12224 and data[12224] == 129596141, "maximum")
    require(next(k for k in range(1, idx + 1) if k not in data) == 11350, "first gap")
    print(f"Read {len(data)} distinct counts over {total} inputs. First gap at 11350.")
    return data


def check_tree(data, file, last):
    seq = sorted((data[k], k) for k in range(1, last + 1))
    limit = max(seq)[0] + 1
    depth = ((limit - 1).bit_length() + 1) // 2
    width = 2 * depth + 1
    require(all(4 * n <= 9 * k**2 for n, k in seq), "quadratic bound")
    source = file.read_text()
    expected = f"checked {width} {depth} {limit} {last} requests"
    require(expected in source, f"expected {expected}")
    raw = source.split("def requests : Query :=\n  ", 1)[1].split("\n\nset_option", 1)[0]
    require(raw == query(seq, 0, limit), "certificate comparison")
    print(f"Matched {last} leaves and {width}-bit packing up to input {limit-1} in {file.name}.")


if __name__ == "__main__":
    tab = inspect(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "first.txt")
    check_tree(tab, HERE / "Reduction.lean", 3838)
