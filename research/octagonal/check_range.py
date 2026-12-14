"""Compare the C++ windows with exhaustive triples and check individual records."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def poly(k, x):
    return ((k - 2) * x**2 - (k - 4) * x) // 2


def floor_index(k, n):
    return (k - 4 + isqrt((k - 4) ** 2 + 8 * (k - 2) * n)) // (2 * (k - 2))


def loss(k, n, max_loss):
    """Search the largest few outer indices without any bit operations."""
    m = floor_index(k, n)
    for h in range(min(m, max_loss) + 1):
        r = n - poly(k, m - h)
        triples = []
        for i in range(floor_index(17 - k, r) + 1):
            d = 40 * (r - poly(17 - k, i)) + 9
            u = isqrt(d)
            if u * u != d:
                continue
            for v in (-u, u):
                if (v + 3) % 10:
                    continue
                z = (v + 3) // 10
                x, y = (i, m - h) if k == 9 else (m - h, i)
                if poly(7, z) + poly(8, x) + poly(9, y) != n:
                    raise ArithmeticError((n, z, x, y))
                triples.append((z, x, y))
        if triples:
            return h, triples
    raise ValueError(f"No witness for {n} and outer order {k} in the proposed range")


def audit_log(filename):
    lines = Path(filename).read_text().splitlines()
    h = -1
    if not lines or not lines[0].startswith("outer "):
        raise ValueError("Expected a scan transcript")
    header = lines[0].split()
    k, limit = int(header[1]), int(header[3])
    for line in lines:
        if line.startswith("record "):
            _, depth, _, n = line.split()
            if int(depth) <= h or int(n) > limit:
                raise ValueError(line)
            h = int(depth)
            first = int(n)
            actual, triples = loss(k, first, h)
            if actual != h:
                raise ValueError(line)
    if not lines[-1].startswith(
        f"checked {limit + 1} maximum {h} first {first} occurrences "
    ):
        raise ValueError(lines[-1])
    print(
        f"Outer order {k} through {limit}, every record checked, last loss {h} at {first}, witnesses {triples}"
    )


def reference(hi):
    # Directly enumerate triples. Retain the largest useful x and y separately.
    best = {8: [-1] * (hi + 1), 9: [-1] * (hi + 1)}
    for z in range(-isqrt(hi) - 1, isqrt(hi) + 2):
        base = poly(7, z)
        if base > hi:
            continue
        for x in range(floor_index(8, hi - base) + 1):
            partial = base + poly(8, x)
            for y in range(floor_index(9, hi - partial) + 1):
                n = partial + poly(9, y)
                if x > best[8][n]:
                    best[8][n] = x
                if y > best[9][n]:
                    best[9][n] = y
    return best


def small_test(sanitize):
    bounds = [
        0,
        1,
        2,
        3,
        17,
        62,
        63,
        64,
        65,
        127,
        128,
        129,
        199,
        500,
        1154,
        5666,
        13111,
        57771,
    ]
    best = reference(bounds[-1])
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "range"
        flags = ["-O3", "-std=c++20", "-Wall", "-Wextra", "-Wpedantic"]
        if sanitize:
            flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        run(["c++", *flags, str(HERE / "range.cpp"), "-o", str(binary)], check=True)
        for k, indices in best.items():
            for hi in bounds:
                records = []
                first_at = {}
                count = 0
                top = -1
                for n, i in enumerate(indices[: hi + 1]):
                    if i < 0:
                        raise ValueError(n)
                    h = floor_index(k, n) - i
                    first_at.setdefault(h, n)
                    if h > top:
                        records.append(f"record {h} n {n}")
                        first = n
                        top = h
                        count = 0
                    count += int(h == top)
                output = run(
                    [str(binary), str(hi), str(k)],
                    capture_output=True,
                    text=True,
                    check=True,
                ).stdout.splitlines()
                # A word is visited by increasing depth, so within a group of
                # 64 indices the first example of a smaller loss can occur later.
                # Every line must be the exact first input at that depth. Discard
                # any superseded line to obtain the chronological record list.
                chronological = []
                previous = -1
                for s in output:
                    if not s.startswith("record "):
                        continue
                    h, n = map(int, s.split()[1::2])
                    if h <= previous or first_at[h] != n:
                        raise ValueError((k, hi, s, first_at))
                    previous = h
                    while chronological and chronological[-1][0] > n:
                        chronological.pop()
                    chronological.append((n, s))
                if records != [s for _, s in chronological]:
                    raise ValueError((k, hi, records, output))
                if not output[-1].startswith(
                    f"checked {hi + 1} maximum {top} first {first} occurrences {count} "
                ):
                    raise ValueError(output[-1])
        for args in (["-1"], ["10000000000001"], ["4", "7"]):
            if run([str(binary), *args], capture_output=True).returncode == 0:
                raise ValueError(args)
    print(f"Exhaustive comparison passed for {len(bounds)} cutoffs in both orders.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument(
        "--sanitize",
        action="store_true",
        help="enable the undefined behavior sanitizer",
    )
    p.add_argument(
        "logs",
        type=Path,
        nargs="*",
        help="also check all record inputs from these scan transcripts",
    )
    args = p.parse_args()
    small_test(args.sanitize)
    for log in args.logs:
        audit_log(log)
