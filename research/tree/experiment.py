"""Rebuild and cross-check the finite practical-graph calculations."""

import argparse
import csv
import io
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def compile_programs(tmp, sanitize):
    flags = ["-std=c++20", "-Wall", "-Wextra", "-Werror", "-Wshadow"]
    if sanitize:
        flags.extend(["-O2", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
    else:
        flags.append("-O3")
    for name in ("Sweep", "Trace", "Bands"):
        subprocess.run(
            [os.getenv("CXX", "g++"), *flags, HERE / (name + ".cpp"), "-o", tmp / name],
            check=True,
        )


def run(tmp, name, *args):
    return subprocess.check_output(
        [tmp / name, *map(str, args)], text=True, encoding="ascii"
    )


def match(name, text):
    require(text == (HERE / name).read_text(), f"output differs from {name}")
    print(f"Matched {name}", flush=True)


def small(tmp):
    # Enumerate attainable sums directly, with no divisor-gap criterion.
    limit = 3 * 64**2
    divisors = [[] for _ in range(2 * limit + 1)]
    for d in range(1, 2 * limit + 1):
        for n in range(d, 2 * limit + 1, d):
            divisors[n].append(d)

    def practical(n):
        bits = 1
        for divisor in divisors[n]:
            bits |= bits << divisor
        mask = (1 << (n + 1)) - 1
        return bits & mask == mask

    nums = {n for n in range(1, 2 * limit + 1) if practical(n)}
    nxt = {
        p: next(
            q for q in range(p + 1, 2 * p + 1) if q in nums and 2 * p + 2 - q in nums
        )
        for p in nums
        if p <= limit
    }
    # Each record for this small case is compared with a direct path intersection.
    events = tmp / "small.bin"
    run(tmp, "Sweep", 512, "-", events)
    actual = list(struct.iter_unpack("=QQ", events.read_bytes()))
    paths = {}
    for p in sorted(n for n in nums if n <= 512):
        x = p
        seen = set()
        while x <= limit:
            seen.add(x)
            x = nxt[x]
        paths[p] = seen
    expected = [
        (p, min(min(path & other) for q, other in paths.items() if q < p))
        for p, path in paths.items()
        if p > 1
    ]
    require(sorted(actual) == expected, "incorrect first intersection")

    # Connected components from undirected edges, independent of exit labels.
    text = run(tmp, "Bands", 64)
    for row in csv.DictReader(io.StringIO(text), delimiter="\t"):
        k = int(row["k"])
        b = k**2
        points = {p for p in nxt if b <= p < 3 * b}
        adj = {p: set() for p in points}
        for p in points:
            q = nxt[p]
            if q in points:
                adj[p].add(q)
                adj[q].add(p)
        parts = []
        todo = points.copy()
        while todo:
            part = set()
            stack = [todo.pop()]
            while stack:
                u = stack.pop()
                part.add(u)
                new = adj[u] & todo
                todo -= new
                stack.extend(new)
            parts.append(part)
        biggest = min(parts, key=lambda a: (-len(a), max(a)))
        jumps = sorted((nxt[p] - p for p in points), reverse=True)
        t = jumps[k - 1] if len(jumps) >= k else 0
        top = sum(jumps[:k])
        outside = points - biggest
        values = [
            k,
            len(points),
            len(parts),
            max(biggest),
            len(outside),
            jumps[0],
            t,
            sum(max(0, d - t) for d in jumps),
            top,
            sum(d * d for d in jumps),
            sum(nxt[p] - p for p in outside),
            int(top < b),
            int(len(outside) <= k),
        ]
        require(list(map(int, row.values())) == values, f"block k={k}")
    print(
        "Passed direct subset sums, path intersections and component tests.", flush=True
    )


def test(args, tmp):
    compile_programs(tmp, args.sanitize)
    small(tmp)
    table = args.published if args.published else "-"
    pairs = tmp / "pairs.bin"
    audit = run(tmp, "Sweep", 10**8, table, pairs)
    match("audit.tsv", audit)
    check = run(tmp, "Trace", 10**8, "direct", pairs)
    require(audit.startswith(check), "direct audit differs")
    print("Matched every join through 100 million with the divisor sieve.", flush=True)

    if args.full or args.large:
        sweep = run(tmp, "Sweep", 10**10, table, "-")
        match("sweep.tsv", sweep)
        require(
            sweep.startswith(run(tmp, "Trace", 10**10, "packed", "-")),
            "path tracing differs",
        )
        print("Matched path tracing through ten billion.", flush=True)
        match("bands.tsv", run(tmp, "Bands", 131072))
    else:
        require(
            (HERE / "bands.tsv").read_text().startswith(run(tmp, "Bands", 8192)),
            "initial block tests differ",
        )
        print("Matched the sampled blocks through k=8192.", flush=True)
    if args.large:
        huge = run(tmp, "Sweep", 10**11, table, "-")
        match("large.tsv", huge)
        require(
            huge.startswith(run(tmp, "Trace", 10**11, "packed", "-")),
            "large path tracing differs",
        )
        print("Matched path tracing through one hundred billion.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", type=Path, help="Sun's b222603.txt")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument(
        "--full", action="store_true", help="also check sweep.tsv and bands.tsv"
    )
    parser.add_argument("--large", action="store_true", help="full run plus large.tsv")
    with tempfile.TemporaryDirectory(prefix="practical-tree-test-") as work:
        test(parser.parse_args(), Path(work))
