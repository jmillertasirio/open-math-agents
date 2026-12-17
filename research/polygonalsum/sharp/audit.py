"""Slow checks that do not use the interval propagation algorithm.

Run with --cpp path/to/crosscheck to include C++ comparisons and rejection
of deliberately damaged files. No witness table is needed.
"""

from argparse import ArgumentParser
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import finite
from witness import check, find


def pent(k):
    return (3 * k * k - k) // 2


@cache
def budget(m):
    return m * (1 + sum(i for i in range(1, m + 1) if m % i == 0))


def tiny():
    # Subset sums of all positive divisors, with no characterization of practicality.
    seen = set()
    for m in range(1, 2672):
        bits = 1
        for divisor in range(1, m + 1):
            if m % divisor == 0:
                bits |= bits << divisor
        if bits & ((1 << (m + 1)) - 1) == (1 << (m + 1)) - 1:
            k = 0
            while m + pent(k) <= 2671:
                seen.add(m + pent(k))
                k += 1
    missing = sorted(set(range(1, 2672)) - seen)
    assert missing == [10, 15, 22, 27, 103, 114, 186, 244, 494, 619, 1154, 1854, 2671]
    print("Direct divisor subset sums", missing)


def brute(lo, hi):
    # Choose the primary divisors anew by summing divisors one by one.
    # Find all cutoffs by direct linear search in the actual index.
    powers = 1
    limits = []
    top = pent(hi)
    while True:
        m = 2 * powers
        while budget(m) < top:
            m *= 2
        limits.append((2 * m, lo))
        if powers == 1:
            first = m
        if m == 2 * powers:
            break
        q = m
        for _ in range(4):
            if q < 4 * powers:
                break
            best = max(j for j in range(lo + 1) if top - pent(hi - j) <= budget(q // 2))
            limits.append((q, best))
            q //= 2
        powers *= 3
    last = 2 * powers
    total = first * powers
    assert all((2 * total) % period == 0 for period, _ in limits)
    # Compute both roots for every target by trying every residue.
    by_parity = [[-1] * total for _ in range(2)]
    for x in range(2 * total):
        slot = by_parity[x % 2]
        r = pent(x) % total
        assert slot[r] == -1
        slot[r] = x
    # Every n in the interval is tried individually, with actual K.
    result = set()
    for k in range(lo, hi + 1):
        for n in range(max(2672, pent(k - 1) + 1), pent(k) + 1):
            keep = True
            for slot in by_parity:
                shift = slot[n % total] - k
                if (
                    k + (shift % (2 * first)) >= 2 * first
                    or k + (shift % (2 * last)) >= 2 * last
                ):
                    keep = False
                    break
                if any(shift % p + D >= p for p, D in limits):
                    keep = False
                    break
            if keep:
                result.add(n)
    return result


def certify(n):
    witness = find(n, 257)
    assert witness is not None and check(n, witness)
    for i in range(5):
        changed = list(witness)
        changed[i] += 1
        assert not check(n, changed)
    return (n, *witness)


def small():
    # Hit the two allowed bounds exactly, then exceed each with the equality intact.
    for c, q, ok in [(4, 13, True), (5, 1, False), (4, 14, False)]:
        assert check(2 * c * q, (1, 0, c, q, 0)) == ok
    rows = []
    for z in range(5, 9):
        size = 2 ** (z - 5)
        for i in range(32, 64):
            L, H = i * size, (i + 1) * size - 1
            direct = brute(L, H)
            via_intervals = finite.block(L, H)
            assert direct == via_intervals, (L, H, direct ^ via_intervals)
            rows.extend(map(certify, sorted(direct)))
    print(
        "Direct comparison for",
        2672,
        "through",
        pent(511),
        "inclusive,",
        len(rows),
        "certificates",
    )
    return rows


def compare(exe, rows):
    def invoke(file):
        return run([exe, file, "1", "5", "8"], text=True, capture_output=True)

    emitted = invoke("-")
    emitted.check_returncode()
    assert list(map(int, emitted.stdout.split())) == [r[0] for r in rows]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.tsv"

        def write(lines):
            path.write_text(
                "".join("\t".join(map(str, row)) + "\n" for row in lines),
                encoding="ascii",
            )
            return invoke(path)

        write(rows).check_returncode()
        for i in range(6):
            new = list(rows[0])
            new[i] += 1
            test = write([new, *rows[1:]])
            assert test.returncode == 1 and "Verification failed" in test.stderr
        for bad in [rows[:-1], rows + [rows[-1]], rows[::-1]]:
            assert write(bad).returncode == 1
    print("C++ agrees and rejects all nine corruptions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cpp", type=Path)
    args = parser.parse_args()
    tiny()
    rows = small()
    if args.cpp:
        compare(args.cpp.resolve(), rows)
