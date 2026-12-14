"""Independently decode both Lean certificates and check optional conic output."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import re
from subprocess import run
from sys import executable, stdin
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LIMIT = 1_000_000
BLOCK = re.compile(
    r"\(run \(i:=(\d+)\) \(l:=(\d+)\) (0x[0-9a-f]+) \(by decide \+kernel\)\)"
)


def check(flag, reason):
    if not flag:
        raise ValueError(reason)


def prime_table():
    table = bytearray([1]) * (LIMIT + 1)
    table[0:2] = b"\0\0"
    for q in range(2, isqrt(LIMIT) + 1):
        if table[q]:
            table[q * q :: q] = bytes((LIMIT - q * q) // q + 1)
    return table


def check_point(p, a, b, z, w):
    y = 3 * a * a - b * b
    check(y >= 0 and a**4 + y * y + z * z + w * w == 3 * p**4, f"bad point at {p}")


def decode(text, limit, prime):
    # Theorem dependencies put some subranges earlier in the file.
    blocks = sorted(BLOCK.findall(text), key=lambda block: int(block[0]))
    cursor = hits = 0
    peak_a = peak_b = 0
    for start, length, code in blocks:
        first, size, bits = int(start), int(length), int(code, 16)
        check(first == cursor and 0 < size <= 512, "block order or length")
        cursor += size
        for i in range(cursor - 1, first - 1, -1):
            p = 6 * (i // 2) + (5, 7)[i % 2]
            check(5 <= p <= limit, "index outside range")
            h = bits & 1023
            bits >>= 10
            if h < 512:
                d = 2 * h + 1
                check(not prime[p] and 1 < d < p and p % d == 0, f"bad divisor at {p}")
                continue
            check(prime[p], f"nonprime witness at {p}")
            a, b = h // 32 - 15, h % 32
            z = bits & ((1 << 41) - 1)
            bits >>= 41
            v = 3 * p**4 - a**4 - (3 * a * a - b * b) ** 2 - z * z
            check(v >= 0, f"negative remainder at {p}")
            w = isqrt(v)
            check_point(p, a, b, z, w)
            n = 2 * p * p
            for _ in range(5):
                n = (n + v // n) // 2
            check(n == w, f"Newton mismatch at {p}")
            hits += 1
            peak_a = max(peak_a, a)
            peak_b = max(peak_b, b)
        check(bits == 0, "nonzero padding")
    check(
        cursor == (limit - 4) // 3 and hits == sum(prime[5 : limit + 1]),
        "incomplete table",
    )
    return len(blocks), hits, peak_a, peak_b


def prime_stream(limit):
    # Independent segmented Eratosthenes. This generator never needs to
    # allocate an array as large as the upper endpoint.
    check(5 <= limit <= 10**9, "unsupported limit")
    small = prime_table()
    base = [p for p in range(2, isqrt(limit) + 1) if small[p]]
    step = 4_000_000
    for low in range(5, limit + 1, step):
        hi = min(low + step, limit + 1)
        mask = bytearray([1]) * (hi - low)
        for p in base:
            if p * p >= hi:
                break
            first = max(p * p, (low + p - 1) // p * p)
            if first < hi:
                mask[first - low :: p] = bytes(1 + (hi - 1 - first) // p)
        at = mask.find(1)
        while at >= 0:
            yield low + at
            at = mask.find(1, at + 1)


def conics(rows, limit):
    pairs = set()
    count = 0
    for p in prime_stream(limit):
        q, t, s, u, v = map(int, next(rows).split())
        check(
            q == p and -20 <= t <= 1 and -1000 <= s <= 3 and u > 0, f"parameters at {p}"
        )
        check(
            v * v
            == (12 - 4 * s - 16 * t * t) * p * p
            + (24 * t + 4 * s * t - 8 * t**3) * p * u
            - (20 - 12 * t * t + 2 * t**4 + s * s) * u * u,
            f"conic at {p}",
        )
        h = 2 * p * p - 2 * t * p * u + s * u * u
        check((h + u * v) % 2 == 0, f"parity at {p}")
        check_point(p, u, p + t * u, (h + u * v) // 2, (h - u * v) // 2)
        pairs.add((t, s))
        count += 1
    check(next(rows, None) is None, "trailing records")
    print(count, "checked points from", len(pairs), "parameter pairs")


def corruptions(text, limit, prime):
    first = BLOCK.search(text)
    check(first is not None, "missing block")
    a, b = first.span(3)
    c = int(first[3], 16)
    count = 0
    for bad in [
        text[:a] + "0x0" + text[b:],
        text[:a] + hex(c | (1 << (c.bit_length() + 80))) + text[b:],
        text[first.end() :],
        text[: first.start()] + first[0] + text[first.start() :],
    ]:
        try:
            decode(bad, limit, prime)
        except ValueError:
            count += 1
            continue
        raise ValueError("mutation escaped the audit")
    print(count, "damaged tables rejected")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--regenerate", action="store_true")
    cli.add_argument("--points", type=Path)
    cli.add_argument(
        "--stream",
        type=int,
        metavar="LIMIT",
        help="Check conic points through LIMIT on standard input",
    )
    args = cli.parse_args()
    if args.stream is not None:
        conics(stdin, args.stream)
        return
    prime = prime_table()
    if args.points:
        with args.points.open() as source:
            conics(source, LIMIT)
    with TemporaryDirectory() as out:
        if args.regenerate:
            run([executable, HERE / "witness.py", str(LIMIT)], cwd=out, check=True)
        for module, limit in (("Reduction", 100_000), ("Million", LIMIT)):
            text = (HERE / f"{module}.lean").read_text()
            blocks, hits, a, b = decode(text, limit, prime)
            print(module, blocks, "blocks,", hits, "primes, maxima", a, b)
            corruptions(text, limit, prime)
            if args.regenerate:
                run(
                    [executable, HERE / "pack.py", str(limit), "512"],
                    cwd=out,
                    check=True,
                )
                generated = (Path(out) / f"Window{limit}.txt").read_text()
                check(text.count(generated) == 1, f"different table for {module}")
                print(module, "table reproduced exactly")


if __name__ == "__main__":
    main()
