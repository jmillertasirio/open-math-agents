"""Reproduce the small checks and compare both C++ searches on an inclusive interval."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
import os
import certificates
import witness

HERE = Path(__file__).resolve().parent
TABLE = "5793408bd3088c36219cc9a06d12165919e4abb5b71b47801189478fa4ac0641"
SAMPLE = [
    1,
    2,
    1358,
    5011,
    105713,
    18246744,
    85067377,
    100000001,
    2592000000,
    2592000001,
    100000000001,
    10**128 + 373615,
    10**999 + 105712,
]


def literal(top):
    """Start with the empty sum and add each divisor at most once."""
    good = bytearray(top + 1)
    for p in range(1, top + 1):
        mask = 1
        for d in range(1, p + 1):
            if p % d == 0:
                mask |= mask << d
        if (mask + 1) % (1 << (p + 1)):
            continue
        for k in range(top):
            n = p + k + 9 * (k * (k - 1) // 2)
            if n > top:
                break
            good[n] = 1
    return [x for x in range(1, top + 1) if not good[x]]


def table(numbers, top):
    return "".join(f"{i} {n}\n" for i, n in enumerate(numbers, 1) if n <= top).encode(
        "ascii"
    )


def python_checks():
    rows = certificates.exceptions()
    assert certificates.generate(rows) == (HERE / "Evidence.lean").read_text()
    numbers = [n for n, _ in rows]
    assert sha256(table(numbers, 105712)).hexdigest() == TABLE
    assert literal(2048) == [x for x in numbers if x <= 2048]
    expected = set(numbers)
    for n in range(1, 105713):
        w = witness.find(n)
        if n in expected:
            assert w is None
        else:
            assert w and witness.check(n, w)
            a, b, c, e, q, k = w
            assert not witness.check(n, (a, b, c, e, q + 1, k))
    source = ["import Witness\n"]
    for i, n in enumerate(SAMPLE, 1):
        w = witness.find(n)
        assert w and witness.check(n, w)
        source.append(witness.render(n, w, f"representation_{i}"))
    assert "\n".join(source) == (HERE / "Samples.lean").read_text()
    rng = Random(373615)
    for _ in range(500):
        a, b = rng.randrange(80), rng.randrange(60)
        modulus = (1 << a) * 3**b
        x = rng.randrange(modulus)
        for odd in range(2):
            n = witness.polygonal(2 * x + odd)
            assert witness.lift(n, modulus, odd) == x
    assert not witness.check(0, (0, 0, 1, 1, 0, 0))
    assert not witness.check(3, (0, 1, 1, 1, 1, 0))
    assert not witness.check(10, (1, 0, 5, 1, 1, 0))
    assert not witness.check(5, (1, 0, 1, 1, 2, 0))
    assert not witness.check(1, (0, 0, 1, -1, 1, 0))
    for n in [0, -1]:
        try:
            witness.find(n)
        except ValueError:
            continue
        raise AssertionError(n)
    print(
        "Literal subset sums, listed gaps, all small witnesses, mutations and sample certificates passed.",
        flush=True,
    )
    return numbers


def compare(directory, top, threads, sanitize, numbers):
    for name in ["Census", "Sweep", "Cover"]:
        exe = directory / name
        flags = [
            "-std=c++20",
            "-Wall",
            "-Wextra",
            "-Wconversion",
            "-Wshadow",
            "-pedantic",
            "-pthread",
        ]
        if sanitize:
            flags += [
                "-O2",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-D_GLIBCXX_ASSERTIONS",
            ]
        else:
            flags.append("-O3")
        run(
            [os.getenv("CXX", "g++"), *flags, HERE / (name + ".cpp"), "-o", exe],
            check=True,
        )
        if name == "Census":
            run([exe], check=True)
            continue
        # Include partial words, values near a slab boundary, and the first/last exception.
        cuts = {
            1,
            2,
            9,
            10,
            11,
            14,
            63,
            64,
            65,
            127,
            128,
            129,
            105711,
            105712,
            105713,
            2**26 - 1,
            2**26,
            2**26 + 1,
        }
        for limit in sorted({n for n in cuts if n <= top} | {top}):
            args = [exe, str(limit)]
            if name == "Sweep":
                args.append(str(threads))
            p = run(args, capture_output=True)
            if p.returncode or p.stdout != table(numbers, limit):
                raise RuntimeError(
                    f"{name} disagrees at {limit}, exit {p.returncode}\n{p.stderr.decode()}"
                )
            if limit == top:
                print(p.stderr.decode(), end="", flush=True)
        print(name, "passed through", top, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**8)
    parser.add_argument("--threads", type=int, default=2, help="threads for Sweep.cpp")
    parser.add_argument(
        "--sanitize",
        action="store_true",
        help="enable UB checks and standard library assertions",
    )
    parser.add_argument("--python-only", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.limit <= 10**11 or not 1 <= args.threads <= 16:
        parser.error("Require 1 <= limit <= 10^11 and 1 <= threads <= 16.")
    numbers = python_checks()
    if not args.python_only:
        with TemporaryDirectory(prefix="hendecagonal-check-") as tmp:
            compare(Path(tmp), args.limit, args.threads, args.sanitize, numbers)
