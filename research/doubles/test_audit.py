"""Deliberately corrupt known certificates, bypassing the SHA-256 check."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit import Reader, audit, contradiction, require


def rejection(task, reason):
    try:
        task()
    except ValueError as exc:
        if reason not in str(exc):
            raise AssertionError(f"unexpected rejection, expected {reason}") from exc
    else:
        raise AssertionError(f"missed a mutation for {reason}")


def tiny_tree():
    # Each bad point must satisfy (x>0 or x>0) and (-x>0 or -x>0).
    pairs = [((1, 0, 0),) * 2, ((-1, 0, 0),) * 2]
    fields = [(1, 5)]
    flips = []
    for _ in range(2):
        fields.append((2, 5))
        for _ in range(2):
            fields.extend([(0, 5), (0, 6)])
            flips.append(sum(w for _, w in fields))
            fields.extend([(1, 1), (1, 1)])
    n = 0
    for t, width in reversed(fields):
        n = (n << width) + t

    def check(value):
        stats = Counter()
        reader = Reader(value)
        contradiction(reader, pairs, [], stats)
        require(reader.used == value.bit_length() and stats["leaves"] == 4, "missing leaf")

    check(n)
    rejection(lambda: check(n | 3), "tree clause")
    for offset in flips:
        rejection(lambda: check(n ^ (1 << offset)), "zero leading weight")
        rejection(lambda: check(n ^ (2 << offset)), "invalid positive dependence")
    print("Passed four-leaf tree and rejected nine altered versions.")


def mutate(directory):
    key = "Q27P7"
    originals = {m: (directory / f"{m}.lean").read_text() for m in ("Q3P7", "Q9P7", key)}
    with TemporaryDirectory(prefix="mutation-") as tmp:
        root = Path(tmp)
        for m, original in originals.items():
            (root / f"{m}.lean").write_text(original)
        stats, exceptions = audit(root, key)
        require(stats["cycles"] == 8 and 95 in exceptions, "unexpected baseline")
        tested = 0

        def change(m, pattern, edit, reason):
            nonlocal tested
            original = originals[m]
            match = re.search(pattern, original, re.MULTILINE)
            require(match is not None, f"missing field for {reason}")
            start, end = match.span(1)
            damaged = original[:start] + edit(match[1]) + original[end:]
            require(damaged != original, "no mutation")
            path = root / f"{m}.lean"
            path.write_text(damaged)
            rejection(lambda: audit(root, key), reason)
            tested += 1
            path.write_text(original)

        def literal(m, field, operation, reason):
            change(m, field + "(0x[0-9a-f]+)", lambda s: hex(operation(int(s, 16))), reason)

        small = "Q3P7"
        literal(small, "^def small : Book := ⟨3,3,6,", lambda v: v ^ 1, "projective chart")
        literal(small, "^def book : ℕ := ", lambda v: v & ~255, "wrong parity")
        literal(small, "^def book : ℕ := ", lambda v: v ^ (1 << 16), "Gram matrix")
        literal(small, "^def last : ℕ := ", lambda v: v ^ 1, "checkpoint mismatch")
        literal(key, "^def s0 : ℕ := ", lambda v: v ^ 1, "promotion failed")
        first = r"^theorem e1 : batch F book \d+ 0 "
        literal(small, first, lambda v: v | ((1 << 28) - 1), "cell out of range")
        literal(small, first, lambda v: v & ~(31 << 28), "open target")
        change(key, r"^theorem e2 : batch F book \d+ (s1)", lambda _: "s0", "broken chain")
        change(key, "^def r57 .*?⟨62,(63),62,", lambda _: "1", "nonintegral trace")
        change(key, "^def r57 .*?⟨1,1,(-5)⟩", lambda _: "-4", "primitive fixed axis")
        change(key, "^def r57 .*?⟨0,(-62),-25⟩", lambda _: "-63", "route product")
        change(key, "^def r61 .*?⟨23,(-57),-3⟩", lambda _: "57", "exceptional representation")
        print(f"Rechecked {key} and rejected {tested} altered certificates.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    tiny_tree()
    mutate(args.directory)
