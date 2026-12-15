"""Generate the bounds using cutoffs on the first free gap."""

import argparse
from collections import Counter
from ctypes import c_longdouble
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import time
import audit

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "spectrum"))
sys.path.insert(0, str(HERE.parent / "forest"))
from weights import independent  # noqa:E402
from terms import powers  # noqa:E402

FLAGS = "-std=c++20 -Wall -Wextra -Werror -march=native -O3 -fopenmp -frounding-math -fno-associative-math -fno-fast-math -ffp-contract=off".split()
PULSES = {342: (16384, 10240), 512: (24576, 8704)}
CAPS = {96: (24576, 14592), 48: (36864, 10240)}
UPPER = {16: 65536, **{L: N for L, (N, _) in CAPS.items()}}
CHOICES = (
    ["signed", "split"]
    + [f"outside{L}" for L in UPPER]
    + [f"cap{L}" for L in CAPS]
    + [f"pulse{L}" for L in PULSES]
)


def later(folder):
    profiles = independent(255, unrestricted=True)
    rows = Counter()
    for d in range(2, 256):
        for b, c in profiles[d].items():
            assert c >= 1
            rows[d, len(b)] += c
    # Check the cutoff for the summation by parts, before applying
    # the more precise weights for d<256.
    data = (folder / "profiles.bin").read_bytes()
    n = int.from_bytes(data[:4], "little")
    assert len(data) == 4 + n * 80
    raw = Counter()
    for i in range(4, len(data), 80):
        d = int.from_bytes(data[i : i + 8], "little")
        f = int.from_bytes(data[i + 8 : i + 12], "little")
        if d <= 255:
            w = c_longdouble.from_buffer_copy(data[i + 16 : i + 32]).value
            assert w == int(w) and w >= 0
            raw[d, f] += int(w)
    assert raw == rows
    print(
        f"All {sum(rows.values()):,} projections through 255 agree by step and number of marks.",
        flush=True,
    )

    def text(first, last):
        return "".join(
            " ".join(map(str, (d, len(b), c, *b))) + "\n"
            for d in range(first, last + 1)
            for b, c in sorted(profiles[d].items())
        )

    assert (folder / "total-weights.txt").read_text() == text(32, 128)
    (folder / "later-weights.txt").write_text(text(129, 255))


def link(folder, forest):
    for name in (
        "moments.bin",
        "profiles.bin",
        "cap.bin",
        "basic.bin",
        "steps16",
        "base16.val",
        "base16.pre",
        "base32.val",
        "base32.pre",
        "total-weights.txt",
        "signed-weights.txt",
        "compute.txt",
    ):
        source = (forest / name).resolve(strict=True)
        p = folder / name
        if p.exists():
            assert p.samefile(source)
        else:
            p.symlink_to(source)
    for pattern in ("A*.bin", "subset*.bin"):
        for src in forest.glob(pattern):
            p = folder / src.name
            if p.exists():
                assert p.samefile(src)
            else:
                p.symlink_to(src.resolve(strict=True))


def calculate(folder, forest, jobs, sanitize, only):
    folder = folder.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    flags = FLAGS.copy()
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    requested = set(only or CHOICES)
    if any(x == "signed" or x == "split" or x.startswith("outside") for x in requested):
        assert forest is not None
        link(folder, forest)
        later(folder)
    seen = set()

    def run(stem, name, *args, extra=()):
        t = time.monotonic()
        source = HERE / (stem + ".cpp")
        exe = folder / (source.stem + "".join(extra))
        if exe not in seen:
            subprocess.run(
                ["g++", *flags, *extra, source, "-o", exe], check=True, cwd=folder
            )
            seen.add(exe)
        with (
            (folder / name).open("wb") as out,
            (folder / (name + ".err")).open("wb") as err,
        ):
            subprocess.run(
                [exe, *map(str, args)],
                check=True,
                cwd=folder,
                env=dict(os.environ, OMP_NUM_THREADS=str(jobs)),
                stdout=out,
                stderr=err,
            )
        print(f"{name} passed in {time.monotonic() - t:.1f} seconds.", flush=True)

    if "signed" in requested:
        run("Signed", "signed.tsv")
    for L, n in UPPER.items():
        if f"outside{L}" in requested:
            run("Outside", f"outside{L}.tsv", L, n)
            run("Tall", f"tall{L}.tsv", L)
    if "split" in requested:
        (folder / "heights.txt").write_text(powers())
        run("../bridge/Cap", "powers.log", extra=["-DHIGH_POWERS"])
        for d in (16, 32):
            run("../forest/Split", f"split{d}.log", extra=[f"-DSTEP={d}"])
    for L, (n, b) in PULSES.items():
        if f"pulse{L}" in requested:
            run("Pulses", f"pulse{L}.tsv", n, L, b)
    for L, (n, b) in CAPS.items():
        if f"cap{L}" in requested:
            run("Bounded", f"cap{L}.tsv", n, L, b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--forest", type=Path)
    parser.add_argument("--only", nargs="+", choices=CHOICES)
    args = parser.parse_args()
    assert __debug__ and 1 <= args.jobs <= 64
    if args.save:
        calculate(args.save, args.forest, args.jobs, args.sanitize, args.only)
    else:
        if args.only:
            parser.error("--only requires --save")
        with tempfile.TemporaryDirectory() as tmp:
            audit.build(Path(tmp), args.jobs, args.sanitize)
            if args.forest:
                link(Path(tmp), args.forest)
                later(Path(tmp))


if __name__ == "__main__":
    main()
