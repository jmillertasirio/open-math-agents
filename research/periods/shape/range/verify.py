"""Rebuild both tables and compare the results with their reference versions."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census.tsv"
TABLE = HERE / "envelope.tsv"
COSTS = HERE / "costs.tsv"
FILES = {
    CENSUS: "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167",
    TABLE: "4a51d8f2f76fe47d7d3803ac5f1c0461774af8deb986968ae39c79b46c23a1ba",
    COSTS: "cc0b07b6b4407908010baf72225465fcd634f0bf706003c199488fafaaf9fe74",
}


def inputs():
    for path, digest in FILES.items():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("input digest", path)
    rows = COSTS.read_text().splitlines()[1:]
    if len(rows) != 60:
        raise ValueError("cost table length")
    for index, line in enumerate(rows, 36):
        j, *entries, total = map(int, line.split())
        if (
            j != index
            or len(entries) != 14
            or not 0 < total <= 2018341
            or not all(x > 0 for x in entries)
        ):
            raise ValueError("cost table", j)
        if not 0 <= sum(entries) - total < len(entries):
            raise ValueError("rounding", j)
    print("Checked the reference digests and all 60 cost rows.", flush=True)


def compare(command, reference):
    output = subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout
    if output != reference.read_bytes():
        raise ValueError("different output", reference)
    print(f"Regenerated {reference.name}.", flush=True)


def run(sanitize):
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / "Envelope"
        flags = [
            "-std=c++20",
            "-Wall",
            "-Wextra",
            "-Wshadow",
            "-Wconversion",
            "-O3",
            "-frounding-math",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-fno-associative-math",
            "-D_GLIBCXX_ASSERTIONS",
        ]
        if sanitize:
            flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        subprocess.run(["g++", *flags, HERE / "Envelope.cpp", "-o", binary], check=True)
        compare([binary, CENSUS], TABLE)
    compare([sys.executable, "-B", HERE / "prices.py"], COSTS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-files", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    options = parser.parse_args()
    inputs()
    if not options.only_files:
        subprocess.run([sys.executable, "-B", HERE / "audit.py"], check=True)
        run(options.sanitize)
