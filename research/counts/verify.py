"""Replay the exact and asymptotic multiplicity theorems in an empty Lean project."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = [
    ("FormalConjectures/OEIS/160324", ".oma/formal-conjectures/FormalConjectures/OEIS/160324.lean",
     "d1d1e3c6e854d4b19ca24fac0a454a302abc668ec745cfba5cdf214c4a3e46b7"),
    ("OMAReductions/R_OeisA160324_conjecture2_R1", "reductions/OeisA160324.conjecture2.R1.lean",
     "a0fbab4dd704276fbcac82a06998d0d6f66d05ea5a03b2af035d015523475534"),
    ("OMAReductions/R_OeisA160324_conjecture2_R1_H1_R1",
     "reductions/OeisA160324.conjecture2.R1.H1.R1.lean",
     "9a7a4665b9288aa37bb3759f98f83e8578960612655c0d302c4c93f251290377"),
    ("OMAReductions/R_OeisA160324_conjecture2_R1_H1_R1_H1_R1",
     "reductions/OeisA160324.conjecture2.R1.H1.R1.H1.R1.lean",
     "979ddd54ddc01fcae45a893329f1a4fc383710d88ed9bd5f788c89d68a9efc93"),
    ("Signed", "proofs/OeisA160324.conjecture2.R1.H1.R1.H1.R1.H2.lean",
     "3b29d98b7f21bedb39b31eb074764af04dd73e4cca0f0481383c26536a4eee1b"),
    ("OMAStatements/S_oeis_a165141", "statements/oeis-a165141.lean",
     "05f20ac153c64cb1f941ea9c01199f5bd6fd952de053440e9801805e5d844b5f"),
    ("Earlier", "proofs/oeis-a165141.lean",
     "0e92e87d6388eaee672e1679540243991ebe4b2e1c7693f1c1014f92863b70c3"),
    ("OMAReductions/R_OeisA160324_conjecture3_R1", "reductions/OeisA160324.conjecture3.R1.lean",
     "51ba716ba0a3fecb119a66fec5b60862868988d885f80dcc8cf505e74ac7a67f"),
    ("OMAReductions/R_OeisA160324_conjecture3_R1_H2_R1", "reductions/OeisA160324.conjecture3.R1.H2.R1.lean",
     "9f0e86fbf150a1b51cdcc29610e4f5ecefdbf8a9301e2a268e06eca4b5e9797d"),
]
PREFIX = "OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1."
IMPORTED = {
    "Signed": ["ThreeSquares.cor24z"],
    "Earlier": ["SunRatio.squarefree_count", "SunRatio.prime_sum", "SunRatio.prod_lower", "SunRatio.cast_value"],
}
CHECKS = {
    "Reduction": PREFIX + "main " + " ".join(PREFIX + "Counts." + n for n in [
        "poly", "ge_sq", "increase", "member", "ways_eq",
        "coefficient", "recurrence", "no_carry", "prefix_eq", "unpack",
        "trimmed", "digit_eq", "encode_eq", "truncated_term", "factor_eq",
        "mul_factors", "digit_congr", "exact_digit", "read_ok", "coverage",
        "countTo_sum", "residue_count", "volume", "inside", "decode",
        "injective", "exact_poly", "residue", "class_two", "estimate",
        "below", "trial", "many", "checked_data", "initial",
        "surpass", "crossing", "return_iff",
    ]),
    "Local": " ".join("Peaks." + n for n in [
        "signed", "seed", "primes_above", "dense_away",
    ]),
    "Coordinates": " ".join("Peaks." + n for n in [
        "joint_lt", "cast_pair", "yz_bound", "near", "coordinates",
        "point_injective", "point_bound",
    ]),
    "Fibre": " ".join("Peaks." + n for n in [
        "agrees", "cast_value3", "in_class", "unique", "scale",
        "enough",
    ]),
    "Shell": " ".join("Peaks." + n for n in [
        "collect", "size_near", "short_intervals",
    ]),
    "Record": " ".join("Peaks." + n for n in [
        "early", "exists_crossing", "first_spec", "before", "uniform",
        "limit",
    ]),
    "Pairing": " ".join("Peaks." + n for n in [
        "split_surface", "row_card", "pairs_card", "prime_surface",
    ]),
    "Surfaces": " ".join("Peaks." + n for n in [
        "surface_mul", "surface_prod", "low", "many_factors", "rich",
        "select_modulus",
    ]),
    "Labels": " ".join("Peaks." + n for n in [
        "address_injective", "label_bound", "low_bound",
    ]),
    "Geometry": " ".join("Peaks." + n for n in [
        "in_box", "distance", "same_coordinate", "same_large", "min_width",
        "unshift", "sized", "nearby",
    ]),
    "Stamp": " ".join("Peaks." + n for n in [
        "stamp_bounds", "stamp_unique",
    ]),
    "Upper": " ".join("Peaks." + n for n in [
        "lies", "encode_injective", "neighbour_bound",
    ]),
    "Isolated": " ".join("Peaks." + n for n in [
        "records_eq", "size_total", "around_total", "find_peak", "isolated",
    ]),
    "Independent": " ".join("Peaks." + n for n in [
        "side_bound", "late_peak", "leading", "cancellation", "independent",
        "no_recurrence",
    ]),
}


def verify(repo, out):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = dict(os.environ, LEAN_NUM_THREADS="2", MIMALLOC_PURGE_DELAY="0",
               LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"))
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    total = 0

    def check(name, source, names=()):
        nonlocal total
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source + "".join(f"\n#print axioms {s}\n" for s in names))
        start = time.monotonic()
        print(f"Checking {name}", flush=True)
        cmd = [lean, "-j1", "-DElab.async=false", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-R", str(out), "-o", str(src.with_suffix(".olean")), str(src)]
        proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        if proc.returncode != 0:
            print(proc.stdout[-5000:], proc.stderr[-5000:])
            proc.check_returncode()
        for decl in names:
            hit = re.search(r"'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]", proc.stdout)
            if f"'{decl}' does not depend on any axioms" in proc.stdout:
                total += 1
                continue
            if not hit or not {w.strip() for w in hit.group(1).split(",")}.issubset(ALLOWED):
                raise ValueError(f"Unexpected axioms for {decl}\n{proc.stdout[-2500:]}")
            total += 1
        print(f"{name} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks", flush=True)

    for mod, filename, expected in SOURCES:
        src = (repo / filename).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != expected:
            raise ValueError(f"Different source for {filename}. Check the commit in README.md.")
        check(mod, src.decode(), IMPORTED.get(mod, []))
    for name, decls in CHECKS.items():
        check(name, (HERE / f"{name}.lean").read_text(), decls.split())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="counts-456-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
