"""Verify the triangular rows of A255916 against pinned parents in an empty Lean directory."""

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
    ("FormalConjectures/OEIS/255916", ".oma/formal-conjectures/FormalConjectures/OEIS/255916.lean",
     "343e1a4e6bf541323e4a68acc5a5cde1723b4141765e42009a6f9bef736ace37"),
    ("OMAReductions/R_OeisA255916_conjecture_2_R1", "reductions/OeisA255916.conjecture_2.R1.lean",
     "d2b1994dd712b23f80381be662dbfd23724a8a331917e8ca32e940f5d3b5b0a8"),
    ("OMAReductions/R_OeisA255916_conjecture_2_R1_H1_R1",
     "reductions/OeisA255916.conjecture_2.R1.H1.R1.lean",
     "d76f75311edaee78aeb39fc9d7af71b7557ed6a4b34fd755465c0eb4362f2bbc"),
]
PREFIX = "OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1."
PRIMES = [3, 7, 11, 13, 17, 19, 23, 29, 31, 89, 97, 101, 107, 131, 137, 151, 179, 193]
CHECKS = {
    "Reduction": PREFIX + "main " + PREFIX + "common " + " ".join(PREFIX + "SevenMix." + d for d in [
        "three", "four", "five", "six_of_small", "ternary", "triangle", "hepta", "hexagon",
        "Hex.Pt.rep", "Hex.make", "Hex.start", "Hex.powers", "Hex.equal_last", "Hex.lines",
        "Hex.scale_form", "Hex.three_divides", "Hex.spin", "Hex.not_confined", "Hex.transport",
        "Hex.advance", "Hex.At.transfer", "Hex.conflict_false", "Hex.cone_pos", "Hex.joined",
        "Hex.moves_ok", "Hex.classified", "Hex.root_plane", "Hex.secant", "Hex.Correct.carry",
        "Hex.Pass.ok", "Hex.Pass.positive", "Hex.Pass.large", "Hex.Pass.holds", "Binary.root",
        "Binary.reduce_binary", "Binary.norm", "Binary.convert", "Binary.prime", "Binary.inert",
        "Binary.even_order", "Binary.split_of_norm", "Binary.iff_split", "Finite.band", "Finite.glue",
        "Finite.listed", "Finite.small",
    ] + [f"Hex.covers{p}" for p in PRIMES] + [f"Finite.row{k}" for k in [
        6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 30,
    ]]),
    "Original": " ".join("TriangularRows." + decl for decl in [
        "factorization", "prime", "next_prime", "unbounded", "root", "billion", "all_small",
        "six", "exact_remainder",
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
        check(mod, src.decode())
    for name, decls in CHECKS.items():
        check(name, (HERE / f"{name}.lean").read_text(), decls.split())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="triangular-rows-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
