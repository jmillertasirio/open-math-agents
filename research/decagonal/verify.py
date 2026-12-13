"""Verify all A255916 results against pinned parents in an empty Lean directory."""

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
    ("OMAReductions/R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1",
     "reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean",
     "a5b3feb0f9d7c1bcfa6153a62902056d0668aa2c617b1952c6a4b05984e2152b"),
]
PREFIX = "OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1_H1_R1."
CHECKS = {
    "Reduction": PREFIX + "main " + " ".join(PREFIX + "Ten." + decl for decl in [
        "Legendre.three_squares_of_squarefree", "Legendre.three_squares_squarefree",
        "choose", "quaternion", "row", "signs", "rotate_odd", "avoids", "squarefree",
        "make_point", "Gap.residue", "Gap.bad", "initial", "reduce_binary", "from_root",
        "not_prime", "get_raw", "get_turn", "transport", "preserve", "adjugate", "next_power",
        "roots", "secant", "Sound.move", "Sound.pair", "can_move", "linked_next",
        "linked_inj", "single_tracks", "extend_tracks", "plays", "unscale_det", "high_power",
        "parallel_mul", "same_norm", "forced", "exclude", "blocked", "live", "longer", "refined",
        "poly_spec", "w_succ", "form", "band", "checked", "three",
    ] + [f"ban{p}" for p in [7, 11, 13, 17, 19, 23, 31, 37, 43, 47, 53, 71]]),
    "Original": " ".join("TwoSquares." + decl for decl in [
        "covered", "billion", "two_thirds", "has_square", "prime", "sample", "parity",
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
    with tempfile.TemporaryDirectory(prefix="ten-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
