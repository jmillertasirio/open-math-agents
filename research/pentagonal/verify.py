"""Rebuild the signed pentagonal results, reductions and certificates in a fresh directory."""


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
DIGEST = {
    "oeis-a160325": "4156d5bcb7d4e84ccccc00701d71fc4665a830bbe5a35a0c2736eed77aaa80da",
    "oeis-a160326": "523693cdbff43c0b9d14e025cd0456e67ace4346934dcab0584af775bb18bd13",
    "oeis-a160325.R1": "e4c5c0800d5f181532b6362fe584dc17b8b0b34d86c551b7ca017bc3923dbf4b",
    "oeis-a254661.R2": "61b3c34253406c5eeb036411b27d810c1dc43bfdf8e199d2c3ecf71af338069c",
    "oeis-a254661": "d43377da537cc531e9d366e5782932d4f3c18e2820c5c20da91e19d1fedc1fd3",
}


def pinned(path):
    source = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != DIGEST[path.stem]:
        raise ValueError(f"Unrecognized version of {path.name}. See commit pins in README.md.")
    return source.decode()


def verify(repo, out):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env["LEAN_PATH"] = str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH")
    env["MIMALLOC_PURGE_DELAY"] = "0"
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)

    def build(name, source):
        t = time.monotonic()
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source)
        print(f"Checking {name}", flush=True)
        cmd = [lean, "-j1", "-DElab.async=false", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-R", str(out), "-o", str(src.with_suffix(".olean")), str(src)]
        proc = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
        if proc.returncode:
            print(proc.stdout[-8000:])
            print(proc.stderr[-4000:])
            proc.check_returncode()
        print(f"{name} passed in {time.monotonic()-t:.1f} s", flush=True)

    for num in ("160325", "160326", "254661"):
        build("OMAStatements/S_oeis_a" + num, pinned(repo / "statements" / f"oeis-a{num}.lean"))
    build("OMAReductions/R_oeis_a160325_R1", pinned(repo / "reductions" / "oeis-a160325.R1.lean"))
    root = "OMA.R_oeis_a160325_R1_H2_R1."
    build("OMAReductions/R_oeis_a160325_R1_H2_R1", (HERE / "MinorReduction.lean").read_text())
    for name in ("SplitProof", "Companion"):
        build(name, (HERE / f"{name}.lean").read_text())
    names = [root + "PentaSeed.three_squares", root + "main", "OMA.solution"]
    names.extend(root + "Pentagon." + name for name in (
        "largeQuat", "from_quat", "smallQuat", "flipSign", "forms", "both",
        "nonsquare_minor", "nonsquare_major", "both_signs", "both_problems"
    ))
    names.extend("PentaOrbit." + name for name in (
        "positive", "reading", "sweeping", "fixed_point", "exclude", "solveBy",
        "cert5", "cover5", "cert7", "cover7", "orientedSplit"
    ))
    build("OMAReductions/R_oeis_a254661_R2", pinned(repo / "reductions" / "oeis-a254661.R2.lean"))
    for mod in ("Frame", "SoundBound", "RangePlus2", "RangePlus3", "RangeMinus", "RangePlus4", "Billion"):
        build(mod, (HERE / f"{mod}.lean").read_text())
    names.extend("PentaBound." + name for name in (
        "box", "rangePlus2", "rangePlus3", "rangeMinus", "rangePlus4", "distinct",
        "ordinary", "exact_count", "other_coefficients", "billion"
    ))
    module = "OMAReductions.R_oeis_a254661_R3"
    build(module.replace(".", "/"), (HERE / "PentagonalReduction.lean").read_text())
    names.extend("OMA.R_oeis_a254661_R3." + name for name in (
        "covered", "main", "PentaFinite.initial", "PentaFinite.streak", "PentaFinite.certified",
        "PentaSeed.three_squares", "PentaSeed.red_three", "PentaSeed.one_mod_three",
        "PentaSeed.prime_to_three", "Pentagon.form2", "Pentagon.form3",
        "Pentagon.repeated_factor", "Pentagon.repeated_other", "Pentagon.projections",
        "Pentagon.two_images", "Pentagon.both_centers", "Pentagon.multiplier2", "Pentagon.multiplier3",
    ))
    squares = "OMAReductions.R_oeis_a160326_R2"
    build(squares.replace(".", "/"), (HERE / "SquarePentagonal.lean").read_text())
    names.extend("OMA.R_oeis_a160326_R2." + name for name in (
        "covered", "oriented", "main", "Pentagon.two_squares_repeated", "Pentagon.both_c2",
        "SquareFinite.sweep", "SquareFinite.billion", "SquareOrbit.simultaneous",
        "SquareOrbit.transport", "SquareOrbit.circuit", "SquareOrbit.normalize",
        "SquareOrbit.stabilizes", "SquareOrbit.stagnant", "SquareOrbit.no_A",
        "SquareOrbit.no_C", "SquareOrbit.no_orbit",
    ))
    audit = out / "Axioms.lean"
    audit.write_text(f"import Companion\nimport Billion\nimport {module}\nimport {squares}\n/-! Axiom audit. -/\n" +
                     "".join(f"#print axioms {x}\n" for x in names))
    report = subprocess.check_output([lean, "-R", str(out), str(audit)], cwd=project, env=env, text=True)
    print(report.rstrip())
    for name in names:
        hit = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        if not hit or not set(hit.group(1).split(", ")).issubset(ALLOWED):
            raise ValueError(f"Unexpected axiom report for {name}")
    print(f"All {len(names)} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="pentagonal-") as build_dir:
        verify(args.repo.resolve(), Path(build_dir).resolve())
