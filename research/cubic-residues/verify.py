"""Build the A123365 research results from the pinned project sources, offline."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
INPUTS = {
    "statements/oeis-a123365": "98e21875491eb85ba7a8d6cad10e28fca4a27d9bf8eb65b1dd75c74084094f7a",
    "reductions/oeis-a123365.R1": "2bf9b0d455fa608212f6a3ec64ece73a9fd516b57d7cfc715af9c463beab4623",
    "reductions/oeis-a123365.R1.H2.R1": "dabdaee0b4b73a1976901dd9ece50ae5932bfc38ecad79488de21d5993773f79",
    "reductions/oeis-a123365.R1.H2.R1.H1.R1": "adde11ad1a66d46fa4d086116537d691302457733d6ded0c6b24aeb9fd619d63",
    "reductions/oeis-a123365.R1.H2.R1.H1.R1.H1.R1": "ec95f7cd139973cca7b61eb6d1fd68a1d5be6601632393c4e03a65c672ecb677",
}
PARTS = ("EvenHigher", "EvenSquare", "OddPair")
DEPENDENCIES = ("Chain", "Density", "Comparison", "SieveCost", "PrimeRange", "Support", "Classify",
                "Intervals", "IntervalProof", "FixedSupport", "Twelve", "EffectiveReduction")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(repo: Path, out: Path, jobs: int, support_only: bool) -> None:
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"No prepared Lean project at {project}. Run tools/oma.sh setup first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args: str) -> str:
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH")
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env["MALLOC_MMAP_THRESHOLD_"] = "65536"

    def build(name: str, data: bytes, strict: bool = True) -> None:
        print(f"Checking {name}", flush=True)
        src = out / f"{name}.lean"
        src.parent.mkdir(exist_ok=True, parents=True)
        src.write_bytes(data)
        start = time.monotonic()
        opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if strict else []
        subprocess.run(
            [lean, "-j1", *opts, "-R", str(out), "-o", str(out / f"{name}.olean"), str(src)],
            cwd=project, env=env, check=True,
        )
        print(f"{name} passed in {time.monotonic() - start:.1f} s", flush=True)

    for key, digest in INPUTS.items():
        data = (repo / f"{key}.lean").read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Different source revision for {key}. Check the pin in README.md.")
        directory, stem = key.split("/")
        lib = "OMAStatements/S_" if directory == "statements" else "OMAReductions/R_"
        build(lib + re.sub(r"[^a-zA-Z0-9]", "_", stem), data, strict=False)

    # Every individual project submission is required to name its
    # theorem OMA.solution. Rename just that theorem in temporary copies.
    for part in PARTS:
        data = (HERE / f"{part}.lean").read_bytes()
        if data.count(b"OMA.solution") != 1 or data.count(b"theorem OMA.solution :") != 1:
            raise SystemExit(f"Unexpected proof declaration in {part}")
        build("Join" + part, data.replace(b"OMA.solution", ("OMA.solution" + part).encode()))
    for name in DEPENDENCIES:
        build(name, (HERE / f"{name}.lean").read_bytes())

    names = ["OMA.solution" + part for part in PARTS]
    names += ["CubicResidues." + x for x in ("twoInert", "mixedMinimum", "inertMinimum", "atMostThree", "twelve")]
    names += ["OMA.CubeThreshold.effective", "OMA.CubeThreshold.nextDigit",
              "OMA.CubeThreshold.modularTest", "OMA.R_oeis_a123365_R1_H1_R2.main"]
    imports = ["Twelve", "EffectiveReduction"]
    if not support_only:
        def module(name: str) -> None:
            build(name, (HERE / f"{name}.lean").read_bytes())

        for name in ("Bounds", "Search", "Coverage"):
            module(name)
        # Each group of disjoint kernel computations has the same import.
        with ThreadPoolExecutor(max_workers=jobs) as workers:
            list(workers.map(module, ("BlockA", "BlockB", "BlockC", "BlockD")))
        module("Range")
        imports.append("Range")
        names += ["CubicResidues.fromCertificate", "CubicResidues.Check.verified",
                  "CubicResidues.through10_24"]
    audit = out / "Audit.lean"
    audit.write_text("".join(f"import {module}\n" for module in imports)
                     + "".join(f"#print axioms {x}\n" for x in names))
    text = subprocess.check_output([lean, "-R", str(out), str(audit)], cwd=project, env=env, text=True)
    for name in names:
        row = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text)
        if row is None or not set(row[1].split(", ")).issubset(ALLOWED):
            raise SystemExit(f"Unexpected axiom report for {name}\n{text}")
    print(text.rstrip())
    print(f"All {len(names)} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                        help="Number of simultaneous certificate files")
    parser.add_argument("--support-only", action="store_true",
                        help="Skip the exhaustive modulus bound")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cube-check-") as build_dir:
        verify(args.repo.resolve(), Path(build_dir).resolve(), args.jobs, args.support_only)
