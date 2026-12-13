"""Check the four-cube theorems in a fresh build directory.

Run after tools/oma.sh setup in a checkout of Open Math Agents. This uses
only the local Lean toolchain, Mathlib and the verified classical proof.
"""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
CLASSICAL_HASH = "06235aa4eeac1b7382713bfaae861f2a6b54d77f94172fdfa31519f434ac1922"


def classical_source(repo: Path) -> str:
    """Retain only the proved helper declarations used by the all-classes theorem."""
    path = repo / "proofs" / "mo-289554.lean"
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != CLASSICAL_HASH:
        raise ValueError(f"unexpected version of {path}, see the pinned source in AllBillion.lean")
    lines = data.decode("utf-8").splitlines()
    last = lines.index("end OMA.FourCubesDivisible")
    # The original first import supplies a different problem statement.
    # The extracted lemmas are self-contained over Mathlib.
    return "\n".join(["import Mathlib", *lines[1:last + 1]]) + "\n"


def verify(repo: Path, build: Path, selection: str) -> None:
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"No prepared project at {project}. Run tools/oma.sh setup first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    env = os.environ.copy()
    env["MALLOC_MMAP_THRESHOLD_"] = "65536"
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")

    def check(name: str) -> None:
        print(f"Checking {name}", flush=True)
        start = time.monotonic()
        if name != "ClassicalParts":
            shutil.copyfile(HERE / f"{name}.lean", build / f"{name}.lean")
        subprocess.run(
            [lake, "env", "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
             "-R", str(build), "-o", str(build / f"{name}.olean"), str(build / f"{name}.lean")],
            cwd=project, env=env, check=True,
        )
        print(f"{name} passed in {time.monotonic() - start:.1f} s", flush=True)

    if selection in ("all", "infinite", "density"):
        (build / "ClassicalParts.lean").write_text(classical_source(repo), encoding="utf-8")
        check("ClassicalParts")
        check("InfiniteBillion")
        check("AllBillion")
    if selection in ("all", "density"):
        check("DenseSection")
        check("SieveInfinity")
        check("GlobalDensity")
    if selection in ("all", "heights"):
        check("SharpHeight")
        check("SharpBillion")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1],
                        help="path to the Open Math Agents checkout")
    parser.add_argument("--only", choices=["all", "infinite", "density", "heights"], default="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="four-cubes-") as directory:
        verify(args.repo.resolve(), Path(directory), args.only)
