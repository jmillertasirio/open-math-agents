"""Rebuild the gap-list results using the pinned Lean project."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
import time
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = ("Count", "Check", "Sound")
LOCAL = "Foundation Chain Family Twin Frame Tracks Seed Leading Tiny Margin".split()
LOCAL += "Script Lifting Weights Projection Template Labels Links Contraction Signed Coefficients Series Changes".split()
LOCAL += "Prefixes Borders Shifts Children Contributions Catalogue Expansion Suffixes Recurrence".split()
LOCAL += "Residual Payments Costs Offsets Motion Early".split()
LOCAL += "Runs Fibonacci Grid Uniform Bins Histogram Locations Independent Binning Support Moments".split()
LOCAL += "Binomials StartsOnly RankCost Shifted ByGroups".split()
LOCAL += "RunSizes Dominant MarkedRun RanksSwitch Phases Bands Mass Restoration".split()
LOCAL += "RunBound TallMoment RankGrid Light LightPrices LowBound InductMoment".split()
STATEMENT = "1389c5f47bb186ac07ed8b191a174835abb1f9574a8a3343a32ec71f6d18cb3a"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(source):
    scope = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end ") and scope.pop() != line.split()[1]:
            raise ValueError(f"Unbalanced namespace near {line}")
        if line.startswith(("theorem ", "lemma ")):
            yield ".".join(scope + [line.split()[1]])
    if scope:
        raise ValueError(f"Unbalanced namespaces {scope}")


def verify(repo, out, replay):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit("Run tools/oma.sh setup at the repository root first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output(
            [lake, "env", *args], cwd=project, text=True
        ).strip()

    lean = Path(lake_env("which", "lean"))
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        MIMALLOC_PURGE_DELAY="0",
        PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
        LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"),
    )
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    total = 0

    def check(mod, source, upstream=False):
        nonlocal total
        names = [] if upstream else list(declarations(source))
        if not upstream and not names:
            raise ValueError(f"No theorem names found in {mod}")
        f = out / (mod + ".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(source + "".join(f"\n#print axioms {name}\n" for name in names))
        cmd = [
            lean,
            "-j1",
            "-DElab.async=false",
            "-R",
            out,
            "-o",
            f.with_suffix(".olean"),
        ]
        if not upstream:
            cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
        start = time.monotonic()
        proc = subprocess.run(
            cmd + [f], env=env, cwd=project, capture_output=True, text=True
        )
        if proc.returncode:
            print(proc.stdout, proc.stderr)
            proc.check_returncode()
        for name in names:
            if f"'{name}' does not depend on any axioms" in proc.stdout:
                continue
            hit = re.search(
                r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",
                proc.stdout,
            )
            if not hit or not {x.strip() for x in hit.group(1).split(",")}.issubset(
                ALLOWED
            ):
                raise ValueError(
                    f"Bad or missing axiom report for {name}\n{proc.stdout}"
                )
        total += len(names)
        print(
            f"{mod} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks",
            flush=True,
        )
        if replay and names:
            subprocess.run(
                [lean.parent / "leanchecker", "-v", mod],
                cwd=project,
                env=env,
                check=True,
            )

    src = (
        (repo / "statements" / "oeis-a005434.lean").read_bytes().replace(b"\r\n", b"\n")
    )
    if sha256(src).hexdigest() != STATEMENT:
        raise ValueError("Different upstream statement. See the pin in README.md.")
    check("OMAStatements/S_oeis_a005434", src.decode(), True)
    for mod in PARENT:
        check(mod, (HERE.parent / (mod + ".lean")).read_text())
    for mod in LOCAL:
        check(mod, (HERE / (mod + ".lean")).read_text())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[2])
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gap-lists-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay)
