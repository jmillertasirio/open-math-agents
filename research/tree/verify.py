"""Rebuild the A222603 connectivity results with the pinned Lean project."""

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
ORBIT = (
    "Scale Pair Balance Scales Step Caps Barrier "
    "Dyadic Quadratic Window Crossing PracticalSplit Transfer AllSplit Power "
    "Slope Phase Range Increment Approximation Alignment Sharp "
    "Drift"
).split()
LOCAL = "Successor Visit Band Criterion Observe Paths Merge Bridge PowerBridge Sampling DivisorCover Powers SmallSum Rough PairSum Failure Skip Trail Hundred Delay Compact Offset Column Mark Grid Border Outer Middle Endpoints FiniteTree".split()
BRANCHES = "Exchange QuadraticFamily Exponents Cycles ModularPowers ExampleResidue Obstruction PatternChecks InfiniteBranches".split()
FOUNDATION = "Successor DivisorCover Powers SmallSum Rough PairSum Failure Skip".split()
QUINTUPLE = "73906b114137265339dfca6a535b4b110487d869f3f7606488cedd775c40c2e5"
PROOF = "dfb4e9e3f6dfbb5f6a300c96e6fee803905ddf06a8d9affcba68e8483a26a795"
STATEMENT = "75636f5aa06357e859552d2aa8018cd8ec7aef58af40005d4121a41688f32869"
PRIOR = "363ed7bc7636019c071a972063766ed762c15b595e3b84cd26fb5df4a241a716"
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


def verify(repo, out, replay, basic, branches):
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

    def check(mod, source, upstream=False, external=()):
        nonlocal total
        names = list(external) if upstream else list(declarations(source))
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

    def original(number, pin):
        path = repo / "statements" / f"oeis-a{number}.lean"
        src = path.read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != pin:
            raise ValueError(f"Different upstream statement in {path}")
        check(f"OMAStatements/S_oeis_a{number}", src.decode(), True)

    original(222603, STATEMENT)
    if not (basic or branches):
        original(198472, PRIOR)
        for mod in ORBIT:
            check(mod, (HERE.parent / "practical" / (mod + ".lean")).read_text())
    for mod in FOUNDATION if branches else LOCAL:
        if basic and mod in ("PowerBridge", "Sampling"):
            continue
        check(mod, (HERE / (mod + ".lean")).read_text())
    if not basic:
        original(287683, QUINTUPLE)
        path = repo / "proofs" / "oeis-a287683.lean"
        src = path.read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != PROOF:
            raise ValueError(f"Different upstream proof in {path}")
        check("Quintuples", src.decode(), True, ["Core5Ready.solution"])
        for mod in BRANCHES:
            check(mod, (HERE / (mod + ".lean")).read_text())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--basic",
        action="store_true",
        help="skip results that need other OEIS problems",
    )
    mode.add_argument(
        "--branches",
        action="store_true",
        help="check just the infinite pattern and its dependencies",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="practical-tree-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay, args.basic, args.branches)
