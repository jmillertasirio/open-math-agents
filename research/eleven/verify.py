"""Replay the A373615 results in a fresh directory with the pinned upstream sources."""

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
PINS = [
    [
        "statements/oeis-a373615.lean",
        "OMAStatements/S_oeis_a373615",
        "a3d48a3f99e3ebf650d097a7efa5315570597d389606d7eee29164cb67c12a97",
        [],
    ],
    [
        "reductions/oeis-a373615.R1.lean",
        "OMAReductions/R_oeis_a373615_R1",
        "b182681e3ea76341b3f43ba9023a2e413fc3461f753fbfb30c51cc4da40dcf6a",
        ["OMA.R_oeis_a373615_R1.main"],
    ],
    [
        "proofs/oeis-a373615.R1.H1.lean",
        "ChainPractical",
        "3a9e4cd58f90295b8338279789e7d8f4d00ccafba5035c741b74188221d17a43",
        ["OMA_a373615_interval", "OMA_a373615_extend", "OMA.solution"],
    ],
]
LOCAL = [
    "Hendecagonal",
    "Evidence",
    "Listed",
    "Count",
    "Witness",
    "Samples",
    "Sparse",
    "Ninth",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(source):
    scope = []
    # A comment can contain text that looks like a declaration.
    # These modules have no quoted tokens or nested block comments.
    code = re.sub(r"/-.*?-/", "", source, flags=re.S)
    if "/-" in code or "-/" in code or '"' in code:
        raise ValueError("Unexpected nested comment or quoted token")
    for line in code.splitlines():
        line = line.partition("--")[0]
        line = line.removeprefix("private ")
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end ") and scope.pop() != line.split()[1]:
            raise ValueError(f"Unbalanced namespace near {line}")
        if line.startswith(("theorem ", "lemma ")):
            yield ".".join(scope + [line.split()[1]])
    if scope:
        raise ValueError(f"Unbalanced namespaces {scope}")


def verify(repo, out, replay, submission):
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
        if proc.returncode or (not upstream and "warning:" in proc.stdout):
            print(proc.stdout, proc.stderr)
            proc.check_returncode()
            raise ValueError(f"Unexpected warning in {mod}")
        report = proc.stdout.replace(f"'_private.{mod}.0.", "'")
        for name in names:
            if f"'{name}' does not depend on any axioms" in report:
                continue
            hit = re.search(
                r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",
                report,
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
                [lean.parent / "leanchecker", "-v", mod.replace("/", ".")],
                cwd=project,
                env=env,
                check=True,
            )

    for file, mod, pin, names in PINS:
        if submission and mod == "ChainPractical":
            continue
        src = (repo / file).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != pin:
            raise ValueError(f"Different upstream source in {file}")
        check(mod, src.decode(), True, names)
    for mod in ["Reduction"] if submission else LOCAL:
        check(mod, (HERE / (mod + ".lean")).read_text())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true")
    parser.add_argument(
        "--submission",
        action="store_true",
        help="check the standalone Left to Solve reduction instead of the reusable development",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="practical-eleven-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay, args.submission)
