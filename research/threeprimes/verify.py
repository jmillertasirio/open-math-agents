"""Replay the three-prime theorem in a fresh directory with the pinned upstream sources."""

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
        "statements/oeis-a373634.lean",
        "OMAStatements/S_oeis_a373634",
        "290450a8735d43db63b65106aa13efbc65bc3a0f086c52f62f00a164cbb946e6",
        [],
    ],
    [
        "reductions/oeis-a373634.R2.lean",
        "OMAReductions/R_oeis_a373634_R2",
        "53df20aa1d0802a9a4435f5b93836d4a0201b05703f8f3373bbbd44badc1a125",
        ["OMA.R_oeis_a373634_R2.main"],
    ],
]
LOCAL = [
    "Linkage",
    "Anchor",
    "Quadratic",
    "Smooth",
    "Finiteness",
    "Roots",
    "Polygonal",
    "SplitRoot",
    "Eleven",
    "Sieve",
    "Density",
    "Axis",
    "Exclusion",
    "Recover",
    "CompactLaw",
    "Torsion",
    "LineEscape",
    "Reach",
    "Progressions",
    "Rigidity",
    "LogSteps",
    "Tune",
    "CircleGrid",
    "Rotation",
    "PrimeAxis",
    "MatchScale",
    "PrimeMatch",
    "NearZero",
    "Amplification",
    "Results",
    "Statement",
    "Proportion",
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
        line = re.sub(r"^@\[.*?\] ", "", line)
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
    if set(LOCAL) != {p.stem for p in HERE.glob("*.lean")}:
        raise ValueError("Local source list differs from the replay list")
    total = 0

    def check(mod, source, upstream=False, external=()):
        nonlocal total
        names = list(external) if upstream else list(declarations(source))
        if not upstream and re.search(
            r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source
        ):
            raise ValueError(f"Unexpected placeholder or trusted shortcut in {mod}")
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
        src = (repo / file).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != pin:
            raise ValueError(f"Different upstream source in {file}")
        check(mod, src.decode(), True, names)
    for mod in LOCAL:
        check(mod, (HERE / (mod + ".lean")).read_text())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="threeprimes-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay)
