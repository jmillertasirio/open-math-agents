"""Replay the inventory results in a fresh directory with the pinned upstream sources."""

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
        "statements/oeis-a055171.lean",
        "OMAStatements/S_oeis_a055171",
        "3ef61f1d18bd3a3ab53b1ccb6f27676657274270b0be769f4a5640fe2927a9bf",
        [],
    ],
    [
        "statements/oeis-a055174.lean",
        "OMAStatements/S_oeis_a055174",
        "f1d64a8667f44f38cacbb91f230a757b7f15ae55df396ece81201ca6fb9fd29d",
        [],
    ],
    [
        "statements/oeis-a055177.lean",
        "OMAStatements/S_oeis_a055177",
        "3e797c6dddd3ef7d8f3605618238b83012def5e1ba115c9096af7e52d40faeae",
        [],
    ],
    [
        "statements/oeis-a055180.lean",
        "OMAStatements/S_oeis_a055180",
        "9ba57ad1f9ece87416104e4bff08bccab93a7aafcb59c3bf289ede5e2b192877",
        [],
    ],
    [
        "statements/oeis-a055183.lean",
        "OMAStatements/S_oeis_a055183",
        "606ab84f8a1fe61ac0154053fe3d3d24319724f5cb3074c5330ff303eb9724e4",
        [],
    ],
]
LOCAL = [
    "Fold",
    "Seeds",
    "Growth",
    "Reports",
    "Delay",
    "Span",
    "Fast",
    "Straight",
    "Energy",
    "Slow",
    "Bounded",
    "Scale",
    "Rename",
    "Singleton",
    "Results",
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
    with tempfile.TemporaryDirectory(prefix="inventory-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay)
