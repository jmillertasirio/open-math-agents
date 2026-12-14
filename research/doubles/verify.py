"""Rebuild the (6,7) proof and check its axiom reports against a strict allowlist."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from generate import HERE, check, columns, generate

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PARENT = "FormalConjectures/OEIS/255916"
PARENT_HASH = "343e1a4e6bf541323e4a68acc5a5cde1723b4141765e42009a6f9bef736ace37"
COMMON = "Sphere Diagonal Standard Directions Catalog Rows Orbit Motion Project Descent Routes Translate RTag RRows RMotion RProject RDescent RRoutes RLook Classifier Residues Combined".split()


def names(path):
    namespace = []
    found = []
    with path.open() as lines:
        for line in lines:
            if line.startswith("namespace "):
                namespace.append(line.split()[1])
            elif line.startswith("end "):
                if not namespace or namespace.pop() != line.split()[1]:
                    raise ValueError(f"Unexpected namespace in {path}")
            elif line.startswith(("theorem ", "lemma ")):
                found.append(".".join(namespace + [line.split()[1]]))
    if namespace or not found or len(found) != len(set(found)):
        raise ValueError(f"Check declarations in {path}")
    return found


def verify_axioms(output, decls):
    seen = set()
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    for name, raw in re.findall(pattern, output):
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        if not axioms.issubset(ALLOWED):
            raise ValueError(f"Unexpected axioms for {name}: {axioms}")
        seen.add(name)
    missing = set(decls) - seen
    if missing:
        raise ValueError(f"Missing {len(missing)} axiom reports, including {sorted(missing)[:3]}")


def verify(repo, out, keys, sources, jobs, replay, sanitize):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        MIMALLOC_PURGE_DELAY="0",
        LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"),
        PATH=str(Path(lean).parent) + os.pathsep + os.environ["PATH"],
    )
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    data = (project / f"{PARENT}.lean").read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != PARENT_HASH:
        raise ValueError("The upstream problem changed. Check the revision in README.md.")
    target = out / f"{PARENT}.lean"
    target.parent.mkdir(parents=True)
    target.write_bytes(data)
    entries = columns()
    if sources is None and keys:
        generate(out, keys, sanitize)
    elif keys:
        check(sources, keys)
        for k in keys:
            for m in entries[k]:
                shutil.copyfile(sources / f"{m}.lean", out / f"{m}.lean")
        check(out, keys)
    complete = set(keys) == set(entries)
    for name in COMMON + (["Signed"] if complete else []):
        shutil.copyfile(HERE / f"{name}.lean", out / f"{name}.lean")

    def build(name):
        started = time.monotonic()
        print("Checking", name, flush=True)
        src = out / f"{name}.lean"
        decls = [] if name == PARENT else names(src)
        if decls:
            with src.open("a") as f:
                for s in decls:
                    f.write(f"\n#print axioms {s}\n")
        cmd = [
            lean,
            "-j1",
            "-DElab.async=false",
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-R",
            str(out),
            "-o",
            str(src.with_suffix(".olean")),
            str(src),
        ]
        proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        if proc.returncode != 0:
            print(proc.stdout[:2300], proc.stdout[-2300:], proc.stderr[-2300:], flush=True)
            proc.check_returncode()
        verify_axioms(proc.stdout, decls)
        if replay and decls:
            subprocess.run(
                [str(Path(lean).parent / "leanchecker"), "-v", name],
                cwd=project,
                env=env,
                check=True,
            )
        print(
            f"{name} passed in {time.monotonic() - started:.1f} s with {len(decls)} axiom checks",
            flush=True,
        )
        return len(decls)

    build(PARENT)
    total = sum(build(m) for m in COMMON)

    def branch(k):
        return sum(build(m) for m in entries[k])

    if keys:
        # Start the longest independent computations first.
        order = sorted(
            keys,
            key=lambda k: -sum((out / f"{m}.lean").stat().st_size for m in entries[k]),
        )
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            total += sum(pool.map(branch, order))
    if complete:
        total += build("Signed")
        print(f"All 18 cases and the combined theorem passed, {total} axiom checks.")
    else:
        print(
            f"Selected {len(keys)} columns passed, {total} axiom checks. Signed.lean needs all 18 columns."
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--common", action="store_true", help="Check common lemmas only")
    which.add_argument("--only", choices=columns(), nargs="+", help="Check selected columns")
    parser.add_argument(
        "--generated",
        type=Path,
        help="Reuse hash-checked Lean sources from generate.py --out",
    )
    parser.add_argument(
        "--jobs", type=int, default=1, help="Number of parallel independent columns"
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Additionally invoke leanchecker on every local module",
    )
    parser.add_argument(
        "--sanitize",
        action="store_true",
        help="Use the undefined behavior sanitizer in generation",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.generated and args.sanitize:
        parser.error("--sanitize requires generating from scratch")
    keys = [] if args.common else list(dict.fromkeys(args.only or columns()))
    with tempfile.TemporaryDirectory(prefix="check-doubles-") as tmp:
        verify(
            args.repo.resolve(),
            Path(tmp),
            keys,
            args.generated,
            args.jobs,
            args.replay,
            args.sanitize,
        )
