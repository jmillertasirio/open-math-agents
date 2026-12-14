"""Generate and check the SHA-256 hashes of the large (7,6,7) Lean certificates.

All search output is put in an isolated build directory. The data are
hints for proved Boolean checkers. Python and C++ are not axioms.
"""

from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SPLIT = (7, 11, 13, 17, 19, 23, 31)
PAIRS = (
    (7, 11),
    (7, 13),
    (7, 17),
    (7, 19),
    (7, 23),
    (11, 13),
    (11, 17),
    (11, 19),
    (13, 17),
    (13, 19),
    (17, 19),
)
PARTS = {"A11P19": 5, "A13P19": 6, "A17P19": 9}
SOURCES = ("walk", "compress", "ahead")
SCRIPTS = ("algebra", "dyn", "form", "zap", "divide")


def columns():
    result = {}
    for p in SPLIT:
        result[f"Q27P{p}"] = [f"Q{q}P{p}" for q in (3, 9, 27)]
    for p, q in PAIRS:
        name = f"A{p}P{q}"
        prefix = []
        if name in PARTS:
            prefix = [f"{name}Base"] + [f"{name}Part{i + 1}" for i in range(PARTS[name])]
        result[name] = [*prefix, name]
    return result


def run(directory, args, **settings):
    env = dict(os.environ, STEP="160", ROUNDS="2", PYTHONDONTWRITEBYTECODE="1")
    env.update(settings)
    subprocess.run(args, check=True, cwd=directory, env=env)


def prepare(directory, sanitize=False):
    for name in SCRIPTS:
        shutil.copyfile(HERE / f"{name}.py", directory / f"{name}.py")
    for name in SOURCES:
        options = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Wno-sign-compare"]
        if sanitize:
            options.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        run(
            directory,
            [os.environ.get("CXX", "g++"), *options, str(HERE / f"{name}.cpp"), "-o", name],
        )


def column(directory, key):
    print(f"Building {key}", flush=True)
    a, b = map(int, key[1:].split("P"))
    if key.startswith("Q"):
        step = 160 if b <= 13 else (320 if b <= 19 else 400)
        run(directory, ["./walk", "split", "split", f"3,{b}", f"9,{b}", f"27,{b}"])
        run(directory, [sys.executable, "form.py", "split", str(b), "3", "9", "27"], STEP=str(step))
    else:
        step = 200 if (a, b) == (7, 11) else 320
        run(directory, ["./walk", "ar", "ram", f"{a},{b},3"])
        run(directory, [sys.executable, "form.py", "ar", str(b), str(a)], STEP=str(step))
        if key in PARTS:
            run(directory, [sys.executable, "divide.py", f"{key}:{PARTS[key]}"])


def digest(path):
    with path.open("rb") as stream:
        h = sha256()
        while block := stream.read(1 << 20):
            h.update(block)
        return h.hexdigest()


def check(directory, keys):
    expected = json.loads((HERE / "certificates.json").read_text())
    entries = columns()
    if sorted(expected) != sorted(t for names in entries.values() for t in names):
        raise ValueError("Different module list")
    files = [name for key in keys for name in entries[key]]
    for name in files:
        path = directory / f"{name}.lean"
        if digest(path) != expected[name]:
            raise ValueError(f"Different source in {path}")
    amount = sum((directory / f"{name}.lean").stat().st_size for name in files)
    print(f"Matched {len(files)} generated modules, {amount:,} bytes.", flush=True)


def generate(directory, keys, sanitize=False):
    prepare(directory, sanitize)
    for key in keys:
        column(directory, key)
        check(directory, [key])
    check(directory, keys)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=columns(), nargs="+", help="Generate selected columns")
    parser.add_argument(
        "--sanitize", action="store_true", help="Enable C++ undefined behavior checks"
    )
    parser.add_argument("--out", type=Path, help="Keep the generated files in a new directory")
    args = parser.parse_args()
    keys = args.only or list(columns())
    if args.out:
        args.out.mkdir(parents=True)
        generate(args.out.resolve(), keys, args.sanitize)
    else:
        with TemporaryDirectory(prefix="double-") as tmp:
            generate(Path(tmp), keys, args.sanitize)
