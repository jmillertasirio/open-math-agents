"""Generate a fresh sign trace and check it with an independent implementation."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CYCLES = HERE / "cycles.txt"
LEVELS = (60, 120, 240, 720, 1440, 7200, 14400)


def filename(prefix, q):
    return Path(f"{prefix}{q}.txt")


def run(*cmd):
    subprocess.run(cmd, check=True)


def expect_rejection(program, prefix, cycles, reason):
    p = subprocess.run([program, prefix, cycles], capture_output=True, text=True)
    if p.returncode != 1 or "Rejected:" not in p.stderr or reason not in p.stderr:
        raise RuntimeError(f"Expected rejection for {reason!r}, got {p.returncode}\n{p.stderr}")
    print(p.stderr.strip(), flush=True)


def tests(program, source, tmp):
    """Use separate files and require the intended failure for each change."""
    prefix = tmp / "tampered"
    for q in LEVELS:
        filename(prefix, q).symlink_to(filename(source, q).resolve())

    def damage(q, reason, modify):
        path = filename(prefix, q)
        data = path.read_text().splitlines()
        path.unlink()
        modify(data)
        path.write_text("\n".join(data) + "\n")
        expect_rejection(program, prefix, CYCLES, reason)
        path.unlink()
        path.symlink_to(filename(source, q).resolve())

    def replace(i, line):
        return lambda rows: rows.__setitem__(i, line)

    unit = "1 1 0 0 0 1 0 0 0 1"
    damage(60, "missing or invalid number", replace(0, "59 1"))
    damage(60, "denominator", replace(1, "7 7 0 0 0 7 0 0 0 7"))
    damage(60, "Gram", replace(1, "1 1 0 0 0 1 0 0 0 0"))
    damage(60, "unexpected data", lambda a: a.append("5"))
    damage(240, "open direction", replace(-2, "3814 0 1 0"))
    damage(240, "nonintegral action", replace(-2, "3814 0 1 2"))
    damage(240, "cell is no longer live", lambda a: a.insert(-1, a[-2]))
    damage(240, "missing or invalid number", lambda a: a.pop())

    def reorder(rows):
        i = next(i for i in range(896, len(rows)) if len(rows[i].split()) == 2)
        rows.insert(896, rows.pop(i))

    damage(720, "live cell", reorder)
    broken = tmp / "wrong-cycle.txt"
    original = CYCLES.read_text().splitlines()

    def corrupt(reason, i, line):
        data = list(original)
        data[i] = line
        if reason == 'incomplete proof':
            data = data[:i+1]
        broken.write_text("\n".join(data) + "\n")
        expect_rejection(program, source, broken, reason)

    fields = original[2].split()
    corrupt("integral trace", 2, " ".join(fields[:4] + [unit]))
    corrupt("wrong orientation", 2, " ".join(fields[:4] + ["1 1 0 0 0 -1 0 0 0 1"]))
    i = next(i for i, x in enumerate(original) if len(x.split()) == 3)
    corrupt("witness", i, "1 1 1")
    i = original.index("1399")
    corrupt("incomplete proof", i, "0")
    print("Rejected all 13 damaged traces.", flush=True)


def check(tmp, args):
    def build(program, source, *extra):
        run(args.cxx, "-std=c++20", "-O3", "-Wall", "-Wextra", *extra, HERE / source,
            "-o", program)

    if args.prefix is None:
        out = args.output or tmp / "data"
        out.mkdir()
        prefix = out / "trace"
        search = tmp / "search"
        build(search, "search.cpp")
        run(search, prefix)
    else:
        prefix = args.prefix
    program = tmp / "check"
    build(program, "check.cpp", "-fsanitize=undefined", "-fno-sanitize-recover=all")
    run(program, prefix, CYCLES)
    for q in LEVELS:
        digest = sha256()
        with filename(prefix, q).open("rb") as f:
            for part in iter(lambda: f.read(1 << 20), b""):
                digest.update(part)
        print(digest.hexdigest(), f"trace{q}.txt", flush=True)
    if args.test:
        tests(program, prefix, tmp)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    files = parser.add_mutually_exclusive_group()
    files.add_argument("--output", type=Path, help="save the trace in a new directory")
    files.add_argument("--prefix", type=Path, help="reuse a trace with this filename prefix")
    parser.add_argument("--test", action="store_true", help="also test altered traces")
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="nonagonal-signs-") as folder:
        check(Path(folder), args)
