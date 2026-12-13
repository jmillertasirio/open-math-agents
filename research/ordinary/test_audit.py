"""A few negative tests against the published certificate and proof checker."""
from pathlib import Path
from audit import Auditor


def verify(lines):
    try:
        Auditor(lines).run()
        return True
    except (ValueError, StopIteration, IndexError):
        return False


def main():
    text = Path(__file__).with_name("certificate.txt").read_text().splitlines()
    if not verify(text):
        raise RuntimeError("Original verification failed")
    tests = dict(truncated=text[:-1], empty=[], duplicate=text[:1] + text)
    for kind, arg in [("I", 1), ("G", 2), ("G", -1), ("P", 1), ("A", -1),
                      ("A", 11), ("J", 3), ("J", 14)]:
        loc = next(i for i, s in enumerate(text) if s.startswith(kind) and (kind != "A" or arg != -1 or s.split()[-3:] != ["0"]*3))
        row = text[loc].split()
        row[arg] = str(int(row[arg]) + 1) if kind != "P" else "5"
        copy = text[:]
        copy[loc] = " ".join(row)
        tests[f"{kind} {arg}"] = copy
    for name, lines in tests.items():
        if verify(lines):
            raise RuntimeError(f"Mutation {name} accepted")
    print(f"Original passed and all {len(tests)} mutations rejected.")


if __name__ == "__main__":
    main()
