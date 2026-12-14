"""Split the large grids at batches. No dependent batch is checked in parallel with its predecessor without a shared literal checkpoint."""

from pathlib import Path
import re
import sys


def cut(name, parts):
    path = Path(name + ".lean")
    raw = path.read_text()
    ns = re.search(r"^namespace (\S+)$", raw, re.M)[1]
    end = "end " + ns + "\n"
    assert "\n" + end.rstrip() in raw
    loc = [m.start() for m in re.finditer(r"^def (?:s[0-9]+|last) : ℕ := ", raw, re.M)]
    assert loc and raw[loc[0] :].startswith("def s1 ")
    tail = raw.rindex("set_option maxRecDepth ", 0, raw.index("theorem bound "))
    k = len(loc)
    loc.append(tail)
    base = raw[: loc[0]]
    src = []
    for i in range(parts):
        start = k * i // parts
        stop = k * (i + 1) // parts
        h = name + "Part" + str(i + 1)
        data = raw[loc[start] : loc[stop]]
        if stop < k:
            j = data.index(f"def s{stop} : ℕ")
            s = data.index("\n\n", j) + 2
            base += data[j:s]
            data = data[:j] + data[s:]
        intro = f"import {name}Base\n\n/-! Elimination batches {start + 1} through {stop}. -/\n\nnamespace {ns}\n\n"
        Path(h + ".lean").write_text(intro + data + end)
        src.append(h)
    Path(name + "Base.lean").write_text(base + end)
    path.write_text(
        "".join(f"import {t}\n" for t in src)
        + f"\n/-! Assemble the certified batches. -/\n\nnamespace {ns}\n\n"
        + raw[tail:].rstrip()
        + "\n"
    )
    print(
        name,
        "batches",
        k,
        "modules",
        parts + 2,
        "sizes",
        *[Path(s + ".lean").stat().st_size for s in src],
    )


if __name__ == "__main__":
    for s in sys.argv[1:]:
        a, b = s.split(":")
        cut(a, int(b))
