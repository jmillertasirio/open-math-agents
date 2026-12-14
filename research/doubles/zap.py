from pathlib import Path
import sys
from collections import Counter
from dyn import graph, search


def trim(s, merge=True):
    A = graph(s)
    E = set()
    P = []
    for line in Path(s + ".ahead").read_text().splitlines():
        c, *v = line.split()
        v = tuple(map(int, v))
        if c == "E":
            E.add((v[0], v[2:], v[1]))
        else:
            P.append((v[0], v[1:]))
    L = set(A)
    out = []
    cnt = Counter()
    for d in range(50):
        repeat = True
        while repeat:
            repeat = False
            for i in sorted(L):
                best = None
                for m, T in A[i]:
                    U = [x for x in T if abs(x) - 1 in L]
                    if len(U) > d or any((i, m, x) not in E for x in U):
                        continue
                    if not best or len(U) < len(best[1]):
                        best = (m, U)
                    if not U:
                        break
                if best:
                    repeat = True
                    out.append((i, *best))
                    L.remove(i)
                    cnt[len(best[1])] += 1
        if d > 0 and len(L) <= len(A) - len(P):
            break
    print(s, len(L), cnt)
    if merge:
        Path(s + "x.sur").write_text("".join(f"{i} 0\n" for i in sorted(L)))
        Path(s + "x.multi").write_text(
            "".join(" ".join(map(str, (i, *m, *T))) + "\n" for i in sorted(L) for m, T in A[i])
        )
        a, b, c = search(s + "x")
        assert not b
        return out, a


if __name__ == "__main__":
    for s in sys.argv[1:]:
        trim(s)
