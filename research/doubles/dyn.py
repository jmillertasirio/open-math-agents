from pathlib import Path
import sys
from algebra import Id, axis, good, mult, terminal
from collections import defaultdict, Counter


def graph(s):
    E = {int(x.split()[0]): [] for x in Path(f"{s}.sur").read_text().splitlines()}
    for x in Path(f"{s}.multi").read_text().splitlines():
        i, *z = map(int, x.split())
        E[i].append((tuple(z[:10]), tuple(z[10:])))
    return E


def rotate(A):
    return (*A[:1], *A[4:7], *A[1:4], *A[7:])


def search(s, limit=6, cap=400):
    E = graph(s)
    L = set(E)
    out = []
    while L:
        move = False
        H = defaultdict(list)
        for i in sorted(L):
            for m, T in E[i]:
                U = [j for j in T if abs(j) - 1 in L]
                if not U:
                    L.remove(i)
                    out.append((i, m, None))
                    move = True
                    break
                if len(U) == 1:
                    j = U[0]
                    H[i].append((rotate(m) if j < 0 else m, abs(j) - 1))
        if move:
            continue
        for n in range(1, limit + 1):
            for a in sorted(L):
                best = None
                A = [(a, Id, ())]
                seen = {(a, Id)}
                for i, M, P in A:
                    for r, b in H[i]:
                        if len(P) + 1 == n and b != a:
                            continue
                        D = mult(r, M)
                        if b == a and good(D):
                            if not best or good(D) < best[0]:
                                best = good(D), P + ((r, b),), D
                        elif len(P) + 1 < n and (b, D) not in seen and len(A) < cap:
                            A.append((b, D, P + ((r, b),)))
                            seen.add((b, D))
                if best:
                    L.remove(a)
                    out.append((a, best[1], best[2]))
                    move = True
                    break
            if move:
                break
        if not move:
            break
    W = set()
    for a, t, v in out:
        if not v:
            continue
        x, y, z = axis(terminal(v))
        N = x * x + y * y + 5 * z * z
        if N % 40 == 23:
            W.add(N)
    print(
        s,
        "n",
        len(E),
        "left",
        len(L),
        "loops",
        sorted(Counter(len(p) for a, p, d in out if d).items()),
        "exceptions",
        len(W),
        sorted(W)[-7:],
        flush=True,
    )
    return out, L, W


if __name__ == "__main__":
    for s in sys.argv[1:]:
        search(s)
