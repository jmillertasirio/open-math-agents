"""Test the capped marked recurrence and every stored small upper bound."""

from collections import Counter
from functools import cache
from itertools import combinations, product, accumulate
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def exact(N, cap):
    # Original recurrence including the negative weights. Normalization only
    # removes endpoints and contracts the largest mark one copy at a time.
    mu = [0] * (N + 1)
    mu[1] = 1
    for i in range(1, N + 1):
        for j in range(2 * i, N + 1, i):
            mu[j] -= mu[i]
    sums = list(accumulate(mu))

    @cache
    def f(m, S):
        if not m:
            return 1
        b = max(S, default=0)
        if 2 * b >= m:
            return call(b, (*S, 2 * b - m))
        free = sum(call(i, S) for i in range(max(b, m - cap), (m + 1) // 2))
        return free + sum(
            sums[m // (2 * p)] * call(m - p, (*S, m - 2 * p))
            for p in range(1, m // 2 + 1)
        )

    def call(m, S=()):
        assert 0 <= m <= N and all(0 <= v <= m for v in S)
        return f(m, tuple(sorted({v for v in S if v and v < m})))

    return call, f.cache_clear


def binary(n):
    data = []
    for m in range(1, n + 1):
        # Recover the cap from the first free difference of the periods.
        words = {
            tuple(i for i in range(m + 1) if v[i:] == v[: m - i])
            for v in product((0, 1), repeat=m)
        }
        rows = []
        for u in words:
            p = next(b - a for a, b in zip(u, u[1:]) if b - a > m - b)
            rows.append((p, {m - i for i in u if i and i != m}))
        data.append(rows)
    return data


def test(exe, tmp, jobs):
    checks = 0
    word_checks = 0
    words = binary(17)
    for N, L in [
        (65, 1),
        (95, 2),
        (121, 3),
        (128, 9),
        (161, 16),
        (179, 34),
        (192, 75),
        (201, 201),
    ]:
        count, clear = exact(N, L)
        for m, rows in enumerate(words, 1):
            c = Counter()
            for p, s in rows:
                if p > L:
                    continue
                for k in range(4):
                    for v in combinations(sorted(s), k):
                        c[v] += 1
            for k in range(4):
                for v in combinations(range(1, m), k):
                    assert count(m, v) == c[v], (m, L, v)
                    word_checks += 1
        for B in (N, N // 3, 1):
            path = tmp / "entries"
            raw = subprocess.run(
                [exe, str(N), str(L), str(B), path],
                check=True,
                env=dict(os.environ, OMP_NUM_THREADS=str(jobs)),
                capture_output=True,
            )
            table = [0]
            for i, line in enumerate(raw.stdout.splitlines(), 1):
                t, value = map(int, line.split())
                assert t == i and value >= count(i)
                table.append(value)
            assert len(table) == N + 1
            seen = set()
            for line in path.read_text().splitlines():
                m, a, b, x = map(int, line.split())
                assert (m, a, b) not in seen and x >= count(m, (a, b))
                if not a:
                    assert table[m] == x
                seen.add((m, a, b))
            for a in range(N // 3 + 1):
                for b in range(max(1, a)):
                    lim = (B + 2 * a + b) // 4 if b else (N + a) // 2 if a else N
                    for m in range(2 * a + 1, lim + 1):
                        seen.remove((m, a, b))
                        checks += 1
            assert not seen
        clear()
    print(
        f"{word_checks:,} marked counts from binary words and {checks:,} upper bounds checked.",
        flush=True,
    )


def pulses(exe, jobs):
    # Compute independent positions in their original labelled order
    # rather than grouping equal and transposed assignments.
    weights = {
        1: [(1, ())],
        2: [(1, (1,))],
        3: [(1, (2,))],
        4: [(1, (2, 1))],
        6: [(1, (3, 2)), (1, (4, 1)), (-1, (5,))],
    }
    checks = equal = 0
    for N, L, B in [
        (45, 1, 1),
        (65, 3, 28),
        (80, 9, 80),
        (99, 16, 31),
        (112, 27, 32),
        (127, 95, 127),
    ]:
        count, clear = exact(N, L)
        K = 2 * N
        output = subprocess.run(
            [exe, str(N), str(L), str(B)],
            check=True,
            env=dict(os.environ, OMP_NUM_THREADS=str(jobs)),
            capture_output=True,
        ).stdout
        actual = [[]]
        for line in output.splitlines():
            i, *v = map(int, line.split())
            assert i == len(actual) and len(v) == 5
            actual.append(v)
        assert len(actual) == K + 1
        for col, (d, terms) in enumerate(weights.items()):
            need = [0] * (K + 1)
            for c, b in terms:
                for m in range(0, K // (d + 1) + 1):
                    for positions in product(range(m + 1), repeat=len(b)):
                        i = 2 * d * m - sum(
                            t * v for t, v in zip(b, positions, strict=True)
                        )
                        if i + d > K:
                            continue
                        value = count(m, positions)
                        if d == 1:
                            if i + 13 <= K:
                                need[i + 13] += value
                        else:
                            for j in range(d, 13, d):
                                k = i + j + int(c > 0)
                                if k <= K:
                                    need[k] += abs(c) * value
            for k in range(1, K + 1):
                assert need[k] <= actual[k][col], (N, L, B, d, k)
                checks += 1
                equal += int(need[k] == actual[k][col])
        clear()
    print(
        f"{checks:,} bounds on adverse coefficients passed, including {equal:,} equalities.",
        flush=True,
    )


def build(tmp, jobs, sanitize):
    flags = [
        "-std=c++20",
        "-O3",
        "-march=native",
        "-fopenmp",
        "-Wall",
        "-Wextra",
        "-Werror",
    ]
    if sanitize:
        flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    exe = tmp / "Bounded"
    subprocess.run(["g++", *flags, HERE / "Bounded.cpp", "-o", exe], check=True)
    test(exe, tmp, jobs)
    other = tmp / "Pulses"
    subprocess.run(["g++", *flags, HERE / "Pulses.cpp", "-o", other], check=True)
    pulses(other, jobs)
    return exe


if __name__ == "__main__":
    assert __debug__
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp), 2, True)
