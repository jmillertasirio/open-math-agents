"""Checks for rounded weighted-border histograms and their signed differences."""

from __future__ import annotations
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
COMPACT = HERE.parents[1] / "compact"


@dataclass(frozen=True)
class Job:
    n: int
    c: int
    d: int
    b: int
    marks: tuple[int, ...]

    @property
    def path(self):
        return (self.d,) if self.c == 2 * self.d else (self.d, self.c // 2)

    @property
    def last(self):
        return self.n // (self.c - sum(self.marks))

    def args(self):
        return (self.n, self.c, self.d, self.b, *self.marks)

    def check(self, heights):
        assert (
            self.c % 2 == 0
            and self.c > 2 * sum(self.marks)
            and 1 <= len(self.marks) <= 6
        )
        assert self.last < len(heights)
        for m, values in enumerate(heights[: self.last + 1]):
            s = len(self.marks)
            if s <= 3:
                assert values[s] < (1 << 64)
            else:
                # A nonconstant set has at most (m+3)/2 borders.
                r = values[3] - (m + 1) ** 3
                limit = (m + 3) // 2
                bound = r * limit ** (s - 3)
                if s == 5:
                    # x^5 + x(L-x)(x-a)^2(x+L+2a) is a cubic majorant on [0,L].
                    x = values[1] - m - 1
                    y = values[2] - (m + 1) ** 2
                    assert 0 <= x <= y <= r
                    a = y // max(1, x)
                    bound = min(
                        bound,
                        (limit**2 + 2 * a * limit + 3 * a**2) * r
                        - 2 * a * (limit + a) ** 2 * y
                        + a**2 * limit * (limit + 2 * a) * x,
                    )
                assert r >= 0 and 0 <= bound and bound + (m + 1) ** s < 1 << 64, (m, s)

    def read(self, path):
        with path.open() as f:
            prev = (-1, 0, 0)
            for line in f:
                m, q, r, v = map(int, line.split())
                assert prev < (m, -q, r) and 0 <= m <= self.last and 0 <= r < self.d
                assert 0 < v < 1 << 64 and 0 <= q <= sum(
                    a * m // self.b for a in self.marks
                )
                prev = m, -q, r
                yield m, q, r, v

    def differences(self, rows):
        """Two-sided bounds, with both endpoints valid through self.n."""
        K, C, d, B, *a = self.args()
        k = sum(self.path)
        low = [0] * (K + 1)
        high = [0] * (K + 1)
        for m, q, r, v in rows:
            hi = min(sum(a) * m, q * B + sum(min(B - 1, x * m) for x in a))
            lo = q * B + (r - q * B) % d
            hi -= (hi - r) % d
            assert lo <= hi
            i = C * m + k - hi
            j = C * m + k - lo
            if i <= K:
                high[i] += v
            if j <= K:
                low[j] += v
        for values in (low, high):
            for stride in self.path:
                for i in range(stride, K + 1):
                    values[i] += values[i - stride]
            values.extend([0] * 13)

        def compare(x, y):
            return [x[i] + x[i - 13] - y[i - 1] - y[i - 12] for i in range(K + 1)]

        lower = compare(low, high)
        upper = compare(high, low)
        assert all(x <= y for x, y in zip(lower, upper, strict=True))
        return lower, upper


def validate_heights(path, cap=0, need=1536):
    h = [[1, 1, 1, 1]]
    with path.open() as f:
        for i, line in enumerate(f, 1):
            m, *v = map(int, line.split())
            assert m == i and len(v) == 4 and 1 <= v[0] and v == sorted(v)
            assert all(v[j] <= v[0] * (i + 1) ** j for j in range(4))
            h.append(v)
    assert len(h) == need + 1
    with (COMPACT / "charge.tsv").open() as f:
        next(f)
        for i, row in enumerate(h):
            j, A, _, _, t, *_ = map(int, next(f).split())
            assert i == j and row[0] <= A and row[1] <= t + A + int(i == 0)
            if not cap or i <= cap:
                assert row[:2] == [A, t + A]
    return h


def word_table(n):
    words = []
    for m in range(n + 1):
        sets = {
            tuple(j for j in range(m + 1) if w[:j] == w[m - j :])
            for w in product((0, 1), repeat=m)
        }
        words.append(sets)
    return words


def first_free(v):
    return next((b - a for a, b in reversed(list(zip(v, v[1:]))) if b > 2 * a), 0)


def polynomials(words, job, limit):
    exact = [0] * (job.n + 1)
    table = Counter()
    for m, sets in enumerate(words):
        if m > job.last:
            break
        for v in sets:
            # No rounding, bin, or projection in the exact calculation.
            x = {0: 1}
            y = {(0, 0): 1}
            for w in job.marks:
                old = x
                x = Counter()
                for u in v:
                    for i, t in old.items():
                        x[i + w * u] += t
                old = y
                y = Counter()
                for u in v:
                    for (q, r), t in old.items():
                        y[q + w * u // job.b, (r + w * u) % job.d] += t
            for i, t in x.items():
                start = job.c * m - i + sum(job.path)
                if start <= job.n:
                    exact[start] += t
            cut = (job.n - (job.c - sum(job.marks)) * m) // job.b + len(job.marks)
            k = sum(w * m // job.b for w in job.marks)
            for (q, r), t in y.items():
                if k - q <= cut:
                    table[m, q, r] += t
    for d in job.path:
        for i in range(d, job.n + 1):
            exact[i] += exact[i - d]
    exact.extend([0] * 13)
    return table, [
        exact[i] + exact[i - 13] - exact[i - 1] - exact[i - 12]
        for i in range(limit + 1)
    ]


def build(folder, jobs, sanitize):
    flags = "-std=c++20 -march=native -O3 -fopenmp -Wall -Wextra -Werror".split()
    if sanitize:
        flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    for source in ("Height", "Histogram"):
        subprocess.run(
            ["g++", *flags, HERE / (source + ".cpp"), "-o", folder / source], check=True
        )

    def run(program, args, name):
        start = time.monotonic()
        p = folder / name
        with p.open("wb") as out, (folder / (name + ".log")).open("wb") as err:
            subprocess.run(
                [folder / program, *map(str, args)],
                check=True,
                cwd=folder,
                env=dict(os.environ, OMP_NUM_THREADS=str(jobs)),
                stdout=out,
                stderr=err,
            )
        if time.monotonic() - start > 1:
            print(f"{name} took {time.monotonic() - start:.1f} seconds", flush=True)
        return p

    return run


def test(run):
    n = 16
    words = word_table(n)
    for cap in (0, 1, 3, 5, 9, 16):
        h = validate_heights(run("Height", (128, cap), "small"), cap, 128)
        for m, sets in enumerate(words):
            assert [
                sum(len(v) ** j for v in sets if not cap or first_free(v) <= cap)
                for j in range(4)
            ] == h[m], (m, cap)
    total = 0
    rows = 0
    for C, D, A in (
        (8, 4, (3,)),
        (14, 7, (2, 4)),
        (16, 8, (1, 2, 4)),
        (36, 18, (1, 1, 1, 6)),
        (48, 24, (12, 6, 3, 2)),
        (64, 8, (1, 2, 4, 16)),
        (64, 32, (16, 8, 4, 2, 1)),
        (128, 64, (32, 16, 8, 4, 2, 1)),
    ):
        for B in (1, 5, 2 * D, 87):
            spec = Job(C * n, C, D, B, A)
            spec.check(h)
            path = run("Histogram", spec.args(), "test")
            actual = list(spec.read(path))
            required, delta = polynomials(words, spec, spec.n)
            assert {tuple(x[:3]): x[3] for x in actual if x[0] <= n} == required, (
                C,
                D,
                B,
            )
            lo, hi = spec.differences(x for x in actual if x[0] <= n)
            assert all(x <= v <= y for x, v, y in zip(lo, delta, hi, strict=True))
            if B == 1:
                assert lo == hi == delta
            total += len(delta)
            rows += len(required)
    print(
        f"{rows:,} histogram cells and {total:,} signed bounds match direct word calculations.",
        flush=True,
    )


def workload(path=HERE / "jobs.txt"):
    data = {}
    for line in path.read_text().splitlines():
        name, K, C, d, B, *a = line.split()
        j = Job(int(K), int(C), int(d), int(B), tuple(map(int, a)))
        assert name.isalnum() and name not in data and j.b >= 1 and j.c % 2 == 0
        assert j.n <= 65536 and 0 < j.last <= 1536 and 2 <= j.d <= 256
        assert j.c == 2 * j.d or (j.d in (8, 16, 32) and 2 * j.d < j.c <= 128)
        data[name] = j
    return data


def compute(run, folder, selected=None):
    data = workload()
    hh = folder / "heights"
    if not hh.exists():
        run("Height", (1536, 0), "heights")
    height = validate_heights(hh)
    for name, j in data.items():
        if selected and name not in selected:
            continue
        j.check(height)
        raw = run("Histogram", j.args(), name + ".txt")
        lo, hi = j.differences(j.read(raw))
        assert len(lo) == len(hi) == j.n + 1
    if selected:
        assert set(selected) <= set(data)


def main():
    assert __debug__
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--only", nargs="+")
    args = parser.parse_args()
    assert 1 <= args.jobs <= 64
    if args.save:
        q = args.save.resolve()
        q.mkdir(exist_ok=True, parents=True)
        compute(build(q, args.jobs, args.sanitize), q, args.only)
    else:
        if args.only:
            parser.error("--only requires --save")
        with tempfile.TemporaryDirectory() as tmp:
            test(build(Path(tmp), args.jobs, args.sanitize))


if __name__ == "__main__":
    main()
