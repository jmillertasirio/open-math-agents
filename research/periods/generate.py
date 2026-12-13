"""Produce finite candidate counts and split the Lean proof into small checks.

The generator only supplies data and theorem applications. Check.lean verifies
the indices, arithmetic recurrence and inequalities by kernel reduction. See
Sound.lean for the proof linking the checks to the sets of binary periods.
"""

from collections import defaultdict
from pathlib import Path
import sys
import time

WIDTH = 48


def weights(n):
    """Compute the Mertens function by sieving, then taking prefix sums."""
    mu = [0] * (n + 1)
    if n:
        mu[1] = 1
    for i in range(1, n + 1):
        for j in range(i + i, n + 1, i):
            mu[j] -= mu[i]
    for i in range(1, n + 1):
        mu[i] += mu[i - 1]
    return mu


def high(b):
    return max(0, b.bit_length() - 1)


class Spectrum:
    """Count distinct border sets containing the marks in a bit mask."""

    def __init__(self, n):
        self.weights = weights(n // 2)
        self.rows = {}

    def get(self, n, b=0):
        if n < 0 or high(b) > n:
            raise ValueError(f"invalid length {n} or required mask {b}")
        while n:
            m = high(b)
            if 2 * m < n:
                break
            b %= 1 << m
            if m == n:
                continue
            p = n - m
            if high(b) <= p:
                b |= 1 << (n % p)
                n = p + n % p
            else:
                b |= 1 << (n - 2 * p)
                n = m
        if not n:
            return 1
        row = self.rows.setdefault(b, [])
        start = 2 * m + 1
        for k in range(start + len(row), n + 1):
            x = sum(self.get(j, b) for j in range(m, (k + 1) // 2))
            for d in range(1, k // 2 + 1):
                coeff = self.weights[k // 2 // d]
                if coeff:
                    x += coeff * self.get(k - d, b | (1 << (k - 2 * d)))
            if x <= 0 or k != start + len(row):
                raise ValueError(f"unexpected count or row length at {k}, mask {b}")
            row.append(x)
        return row[n - start]


def table(by):
    """Find a small perfect hash for these particular keys.

    A key b first picks bucket b % p. Its slot is b // p plus the
    bucket offset, reduced modulo the number of rows. Lean rechecks
    the stored mask for every read, including failed hash candidates.
    """
    n = len(by)
    p = n + 1
    while True:
        p += 1
        if len({b % (p * n) for b in by}) != n:
            continue
        items = defaultdict(list)
        for b in sorted(by):
            items[b % p].append(b)
        order = sorted(items, key=lambda j: -len(items[j]))
        spot = set(range(n))
        slot = [None] * n
        offsets = [0] * p
        for i in order:
            bs = items[i]
            first = bs[0] // p
            for j in sorted(spot):
                off = (j - first) % n
                if all((b // p + off) % n in spot for b in bs):
                    break
            else:
                break
            offsets[i] = off
            for b in bs:
                pos = (b // p + off) % n
                slot[pos] = b
                spot.remove(pos)
        else:
            return slot, offsets


def pack(values, width):
    if any(x < 0 or x >= 1 << width for x in values):
        raise OverflowError(f"field does not fit in {width} bits")
    return sum(x << (j * width) for j, x in enumerate(values))


def piece(by, slot):
    positions = [0]
    vals = []
    for b in slot:
        vals.extend(by[b])
        positions.append(len(vals))
    width = max(slot).bit_length()
    lengths = [len(by[b]) for b in slot]
    return f"""let mask := ({hex(pack(slot, width))} >>> ({width}*i)) % (2^{width})
  let len := ({hex(pack(lengths, 16))} >>> (16*i)) % (2^16)
  let pos := ({hex(pack(positions, 24))} >>> (24*i)) % (2^24)
  ⟨mask, len, {hex(pack(vals, WIDTH))} >>> (48*pos)⟩"""


def data_def(by, slot, chunk=128):
    chunks = range(0, len(slot), chunk)
    code = [f"def piece_{i} (i : ℕ) : Row :=\n  {piece(by, slot[i:i+chunk])}\n" for i in chunks]

    def visit(a, b):
        if a + 1 == b:
            i = chunks[a]
            return f"piece_{i} (i-{i})"
        k = (a + b) // 2
        return f"if i < {chunks[k]} then ({visit(a,k)}) else ({visit(k,b)})"

    code.append(f"def data (i : ℕ) : Row :=\n  {visit(0, len(chunks))}\n")
    return "\n".join(code)


def margins(N, out):
    limit = N - 13
    names = []
    code = ""
    for a in range(1, limit + 1, 40):
        w = min(limit - a + 1, 40)
        key = f"margin_{a}"
        code += f"theorem {key} : Chunk (checkBands sample) {a} {w} := ⟨by decide +kernel⟩\n"
        names.append(key)
    chain = names[-1]
    for name in reversed(names[:-1]):
        chain = f"(combine {name} {chain})"
    result = f"""import Data{N}
import Bands
import Chunks

namespace PeriodCertificate.Example{N}
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

{code}
theorem checked_bands : block (checkBands sample) 1 {limit} = true :=
  (show Chunk (checkBands sample) 1 {limit} from {chain}).valid

end PeriodCertificate.Example{N}
"""
    (out / f"Margins{N}.lean").write_text(result)


def combine(names, method):
    """Balanced proof tree for a contiguous list of subintervals."""
    if len(names) == 1:
        return names[0]
    k = len(names) // 2
    return f"({method} {combine(names[:k], method)} {combine(names[k:], method)})"


def partition(N, by, slot, target):
    """Balance proofs by adding the lengths of the words checked.

    A row with many free and overlap terms may need its own subintervals.
    Splitting the row does not change any checked equality.
    """
    jobs = []

    def segment(i, j):
        if i < j:
            jobs.append((i, j, "", "⟨by decide +kernel⟩"))

    cost_so_far = first_row = 0
    for i, b in enumerate(slot):
        m = 2 * high(b) + 1
        z = len(by[b])
        cost = sum(range(m, m + z))
        if cost_so_far + cost > target:
            segment(first_row, i)
            first_row = i
            cost_so_far = 0
        if cost <= target:
            cost_so_far += cost
            continue
        code = ""
        pieces = []
        pos = 0
        while pos < z:
            k = pos
            while k < z and sum(range(m + pos, m + k + 1)) <= target:
                k += 1
            if k == pos:
                raise ValueError(f"target must be at least {N}")
            key = f"part_{i}_{pos}"
            code += f"theorem {key} : Subrow sample {i} {pos} {k-pos} := ⟨by decide +kernel⟩\n\n"
            pieces.append(key)
            pos = k
        proof = f"finish {combine(pieces, 'combineRow')} (by decide +kernel) (by decide +kernel)"
        jobs.append((i, i + 1, code, proof))
        first_row = i + 1
    segment(first_row, len(slot))
    return jobs


def generate(N, out, target=5000, perfile=10):
    if N < 14:
        raise ValueError("N must be at least 14")
    start = time.monotonic()
    counter = Spectrum(N)
    A = [counter.get(k) for k in range(N + 1)]
    by = counter.rows
    W = counter.weights
    slot, offsets = table(by)
    print(f"N={N}, a(N)={A[N]}, {sum(map(len, by.values()))} states, {len(by)} rows, "
          f"{time.monotonic()-start:.2f} seconds to generate data", flush=True)
    s = f"""import Check

namespace PeriodCertificate.Example{N}
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def locate (b : ℕ) :=
  let delta := ({hex(pack(offsets, 16))} >>> (16*(b%{len(offsets)}))) % (2^16)
  (b/{len(offsets)}+delta)%{len(slot)}

{data_def(by, slot)}
def weights (j : ℕ) : ℤ :=
  (↑(({hex(pack([1024 + m for m in W], 16))} >>> (16*j))%(2^16) : ℕ) : ℤ)-1024

def sample : Table := ⟨{len(slot)}, locate, data, weights⟩

end PeriodCertificate.Example{N}
"""
    (out / f"Data{N}.lean").write_text(s)
    limits = "set_option maxRecDepth 8192\nset_option maxHeartbeats 12000000\n"
    ns = f"PeriodCertificate.Example{N}"

    def write(name, code, imports):
        before = "".join(f"import {j}\n" for j in imports)
        (out / f"{name}.lean").write_text(f"{before}\nnamespace {ns}\n{limits}\n{code}\nend {ns}\n")

    jobs = partition(N, by, slot, target)
    files = []
    groups = []
    for pos in range(0, len(jobs), perfile):
        part = jobs[pos:pos+perfile]
        file = f"Batch{N}_{pos//perfile}"
        files.append(file)
        code = ""
        segments = []
        for i, j, prefix, proof in part:
            key = f"segment_{i}"
            segments.append(key)
            code += prefix
            code += f"theorem {key} : Chunk (testRow sample {N}) {i} {j-i} :=\n  {proof}\n\n"
        i, j = part[0][0], part[-1][1]
        group = f"group_{i}"
        groups.append(group)
        code += f"theorem {group} : Chunk (testRow sample {N}) {i} {j-i} :=\n  {combine(segments, 'combine')}\n"
        write(file, code, [f"Data{N}", "Chunks"])
    print(f"{len(jobs)} segments in {len(files)} groups", flush=True)
    margins(N, out)
    write(f"Range{N}", f"""open OMA.S_oeis_a005434

theorem weight_ok : testWeights sample {N} = true := by decide +kernel
theorem goal_ok : block (growth sample) 1 {N-13} = true := by decide +kernel

theorem checked : rows sample {N} 0 sample.size = true :=
  (show Chunk (testRow sample {N}) 0 sample.size from {combine(groups,'combine')}).valid

theorem result : ∀ n : ℕ, 1 ≤ n → n ≤ {N-13} →
    (a (n+1) : ℤ) - a n < (a (n+13) : ℤ) - a (n+12) :=
  verified weight_ok checked goal_ok

theorem last : a {N} = {A[N]} := by
  have e : ({A[N]} : ℤ) = a {N} :=
    count weight_ok checked (by decide +kernel)
  exact_mod_cast e.symm

theorem both : Margins {N-13} :=
  verifiedBands weight_ok checked (by decide) checked_bands

#print axioms both
#print axioms result
#print axioms last
""", [f"Margins{N}"] + files)
    return files


if __name__ == "__main__":
    generate(int(sys.argv[1]), Path.cwd())
