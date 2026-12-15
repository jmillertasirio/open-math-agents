"""Independent small integer models of the estimates in this directory."""

import argparse
import math
import re
import struct
from collections import Counter, defaultdict
from itertools import accumulate, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sign(v):
    return (-1) ** v


def visits(N):
    """Store the border chain and coefficients of its first free gap."""

    def grow(B, terms, age):
        m = B[-1]
        yield B, sum(terms), age
        if m:
            q = m - B[-2]
            for i, v in enumerate(reversed(B[:-1]), 1):
                p = m - v
                if m + p > N:
                    break
                if i == 1 or p % q:
                    yield from grow(
                        (*B, m + p),
                        (*terms, sum(terms[-i:])),
                        0 if i == 1 else min(7, age + 1),
                    )
        for n in range(2 * m + 1, N + 1):
            yield from grow((*B, n), (0,) * len(terms) + (1,), min(7, age + 1))

    yield from grow((0,), (), 0)


def words():
    limit = 18
    # All binary words with first bit zero. Complementing preserves all borders.
    legal = defaultdict(set)
    for B, _, _ in visits(limit):
        assert B not in legal[B[-1]]
        legal[B[-1]].add(B)
    for m, row in legal.items():
        got = {
            tuple(i for i in range(m + 1) if v >> (m - i) == v & ((1 << i) - 1))
            for v in range(1 << max(0, m - 1))
        }
        assert got == row, m
    print("Binary words and legal lists agree through", limit, flush=True)


def signs():
    N = 64
    direct, other = Counter(), Counter()
    for B, d, _ in visits(N):
        if d <= 4 and d:
            direct[d, B[-1], sum(map(sign, B))] += 1
        m = B[-1]
        s = sum(map(sign, B))
        for y in range(1, N - 2 * m + 1):
            other[1, 2 * m + y, s + sign(y)] += 1
            if 3 * m + 2 * y > N:
                continue
            for u in B:
                x = 4 * m + 2 * y - u
                if x <= N:
                    other[2, x, s + sign(y) + sign(u)] += 1
                x = 6 * m + 3 * y - 2 * u
                if x <= N:
                    other[3, x, s + 2 * sign(y) + sign(u)] += 1
                if 5 * m + 4 * y <= N:
                    for v in B:
                        x = 8 * m + 4 * y - 2 * u - v
                        if x <= N:
                            other[
                                4,
                                x,
                                s
                                + sign(y)
                                + sign(u)
                                + sign(v)
                                + (sign(y) if u == v else 0),
                            ] += 1
    assert direct == other, (
        (direct - other).most_common(5),
        (other - direct).most_common(5),
    )
    print(
        "Exact joint distributions for steps 1 to 4 agree on",
        sum(direct.values()),
        "lists",
        flush=True,
    )


def pulse(z, d):
    return int(z > 0 and z % d == 0)


def K(z, d):
    return pulse(z, d) - pulse(z - 1, d) - pulse(z - 12, d) + pulse(z - 13, d)


def short_sums():
    tested = 0
    for d in (7, 8, 16, 32):
        caps = {}
        for w in range(1, 5 * d + 14):
            if 12 % math.gcd(d, w):
                continue
            stride = math.lcm(d, w)
            cap = 0
            for z in range(w):
                s = peak = 0
                for x in range(z, d + 14 + 3 * stride + w, w):
                    s -= K(x, d)
                    cap = max(s, cap)
                    assert s - peak <= 2
                    peak = min(peak, s)
                    tested += 1
            if w >= 3 * d + 13:
                assert cap == caps[w - d]
            caps[w] = cap
    # Direct comparisons on the residue formula in Shift.md.
    for q in (16, 32, 64):
        for m in range(21):
            for v in range(m + 1):
                for t in range(q * m - v - 9, q * m + 40):
                    unit, r = divmod(t, 8)
                    got = sum(q * m - v <= t - 8 * j < q * m for j in range(1, 16))
                    want = max(0, (r + v) // 8 - max(0, q * m // 8 - unit))
                    assert got == want
                    tested += 1
    print(tested, "short progression and displacement checks passed", flush=True)


def histogram(B, weights):
    return Counter(map(sum, product(*[tuple(a * v for v in B) for a in weights])))


def exact(B, w, d, Q):
    # Expand the signed pulses at every tuple, without a difference recurrence.
    m = B[-1]
    data = histogram(B, w)
    out = [0] * (sum(w) * Q + 1)
    high = 0
    loss = Counter()
    for t, num in data.items():
        for x in range(t, -2 * d - 14, -d):
            loss[x] -= num
            loss[x - 1] += num
            loss[x - 12] += num
            loss[x - 13] -= num
    for x in range(sum(w) * m, -2 * d - 14, -1):
        if loss[x] > high:
            j = max(0, (x * Q + m - 1) // m) if m else 0
            out[j] += loss[x] - high
            high = loss[x]
    assert sum(out) <= len(B) ** len(w)
    return out, data


def attached(B, s, d, Q, k, p, rem, k0):
    m = B[-1]
    q = 1 if p > m else 2
    out = [0] * (sum(s) * Q + 1)
    for chosen in product((0, 1), repeat=len(s)):
        old = tuple(v for v, t in zip(s, chosen, strict=True) if not t)
        power = sum(chosen)
        count = k**power
        if not old and power and k > 2:
            if all(
                any(12 % math.gcd(a * b, d) == 0 for a in s) for b in range(1, p + 1)
            ):
                count = 2 * k ** (power - 1)
        for j, v in enumerate(rem[old]):
            out[(sum(s) - sum(old)) * Q + (q * j + q + k0 - 1) // (q + k0)] += count * v
    return out


def subsets(d, where):
    B, Q, n = {7: (256, 4, 18), 8: (256, 4, 18), 16: (128, 2, 14), 32: (64, 1, 11)}[d]
    weights = [
        tuple(
            (2 if d == 7 else 1) * (1 << i) for i in range(d.bit_length()) if u >> i & 1
        )
        for u in range(4 if d == 7 else d)
    ]
    vals, pre = Counter(), Counter()
    for row, _, age in visits(n):
        h = len(row) - 1
        m = row[-1]
        p = m - row[-2] if h else 0
        active = sum((m - i) % p != 0 for i in row[:-1]) if h else 0
        r = age + 7 * (p * 2 > m)
        prices = {w: exact(row, w, d, Q)[0] for w in weights}
        cost = [v for w in weights for v in prices[w]]
        for i, v in enumerate(cost):
            vals[m, h, r, 2 * i] += v
            vals[m, h, r, 2 * i + 1] += v * active
        # At these long runs every predecessor is small.
        if m <= 8:
            for a in range(1, 5):
                fresh = int(a > m)
                switch = h > 0 and m - a in row and a % p
                if not (fresh or switch):
                    continue
                for k in range(B // 4, (B - m) // a + 1):
                    for i, v in enumerate(cost):
                        if v:
                            pre[k, h, fresh, i] += v
        if m <= 4:
            for p0 in range(1, m + 3):
                if p0 <= m and (m - p0 not in row or not p0 % p):
                    continue
                for k in (1, 2, 4):
                    W = (*row, *(m + (i + 1) * p0 for i in range(k)))
                    for s in weights:
                        est = attached(row, s, d, Q, k, p0, prices, k)
                        want = exact(W, s, d, Q)[0]
                        # Exact activations are the least tail sums at these knots.
                        assert all(
                            a >= b
                            for a, b in zip(
                                accumulate(reversed(est)),
                                accumulate(reversed(want)),
                                strict=True,
                            )
                        )
    if where:
        for tag, expected in (("val", vals), ("pre", pre)):
            with (where / f"base{d}.{tag}").open() as f:
                for line in f:
                    a = int(line.split(" ", 1)[0])
                    if tag == "val" and a > n:
                        break
                    if tag == "pre" and a < B // 4:
                        continue
                    m, h, r, *v = map(int, line.split())
                    assert len(v) == len(cost) * (2 if tag == "val" else 1)
                    for i, x in enumerate(v):
                        assert expected.pop((m, h, r, i), 0) == x, (tag, d, m, h, r, i)
            assert not +expected
    print(
        "Checked exact activations and extensions at step", d, "through", n, flush=True
    )


def numbers(f, k):
    return struct.unpack(f"<{k}q", f.read(8 * k))


def cache_test(folder):
    top = 26
    text = (HERE / "Weights.hpp").read_text()
    weights = [
        tuple(map(int, re.findall(r"\d+", r)))
        for r in re.findall(r"\{[0-9, \n]+\}", text)
    ]
    assert len(weights) == 31 and len(weights[24]) == 2 and len(weights[25]) == 3
    data = defaultdict(list)
    for B, d, _ in visits(top):
        data[B[-1]].append((B, d))
    num = 0
    with (
        (folder / "pairs4096.bin").open("rb") as pairs,
        (folder / "Cspec5376.bin").open("rb") as hist,
    ):
        for m in range(top + 1):
            J = Counter()
            for B, d in data[m]:
                s = sum(map(sign, B))
                for a, b in product(B, repeat=2):
                    if b <= a:
                        J[a, b, 0] += 1
                        J[a, b, 1] += s
            for a in range(m + 1):
                for b in range(a + 1):
                    assert numbers(pairs, 2) == (J[a, b, 0], J[a, b, 1])
                    num += 2
            for w in weights:
                H = Counter()
                for B, d in data[m]:
                    H.update(histogram(B, w))
                v = numbers(hist, sum(w) * m + 1)
                assert all(x == H[i] for i, x in enumerate(v))
                num += len(v)
    print(num, "conditional counts and histogram entries checked", flush=True)
    return data


def peaks(folder, data):
    num = 0
    with (
        (folder / "movement.bin").open("rb") as shift,
        (folder / "fifth.bin").open("rb") as five,
    ):
        for m in range(17):
            for pair, restrict, index in product((0, 1), (0, 1), range(7)):
                q = 4 << index
                total = (pair * q + 1) * m
                # A pair (u,v) covers the integers qu+1 through qu+v.
                by = Counter()
                for B, d in data[m]:
                    if restrict and d == 1:
                        continue
                    for u, v in product(B if pair else (0,), B):
                        for t in range(v):
                            for j in range(q * u + 1 + t, 0, -2 * q):
                                by[j] += sign(v)
                row = [0] * 25
                peak = 0
                for j in range(total, 0, -1):
                    high = max(peak, abs(by[j]))
                    row[(24 * j + total - 1) // total] += high - peak
                    peak = high
                assert tuple(row) == numbers(shift, len(row)), (
                    m,
                    pair,
                    restrict,
                    index,
                )
                num += len(row)
            row = [0] * 289
            for u in range(m + 1):
                count = Counter(v for B, d in data[m] if u in B for v in B)
                peak = 0
                for z in range(5 - 4 * m, 24):
                    joint = sum(K(z - 5 * y, 4) for y in range(1, max(1, 1 + z // 5)))
                    loss = (
                        -sum(a * K(z + 4 * v, 5) for v, a in count.items())
                        - count[0] * joint
                    )
                    if loss > peak:
                        # The successor of a pulse is grouped with it.
                        v = max(0, (6 - z) // 4)
                        r = (16 * u + m - 1) // m if m else 0
                        t = (16 * v + m - 1) // m if m else 0
                        row[17 * r + t] += loss - peak
                        peak = loss
            assert tuple(row) == numbers(five, len(row)), m
            num += len(row)
    print(num, "signed displacement and combined fifth-step cells checked", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path)
    parser.add_argument("--cache", type=Path)
    args = parser.parse_args()
    words()
    signs()
    short_sums()
    for d in (7, 8, 16, 32):
        subsets(d, args.base)
    if args.cache:
        data = cache_test(args.cache)
        if args.base:
            peaks(args.base, data)


if __name__ == "__main__":
    main()
