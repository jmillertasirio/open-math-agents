"""Compare mixed.cpp with an integer reference search and known positive cases."""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def prime(n):
    return n >= 2 and all(n % f for f in range(2, isqrt(n) + 1))


# This table is ample for d <= 20. The extra primes are for lower bounds.
INERT = tuple(q for q in range(5, 50_000, 6) if prime(q))
SPLIT = tuple(p for p in range(7, 5_000, 6) if prime(p))


@cache
def cubes(q, e):
    error = (q + 1, q * (q + 1), q*q + 1)[e % 3]
    value, rem = divmod(q**(e + 2) + error, q*q + q + 1)
    assert not rem
    return value


@dataclass
class Stats:
    prefixes: int = 0
    tails: int = 0
    survivors: int = 0
    equations: int = 0
    hits: int = 0
    max_r: int = 0


def visit(n, a, b, lower, count, stats):
    """Direct interval comparisons, arbitrary precision and closed-form counts."""
    if count == 1:
        stats.tails += 1
        # Enumerate both possible final values, including composite entries.
        x = a // (a - b)
        for r in [x - 1, x]:
            if r < lower or r % 6 != 5 or (a - 2) % r or b * r**2 > n:
                continue
            stats.survivors += 1
            stats.max_r = max(r, stats.max_r)
            f = 2
            while b * r**f <= n:
                if f % 3 != 1:
                    stats.equations += 1
                    stats.hits += a * cubes(r, f) == b * r**f + 2
                f += 1
        return

    # Test all primes up to the product bound, including those below the
    # analytic lower bound. Start from q=5 on each invocation for clarity.
    for i, q in enumerate(INERT):
        if b * q**(2 * count) > n:
            break
        if q < lower or (q + 2) * (a - b) <= a or q * (a - b) >= count * a:
            continue
        assert i + count <= len(INERT)
        least = prod(INERT[i+1:i+count])**2
        e = 2
        while b * q**e * least <= n:
            if e % 3 != 1:
                c, d = a * cubes(q, e), b * q**e
                if c > d:
                    stats.prefixes += 1
                    visit(n, c, d, q + 6, count - 1, stats)
            e += 1
    else:
        raise AssertionError("Reference prime table exhausted")


def reference(d):
    n = 10**d
    result = {}
    t = 3
    while 7 * 5**(2*t) <= n:
        stats = Stats()
        for p in SPLIT:
            if p * ((p + 3) // 2)**(2*t) > n:
                break
            visit(n, p + 2, p, (p + 3) // 2, t, stats)
        else:
            raise AssertionError("Reference prime table exhausted")
        if stats.prefixes:
            result[t] = stats
        t += 1
    return result


def run(exe, d, jobs):
    lines = subprocess.check_output([exe, str(d), str(jobs)], text=True).splitlines()
    assert lines[1] == "mixed" and lines[-2:] == ["even", "unresolved=0"]
    rows = {}
    for line in lines[2:-2]:
        data = {k: int(v) for k, v in (field.split("=") for field in line.split()[:-1])}
        t = data.pop("t")
        rows[t] = Stats(**data)
    return rows


def build(exe, source):
    subprocess.run(["g++", "-std=c++20", "-pthread", "-O3", "-Wall", "-Wextra",
                    "-Wconversion", "-I", str(HERE), "-o", exe, source], check=True)


def even_reference():
    # Odd prime supports with at least ten members. Stop as soon as
    # even the first t primes squared cannot fit with 2^e.
    n = 10**36
    for t in range(10, 28):
        stats = Stats()
        e = 1
        while 2**e * prod(INERT[:t])**2 <= n:
            visit(n, 3 * cubes(2, e), 2**e, 5, t, stats)
            e += 1
        expect = {10: Stats(4126, 39), 11: Stats(232)}.get(t, Stats())
        assert stats == expect, (t, stats)
    print("Reference check for the even case passed through 10^36.")


def positives(directory):
    # Construct equations that are known to have solutions. Choose the
    # unprocessed part y, solve A*C(y) = 2 modulo y, and recover B.
    cases = []
    for length in (1, 2, 3, 4):
        primes = INERT[:length]
        for exponents in product((2, 3, 5), repeat=length):
            y = prod(q**e for q, e in zip(primes, exponents))
            c = prod(cubes(q, e) for q, e in zip(primes, exponents))
            if gcd(y, c) != 1:
                continue
            a = (2 * pow(c, -1, y)) % y + y
            b = (a * c - 2) // y
            if b * y <= 10**36 and a <= 3*b:
                cases.append((a, b, y, length))
    assert {s[-1] for s in cases} == {1, 2, 3, 4}
    driver = directory / "positive.cpp"
    driver.write_text(r"""
#define main mixed_cli
#include "mixed.cpp"
#undef main
U read() {
    std::string s;
    std::cin >> s;
    U v=0;
    for (char c:s) v=10*v+(c-'0');
    return v;
}
int main(){
    const Primes p(50000);
    int length;
    while (std::cin >> length) {
        U a=read(), b=read(), y=read();
        Search test(b*y, p);
        if (length==1) test.last(a,b,5);
        else test.visit(a,b,0,length);
        if (!test.stats.hits) return 1;
    }
}
""")
    exe = directory / "positive"
    build(exe, driver)
    data = "".join(f"{k} {a} {b} {y}\n" for a, b, y, k in cases)
    result = subprocess.run([exe], input=data, text=True, capture_output=True, check=True)
    for _, b, y, _ in cases:
        assert f"candidate n={b*y} " in result.stderr
    print(f"Recovered all {len(cases)} constructed solutions.")


def main():
    for q in (2, 5, 11, 17):
        for e in range(6):
            n = q**e
            if n <= 50_000:
                assert len({pow(j, 3, n) for j in range(n)}) == cubes(q, e)
    even_reference()
    with tempfile.TemporaryDirectory(prefix="cube-tests-") as tmp:
        directory = Path(tmp)
        exe = directory / "mixed"
        build(exe, HERE / "mixed.cpp")
        for d in [8, 12, 16, 18, 20]:
            expect = reference(d)
            assert run(exe, d, 1) == expect
            assert run(exe, d, 4) == expect
            print(f"All mixed search counters agree for 10^{d}.")
        positives(directory)


if __name__ == "__main__":
    main()
