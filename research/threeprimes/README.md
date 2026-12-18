# A practical number plus one polygonal number

**Proposed result.** [Somu and Tran's Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) holds for a proportion tending to 100% of its candidate side counts. The proof below combines a written argument with a Lean reduction. One central lemma still needs formalization.

For each integer $s>3$ other than 0 or 4 modulo 12, the conjecture asks whether every sufficiently large integer $n$ has the form

$$
n=y+P_s(k),\qquad P_s(k)=\frac{k((s-2)k-(s-4))}{2},
$$

where $y$ is practical and $k$ is a nonnegative integer. A positive integer $y$ is practical if every integer from 1 to $y$ is a sum of distinct positive divisors of $y$. We allow $P_s(0)=0$.

## Which side counts are covered?

| Side count | Sufficient condition on $s-2$ | Example |
| --- | --- | --- |
| Odd | Two distinct odd prime factors | $23-2=3\cdot7$ |
| $s\equiv2\pmod4$ | Two distinct odd prime factors | $62-2=2^2\cdot3\cdot5$ |
| $s\equiv8\pmod{12}$ | Three distinct odd prime factors | $212-2=2\cdot3\cdot5\cdot7$ |

In each row the condition is a minimum. For each covered $s$, **only finitely many** positive integers $n$ can fail to have a representation. For odd $s$ the proof even gives an even polygonal index. A separate threshold is allowed for each $s$.

The three rows cover 682,047 of the 833,330 candidates below one million. [counts.py](counts.py) checks this count by a sieve and by trial division. The proof of the limiting proportion is independent of this computation. Almost every $s-2$ has at least two distinct prime factors above 3, which suffices for all three rows because $3\mid s-2$ in the last row.

This leaves infinitely many side counts outside the criterion. It does not identify the last exception for any of the rows. For $s=11$, [Section 8](Proof.md#8-a-restriction-for-11-gonal-numbers) shows that, for **each fixed prime** $p\ge5$, every sufficiently large exception must make $72n+49$ a nonsquare in the $p$-adic numbers. This does not settle [A373615](https://oeis.org/A373615).

## How to review the proof

1. [Proof.md](Proof.md) derives a criterion for a general integral quadratic. Assuming a representation fails, congruences modulo several practical numbers give the same small integer. Three independent prime powers make the combined modulus large enough to force an equality. A final practical divisor construction contradicts failure.
2. [Rigidity.md](Rigidity.md) proves the local theorem used to obtain those small integers. The key step uses two primes to adjust the real size of a multiplier while preserving information at the third prime. Section 6 gives an exact search for sufficient constants. Its termination proof does not give a feasible runtime.
3. [Linkage.lean](Linkage.lean) states the local theorem as `ThreePrimes.LocalLaw`. [Finiteness.lean](Finiteness.lean) proves the quadratic criterion assuming this law for the chosen triple. [Polygonal.lean](Polygonal.lean) applies it to each row and [Eleven.lean](Eleven.lean) proves the separate discriminant restriction.
4. [Density.lean](Density.lean) proves `almost_covered` without the local theorem. Its `relative` theorem takes `Laws` as a hypothesis. This explicitly records the remaining formalization work. See also [Sieve.lean](Sieve.lean).

The existing project reduction establishes density zero of exceptional **inputs** for each candidate side count. Here the stronger finiteness conclusion is sought for almost all **side counts**. The central compactness argument in [Rigidity.md](Rigidity.md) is a written proof only. This research branch carries no claim of a completed Lean proof of that step or of the full conjecture.

## Reproduce

Use this branch's repository root after the normal project setup.

```sh
bash tools/oma.sh setup
python3 -B research/threeprimes/verify.py --replay
python3 -B research/threeprimes/cover.py --self-test
python3 -B research/threeprimes/counts.py
```

[verify.py](verify.py) checks the hashes of the two upstream sources and recompiles them and the eleven local modules in a fresh directory. On Lean 4.33.1 the run passed 59 axiom checks, 58 local theorems plus the imported reduction, and independent replay by `leanchecker`. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The original project statement contains its standard placeholder. The proofs use its definitions and do not depend on the placeholder theorem.

[cover.py](cover.py) tests a single proposed $R,C,D,N$ by rational arithmetic. The self-test compares 108 small examples against explicit interval merging and checks strict endpoints. For example, `python3 -B research/threeprimes/cover.py 30 36 1 2` reports a gap at $1/1800$ and exits with status 1. That pair fails the sufficient test. No numerical cutoff for the polygonal applications was computed.

## Sources and credits

The problem is from [Somu and Tran, Journal of Integer Sequences 27 (2024), Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The project [statement](../../statements/oeis-a373634.lean) credits @niclorusso. We import the practical number and prime block results of [@jh005479-sudo's reduction](https://github.com/lefttosolve2/open-math-agents/pull/143629), which credits earlier practical number lemmas by [@timzbinden08-afk](https://github.com/lefttosolve2/open-math-agents/pull/34231). The included case $s=17$ already has a stronger, exact project result by [@poyih](https://github.com/lefttosolve2/open-math-agents/pull/286806). That solution is not used in this argument.
