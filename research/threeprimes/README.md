# A practical number plus one polygonal number

**The side counts with only finitely many exceptions have natural density $5/6$.** In particular, [Somu and Tran's Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) holds for a proportion tending to 100% of its candidate side counts. For every side count in the two excluded classes, 0 and 4 modulo 12, Proposition 12(a) of the same paper gives infinitely many exceptions. The proof combines a three-prime criterion with the project's formalization of this obstruction.

[Single-file proof](standalone/ThreePrimes.lean) · [Exact density theorem](Proportion.lean) · [Theorems for individual families](Results.lean) · [Mathematical argument](Proof.md)

For each integer $s>3$ with $s\not\equiv 0,4\pmod{12}$, the conjecture asks whether every sufficiently large integer $n$ has the form

$$
n=y+P_s(k),\qquad P_s(k)=\frac{k((s-2)k-(s-4))}{2},
$$

where $y$ is practical and $k$ is a nonnegative integer. A positive integer $y$ is practical if every integer from 1 to $y$ is a sum of distinct positive divisors of $y$. We allow $P_s(0)=0$.

The limiting proportion counts values of $s$. For a covered $s$, the assertion about $n$ is that only finitely many positive integers lack a representation. The threshold for $n$ may depend on $s$.

## Which side counts are covered?

| Side count | Sufficient condition on $s-2$ | Example |
| --- | --- | --- |
| Odd | Two distinct odd prime factors | $23-2=3\cdot7$ |
| $s\equiv2\pmod4$ | Two distinct odd prime factors | $62-2=2^2\cdot3\cdot5$ |
| $s\equiv8\pmod{12}$ | Three distinct odd prime factors | $212-2=2\cdot3\cdot5\cdot7$ |

Each prime count is a minimum. In the odd case an even polygonal index suffices. Lean checks all three examples in `ThreePrimes.examples`.

The three rows cover 682,047 of the 833,330 candidates below one million. [counts.py](counts.py) checks this count by a sieve and by trial division. The proof of the limiting proportion is independent of this computation. Almost every $s-2$ has at least two distinct prime factors above 3, which suffices for all three rows because $3\mid s-2$ in the last row.

Infinitely many candidates remain outside the criterion, so the full conjecture remains open here. The proof does not give the last exception for a given side count. For $s=11$, [Section 8](Proof.md#8-a-restriction-for-11-gonal-numbers) shows that, for **each fixed prime** $p\ge5$, every sufficiently large exception must make $72n+49$ a nonsquare in the $p$-adic numbers. This does not settle [A373615](https://oeis.org/A373615).

## What Lean proves

| Declaration | Meaning |
| --- | --- |
| [`ThreePrimes.Sol.local_law`](Amplification.lean) | The local theorem holds for any three distinct primes. |
| [`ThreePrimes.quadratic_tail`](Results.lean) | A quadratic with the stated congruence and practical number properties covers all sufficiently large admissible inputs. |
| [`ThreePrimes.main`](Statement.lean) | For every positive $k$, at most a fraction $1/k$ of the conjectured side counts below $X$ can fail once $X$ is sufficiently large. |
| [`ThreePrimes.five_sixths`](Proportion.lean) | The number of $s$ with $3<s<X$ and finite exception set, divided by $X$, tends to $5/6$. |
| [`ThreePrimes.eleven_tail`](Results.lean) | For each fixed prime $p\ge5$, a discriminant that is a square at $p$ suffices beyond a threshold depending on $p$. |

[Proof.md](Proof.md) explains the congruences, the construction of a positive practical summand, and the counting argument. [Rigidity.md](Rigidity.md) explains the compactness proof and [maps its steps to the Lean files](Rigidity.md#how-the-lean-proof-fits-together). Two primes allow adjustment of the real size of the multiplier while the third controls one residue.

The original [arithmetic reduction](Finiteness.lean) takes the local theorem as a hypothesis. [Results.lean](Results.lean) supplies the proof via `all_laws`. The final density theorem and the three family theorems have no unproved hypotheses. The exact interval search in Section 6 of Rigidity.md is a separate written corollary. No numerical search is needed for the Lean theorems.

## Reproduce

The [standalone file](standalone/ThreePrimes.lean) imports only Mathlib. From a project with Lean 4.33.1 and [Mathlib revision 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), place the file at the project root and run

```sh
lake env lean -j1 -DElab.async=false -o ThreePrimes.olean ThreePrimes.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v ThreePrimes'
```

The file prints axiom reports for five central results. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The standalone file contains the practical number definition and the necessary upstream lemmas. It omits the project statement's placeholder theorem entirely.

For the modular proof, use the root of this branch. Python 3.10 or later is needed for the scripts.

```sh
bash tools/oma.sh setup
python3 -B research/threeprimes/verify.py --replay
python3 -B research/threeprimes/bundle.py --check
python3 -B research/threeprimes/cover.py --self-test
python3 -B research/threeprimes/counts.py
```

[verify.py](verify.py) checks two upstream source hashes, recompiles the upstream files and 32 local modules in a fresh directory, and checks the axiom reports. All 160 local theorem checks and the upstream reduction check passed. We also ran Lean's kernel replay tool `leanchecker` on the modules and the standalone proof. [bundle.py](bundle.py) checks that the standalone file is generated from the same modules and pinned upstream excerpts.

[cover.py](cover.py) tests a single proposed $R,C,D,N$ by rational arithmetic. The self-test compares 108 small examples against explicit interval merging and checks strict endpoints. For example, `python3 -B research/threeprimes/cover.py 30 36 1 2` reports a gap at $1/1800$ and exits with status 1. That pair fails the sufficient test. No numerical cutoff for the polygonal applications was computed.

## Sources and credits

The problem is from [Somu and Tran, Journal of Integer Sequences 27 (2024), Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The project [statement](../../statements/oeis-a373634.lean) credits @niclorusso. We import the practical number and prime block results of [@jh005479-sudo's reduction](https://github.com/lefttosolve2/open-math-agents/pull/143629), which credits earlier practical number lemmas by [@timzbinden08-afk](https://github.com/lefttosolve2/open-math-agents/pull/34231). The included case $s=17$ already has a stronger, exact project result by [@poyih](https://github.com/lefttosolve2/open-math-agents/pull/286806). That solution is not used in this argument.
