# Three-square representations for A377224

[OEIS A377224](https://oeis.org/A377224) counts the triples of integers satisfying

$$n=x(5x+1)+\frac{y(5y+1)}2+\frac{z(5z+1)}2,\qquad y(5y+1)\le z(5z+1).$$

**Lean verifies both the zero count and the unique count for every $0\le n\le 10^9$.** There is no representation precisely at $1$. There is exactly one precisely at

$$0,2,3,5,7,14,16,19,37,43,58,61,79.$$

For example, $(-4,0,1)$ is the unique triple at $79$. The triples $(-196,85,-19998)$ and $(71,-161,19999)$ both work at $10^9$. The [Left to Solve problem](https://lefttosolve.com/p/oeis-a377224) asks for the zero count at all sizes. The unique-count question is a separate part of the OEIS conjecture.

## Results without an upper bound

Let $m=20n+2$ and suppose $n\ne1$. A representation exists if any of these conditions holds.

* $m$ has a square factor greater than one.
* At least three of the fourteen primes from 11 through 61 admit a nonzero square root of $-m$. Any of 32 pairs in [`goodPairs`](Original.lean) also suffices.
* $3\mid m$ and $-m$ has a nonzero square root at any prime in $\{11,13,17,19,23,29,37,41,47,61,73,109,127\}$, or at both primes of $(31,59)$ or $(43,53)$.
* $7\mid m$ and $-m$ has a nonzero square root at any prime in $\{11,17,23,29,31,37,43,53,73\}$, or at any two of $\{13,19,41,47,59,61\}$.

For instance, every $n=4199t+238$ with $t\ge0$ has a representation. The roots at $13,17,19$ can always be taken to be $3,7,8$. These are sufficient conditions. The remaining squarefree tail is open here.

| File | Main theorems |
|---|---|
| [Reduction.lean](Reduction.lean) · [PR 287625](https://github.com/lefttosolve2/open-math-agents/pull/287625) | Reduces the squarefree tail in the [parent reduction](../../reductions/oeis-a377224.R2.lean) to three explicit unbounded cases. The tests and the finite range are unconditional. |
| [Square.lean](Square.lean) | `FiveSquare.divisible` proves the norm equation for all nonsquarefree $m\equiv2\pmod{20}$. This proves the result recorded by [Shilun Wang, Theorem 7.4](https://arxiv.org/pdf/2611.14161). The site has flagged the step for literature review. |
| [Original.lean](Original.lean) | `FiveWays.billion`, `nonsquarefree`, `via_primes` and `progression` prove the claims in the variables of the original problem. `ordered` supplies the ordering. |
| [Unique.lean](Unique.lean) | `FiveCount.exactly_one` proves the entire unique-count list up to $10^9$. This file needs only Mathlib. |

## Counting the remaining patterns

Mark each of the fourteen primes when $-m$ has a nonzero square root there. At most two can be marked in a counterexample. Of the $\binom{14}2=91$ pairs, 32 are excluded. This leaves $1+14+91-32=74$ of the $2^{14}=16384$ patterns. The extra conditions at 3 and 7 reduce the count further.

| Which of 3 and 7 divide $m$ | Patterns left on those fourteen primes |
|---|---:|
| Neither | 74 |
| Only 3 | 9 |
| Only 7 | 7 |
| Both | 2 |

These are combinatorial counts. Conditional on being a unit at all fourteen primes, each pattern accounts for the same number of residue classes by the Chinese remainder theorem. In general a prime dividing $m$ is unmarked, and the patterns have different weights.

## Why the rotation tests work

The square completion in @chenran818's [parent proof](https://github.com/lefttosolve2/open-math-agents/pull/183579), drawing on @jared-jasinski, reduces the problem to $25k^2+u^2+v^2=m$. Legendre's theorem gives a representation by three squares. Its Lean proof comes from [@yongukpark](https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean), building on @JamesSlash and @amurthy04.

If a coordinate is divisible by five, the desired equation follows. Otherwise all three squares have residue four modulo five, and signs can be chosen so that every coordinate has residue two. If $m=p^2 d$ with $p>1$, use Legendre's theorem on $d$ and construct a quaternion of norm $p$ for which the first row of the associated matrix, with suitable signs, sums to zero modulo five. Applying this matrix gives the desired multiple of five. The argument allows composite $p$.

For the squarefree case, let $t$ be a normalized triple. At an odd prime $p$ with a nonzero root, exactly two isotropic directions are orthogonal to $t$ modulo $p$. Each gives a matrix $A$ with $A^T A=p^2I$ for which $At/p$ is integral. Sign normalization gives a new triple unless a multiple of five has been found. A move at one prime transports directions at another prime by the same matrix. This makes it possible to test combinations of primes.

The tables use 19 sets of matrices, 175 transport tables and 231 tests. For each move, the directions at the first auxiliary prime determine a permutation of the coordinates. Apply it to the point and to **all** its directions. This keeps only a representative at the first auxiliary prime. Every starting point can be put into that form, and Lean proves the same property for every successor. When testing the axis along an edge, undo that permutation on the target axis.

A bit mask for each auxiliary direction records which moves can preserve admissibility. Intersecting the masks eliminates many trials before any successor is computed. Lean checks that each necessary move is marked, using a bit set to verify distinctness of the transported indices. The Python calculation independently verifies every bit in both directions and checks both versions of the graph.

| Quantity across all 231 tests | Full graph | With permutations |
|---|---:|---:|
| Compatible states | 37,852 | 7,925 |
| Moves before masking | 534,606 | 113,069 |
| Moves after masking | 81,993 | 17,249 |
| States assigned axes | 6,342 | 1,379 |

At a realized state of minimum deletion rank, at least two moves must lead to equal or larger ranks. All states with two such moves have axes. For each such state the two remaining moves carry its primitive axis $X$ to $\pm X'$ after dividing by $p$ and permuting the coordinates. If $p^j$ divides the cross product of the point and axis at each successor, the cofactor identity gives two linear conditions modulo $p^{j+1}$ on $X\times t$. The third is $X\cdot(X\times t)=0$. The determinant is a unit at $p$, so induction gives $X\times t=0$. Primitivity and squarefreeness imply $\|X\|^2=m$. The largest listed squared norm congruent to 2 modulo 20 is 24,125,822, which is below the checked cutoff for $m$.

## Finite verification

Index the integers in the order $0,-1,1,-2,2,\ldots$ and write $w(i)=a_i(5a_i+1)/2$. Bit masks encode the sums $2w(t)+w(z)$. Shifting them by the successive differences of $w(i)$ counts possible middle indices. For existence, one hit suffices. For nonuniqueness, three distinct middle indices suffice because permuting the last two variables in a single ordered triple gives at most two distinct middle indices. Direct enumeration settles uniqueness through 86.

## Reproduction

Use [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) with `tools/oma.sh setup` completed. From the directory containing this README run

```sh
python3 verify.py
python3 audit.py --masks
```

The first command checks the parent source hashes, rebuilds the Lean files in a fresh directory, and checks the axiom reports for 74 declarations against `propext`, `Classical.choice` and `Quot.sound`. The second independently recomputes the arithmetic and finite ranges from the Lean data using only Python's standard library. Omit `--masks` for a fast check of the rotations, coverage and small counts. Lean's proofs do not call Python.
