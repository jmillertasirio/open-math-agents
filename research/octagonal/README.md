# A255916 · one parity equation, two search windows

For the $(8,9)$ case of [OEIS A255916](https://oeis.org/A255916), we want $n=P_7(k)+P_8(x)+P_9(y)$ with $k$ integral and $x,y$ nonnegative. Write $m=210n+211$. [The parent reduction](../../reductions/OeisA255916.conjecture_1.R1.lean) splits the question into two parts. First seek integers $u,v,w$ with

$$21u^2+280v^2+15w^2=4m,\qquad u\text{ odd}.$$

The second part asks for the signs and ranges that give actual nonnegative indices. It remains open at general inputs.

**The parity equation holds if any one of the following tests succeeds.**

* A prime square divides $m$.
* $-2m$ is a nonzero square at some prime from 11 through 199.
* $23\mid m$.
* Both members of any of the [615 listed pairs](Signatures.lean) divide $m$.

These statements have no upper bound on $n$. Restricting all four tests to the 42 primes from 11 through 199 leaves fewer than one residue class in 3,505,846,951,906 unaccounted for. Further tests apply even outside these classes. The remaining question for the parity equation is equivalent to representing a restricted set of large squarefree composites by $x^2+35y^2+70z^2$.

**For the original sum with the signs included**, Lean proves every input through a billion in `Wave.billion` in [Squarefree.lean](Squarefree.lean). Two separate C++ scans verify every input through ten trillion. Lean certifies the exact search cost at both worst inputs.

## What the theorems say

Let $E(d)$ denote the displayed equation with right side $4d$. Call $d$ eligible when $d\ne1$ and $s^2d\equiv1\bmod210$ for some integer $s$. Equivalently, apart from 1 the allowed residues are $1,79,109,121,151,169$ modulo 210. The Lean namespace is `Oct.Shift`.

| Theorem | Statement |
|---|---|
| `small` in [Bridge.lean](Bridge.lean) | $E(d)$ holds at every eligible $d\le210{,}000{,}000{,}000$. |
| `checked` in [All.lean](All.lean) | At any eligible $d$, a nonzero square root of $-2d$ modulo any of the 42 primes suffices for $E(d)$. |
| `parity_at` | This gives the equation at $m=210n+211$ in the syntax of the parent reduction. |
| `on_divisor checked` | If $m=k^2d$ is eligible, it suffices to test the bound or the 42 primes on $d$. One may use any such factorization. |
| `reduce checked` | The universal eligible equation is equivalent to the remaining squarefree case above the bound, missing every prime test. |
| `parity_unless` and `sun checked` | The remaining case implies the parity hypothesis. Together with the separate sign hypothesis it gives the full OEIS conjecture. |
| `Count.exact_classes` and `Count.guaranteed` in [Density.lean](Density.lean) | Exact cardinality of the accepted set of classes of $n$ and the equation on every one of these classes. |
| `Lattice.Similitude.repeated` in [Similarity.lean](Similarity.lean) | Every eligible $d$ with a repeated prime factor satisfies $E(d)$. |
| `diagonal_iff` in [Diagonal.lean](Diagonal.lean) | At eligible $d$ the parity equation is equivalent to $x^2+35y^2+70z^2=d$ with unrestricted integer variables. |
| `Sweep.constrain` in [Stronger.lean](Stronger.lean) | Conditions on the factorization and the associated binary forms for any squarefree exception. |
| `Network.solve` and `Network.prime_powers` in [Joined.lean](Joined.lean) | The combined prime tests and the exact class count with prime squares included. |
| `Network.exact_tail` | Equivalence of the remaining diagonal problem in the single class $d\equiv1\bmod210$ with the original parity hypothesis `R1.H1`. |
| `Network.original` | The remaining diagonal question and the sign hypothesis `R1.H2` together suffice for the OEIS conjecture. |

The squarefree reduction here uses [@Alewawa's factorization step](../../reductions/OeisA255916.conjecture_1.R1.H1.R2.lean). [PR 286849](https://github.com/lefttosolve2/open-math-agents/pull/286849) supplies `Squarefree.lean`, including the finite range and the eleven primes $13,17,19,23,29,37,47,83,101,107,109$. The current extension treats the other 31 primes and includes the exact cardinality argument. [PR 286418](https://github.com/lefttosolve2/open-math-agents/pull/286418) treated the prime squares separately. Here all eligible squares are handled by a short argument at 17.

## The finite range

**The parity equation holds for every $0\le n\le1{,}113{,}951{,}567{,}870$.** Just one index in this range misses every prime test. Even the original polygonal representation is explicit at this index.

$261{,}681{,}268{,}758 = 226{,}707(3\cdot226{,}707-2)+175{,}250(7\cdot175{,}250-5)/2.$

The generalized heptagonal term is zero. See `Sweep.unique_miss` and `Sweep.trillion` in [Bounded.lean](Bounded.lean), and `Sweep.exceptional_count` in [Interval.lean](Interval.lean). For a more general statement, let $D=233{,}929{,}829{,}253{,}120$. In the six eligible progressions below $D$, precisely four integers miss all the tests.

| $d$ | $u$ | $v$ | $w$ |
|---:|---:|---:|---:|
| 37,580,212,935,001 | 3 | 725,731 | 435,807 |
| 54,953,066,439,391 | −3 | 680,120 | 2,453,495 |
| 102,402,903,031,909 | 9 | 286,463 | 5,076,971 |
| 228,024,422,731,849 | 1 | 184,270 | 7,757,105 |

Each row witnesses $E(d)$. In particular `Sweep.factor` applies whenever $m=k^2d$ with $d<D$, even if $m$ itself is arbitrarily large. By `Sweep.residual_equiv` the remaining parity question is completely reduced to eligible squarefree $d\ge D$ that miss all 42 tests.

**How the bound is checked.** Write $d=a+Wt$ with $W=223{,}092{,}870=210\cdot11\cdot13\cdot17\cdot19\cdot23$. For each of the six residues modulo 210 the first five primes leave 45,360 possible values of $a$ between zero and $W-1$. For each remaining prime $p$, mark the residues $i$ where $-2Wi$ could fail the test. Every unmarked position has a checked nonzero root. Repeat this mask by doubling and shift it by $a/W\bmod p$ to test the progression. Intersect the 37 masks and retain the bottom $2^{20}$ bits. There are just four set bits across all progressions. [Sieve.lean](Sieve.lean) proves the bit operations correct, [Bands.lean](Bands.lean) checks the tables and exceptions, and [rows.py](rows.py) generates the six finite modules, starting with [B1.lean](B1.lean). This calculation uses integer arithmetic in Lean.

## Why the prime tests work

Suppose the equation fails for an eligible $d$ and that $-2d$ has a nonzero square root modulo $p$. The proof follows integral points of fixed norm

$$K(X,Y,Z)=X^2+XY+9Y^2+70Z^2=d.$$

1. **Choose the starting point.** The lattice argument in the earlier submission supplies an integral point. [Lattice.lean](Lattice.lean) puts it in the class $X$ even, $Y$ odd, $3\nmid X$. Under the failure hypothesis any point with even $Y$ is impossible. If $X$ is even it must also be a unit at 3. These conditions leave three projective directions modulo 3, namely $(1,0,0),(1,2,1),(1,2,2)$. A cell records one of these directions together with a normalized direction modulo $p^r$.
2. **Make the first list.** A move with denominator $h$ is a matrix $A/h$ for which $K(At)=h^2K(t)$. The proof checks the six coefficients of this identity. At $p$, [Secant.lean](Secant.lean) and [First.lean](First.lean) use linear forms $a,b,c$ with $b(t)^2-a(t)c(t)=-2K(t)$ modulo $p$. The binary quadratic with coefficients $a(t),2b(t),c(t)$ has two different projective roots. The point at infinity is included when $c(t)=0$. Each parameter gives a potential move. Some moves contradict the required parity or the unit condition at 3. Intersecting the two surviving parameter lines determines the direction of $t$ modulo $p$.
3. **Remove impossible cells.** For each deletion [Steps.lean](Steps.lean) checks an integral move of denominator 3. Every possible destination for that move has a strictly smaller positive deletion rank. A realized deleted cell of least rank would contradict this rule. This argument does not require choosing the new direction modulo 3 in advance.
4. **Lift to the next power of $p$.** Starting from directions modulo $q=p^r$, choose two independent moves $At=py$ and $Bt=pz$. [Branches.lean](Branches.lean) limits $y,z$ to the previously certified lists using congruences and inverse matrices. Perpendicular linear forms at $y,z$ pull back to two conditions on $t$ modulo $pq$. Their cross product gives the lifted direction in [Joins.lean](Joins.lean). Repeat the deletion step.
5. **Reduce the number of pairs.** In the lift from $p$ to $p^2$, [Edges.lean](Edges.lean) can discard individual endpoints before taking their product. It checks identities $A'B=DA$ where $A,A'$ have denominator $p$ and $B,D$ have denominator 3. Thus $At=py$ and $Bt=3t'$ imply $A't'=py'$ with $Dy=3y'$. A decreasing rank can now rule out a proposed endpoint $y$. At $p=97$ this reduces the number of candidate pairs from 303,862 to 17,042.
6. **Force an exact line.** At the final level the high direction fixes the cell. [Terminus.lean](Terminus.lean) assigns it a primitive vector $w$. The two moves of denominator 3 have determined target cells. Pulling back perpendicular forms at their target vectors gives rows $r,s$ with $r\times s=cw$ and $3\nmid c$. If all points at the targets are parallel to their assigned vectors modulo $3^j$, both rows vanish on the source modulo $3^{j+1}$. The vector triple product then gives $t\times w=0\bmod 3^{j+1}$. Induction from $j=0$ gives exact parallelism. A checked Bézout identity makes the proportionality factor integral. Hence $d=k^2 K(w)$. Every listed norm is within the earlier bound. Scaling the small solution by the odd factor $k$, or treating a square separately, contradicts failure.

The objects in [Packed.lean](Packed.lean) are decoding functions for hints. Every mathematical use of their output is checked. Correctness does not depend on collision freedom, the search algorithm, or Python.

## Repeated factors and the remaining diagonal equation

[PR 293397](https://github.com/lefttosolve2/open-math-agents/pull/293397) handles every repeated prime factor. Write $d=p^2e$. The exceptional case $e=1$ is already a square. Otherwise, given a point of norm $e$ for $K$, we need a point of norm $d$ with even middle entry. We can scale directly when the old middle entry is even.

In the other case [SquareSeed.lean](SquareSeed.lean) supplies a first column of norm $p^2$ and odd middle entry. [Complement.lean](Complement.lean) constructs a binary form in its perpendicular plane. An index-$p$ sublattice gives a form of determinant two after dividing out $35p^2$. By reduction in [DetTwo.lean](DetTwo.lean), this gives two more perpendicular columns of norms $35p^2$ and $70p^2$. Apply the three columns to $(2X+Y,\pm Y,2Z)$. One sign makes the new middle entry divisible by four. The other entries are then even by the norm identity. Halving gives the desired point. The same even-middle-entry argument yields `diagonal_iff`.

[Binary.lean](Binary.lean) treats the existence of a square root of any of $-70,-105,-210$ modulo $d$. In particular every eligible prime works. If $d$ is squarefree and none of these three square roots exists, [Divisors.lean](Divisors.lean) requires a prime divisor obstructing each root, and two distinct such divisors for at least one root.

[Products.lean](Products.lean) gives two possibilities for an exception.

* Two distinct prime divisors have $-35$ as a nonsquare.
* $-35$ has a square root modulo $d$. For exactly one prime divisor $p$, the norm $x^2+35y^2$ can represent $4p\cdot5^j$ with both $x,y$ odd for some $j\ge0$, but cannot represent $p\cdot5^i$ for any $i\ge0$. Every other prime divisor has the opposite behavior.

There are further restrictions in the second case. [Pairing.lean](Pairing.lean) works on a finite set of points of $X^2+35Y^2+280Z^2=4d$. One involution has no fixed points. A second fixes exactly the points with $Z=0$. On each common invariant subset, the binary endpoints therefore come in even numbers. [Planes.lean](Planes.lean) adds tests at these endpoints.

For $d=pq$ with distinct primes, [Table.lean](Table.lean) tests the residues of $p,q$ modulo 24, the character of $-35$ at $p$, the square class of $p$ modulo 5 and the character of $q$ at $p$. Of 256 formal combinations in the table, the basic test accepts 152 and the refined test accepts 176. These are signature counts. No distribution of primes is assumed.

## Divisors among the 42 primes

When $p\mid d$, the two roots in the first list above coalesce. [Ramified.lean](Ramified.lean) treats the conic $K=0$ modulo $p$. At 23, [Zero23.lean](Zero23.lean) limits the possibilities to fourteen directions, then pins them to small axes. This proves $E(d)$ when $23\mid d$.

For each of the other 41 primes, [Transport.lean](Transport.lean) describes how an integral move of denominator $p$ changes the possible directions. The files `U11.lean` through `U199.lean` contain the individual tables. A joint state has one direction at 3 and two further directions at primes $p,q$ dividing $d$. [Descent.lean](Descent.lean) permits a move at any of these three primes to eliminate a state when all its destinations have smaller positive rank. [Joint.lean](Joint.lean) forces an exact axis at the remaining states using the two moves at 3. The files [C001](C001.lean) through [C115](C115.lean) supply the certificates, and [Columns.lean](Columns.lean) matches them to the list of pairs.

## How many classes does this guarantee?

Write $P$ for all 42 primes and $M=\prod_{p\in P}p$. Exactly $(p-1)/2$ nonzero squares occur in each prime field. Because $210$ is a unit modulo $M$, substituting $210n+211$ permutes the classes. The Chinese remainder theorem gives precisely

$$M-\prod_{p\in P}\frac{p+1}{2}$$

guaranteed classes of $n$ modulo $M$. This is a count for the direct prime criterion. The finite bound, square factors and additional constructions can cover further inputs.

[Network.lean](Network.lean) also counts the classes surviving the simultaneous divisor tests. At prime $p$ we have $(p-1)/2$ nonzero nonsquares. Choosing zero instead forbids zero at all the neighbors later in the list. Zero at 23 is always forbidden. The Chinese remainder theorem and disjoint addition give the count by recursion. [FactorCount.lean](FactorCount.lean) lifts this recursion to $M^2$. Each nonzero class has $p$ lifts. A zero has just $p-1$ lifts that avoid a square divisor.

| Tests | Modulus | Reciprocal of the omitted fraction, rounded down |
|---|---|---:|
| Nonzero roots | $M$ | 2,060,059,976,971 |
| Also divisibility by 23 or by a listed pair | $M$ | 3,398,616,345,313 |
| Also squares of these 42 primes | $M^2$ | 3,505,846,951,906 |

These counts are exact for the indicated tests. They do not measure the number of actual exceptions to $E(d)$.

## Two windows for the original sum

For each $k=8,9$ start at the largest affordable index $i$ for $P_k$, and decrease it until the remainder is a sum of the other two terms. The loss is the number of decreases. [range.cpp](range.cpp) tabulates the remaining pairs as bits and checks 64 inputs per word. The table only needs to reach the largest remainder in the search window. Each of two runs covered **10,000,000,000,001 inputs** including zero, with one occurrence of its maximum.

| Outer order | Largest loss | Input | Largest affordable index | Largest usable index | Witness $(k_7,x_8,y_9)$ |
|---|---:|---:|---:|---:|---|
| [8](scan8.txt) | 87 | 8,748,783,558,002 | 1,707,706 | 1,707,619 | $(18052,1707619,4910)$ |
| [9](scan9.txt) | 79 | 6,125,403,148,616 | 1,322,919 | 1,322,840 | $(-13560,9608,1322840)$ |

[Window.lean](Window.lean) uses congruences on the identity $40r+9=(10z-3)^2+40P_j(x)$ for the remaining pair. [Records.lean](Records.lean) verifies the witnesses and excludes every better index at each displayed input. The global maxima and uniqueness in the table depend on the C++ scans. The Lean proof at these two inputs is independent of those scans.

## Reproduction

Start with [the pinned Open Math Agents tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) and complete `tools/oma.sh setup`. Use Lean 4.33.1. From this directory run

```sh
python3 verify.py --jobs 2 --replay
python3 audit.py --mutations --regenerate
python3 audit_pairs.py --mutations --regenerate
python3 check_range.py --sanitize scan8.txt scan9.txt
```

The first command verifies the hashes of the parent files, rebuilds in an empty directory, checks 13,528 axiom reports across 314 local modules against `propext`, `Classical.choice` and `Quot.sound`, and invokes `leanchecker` on each local module. Use one job on smaller machines. Allow several hours. Omitting `--replay` still checks the Lean proofs and axiom reports. [Negative.lean](Negative.lean) tests rejection of seven deliberate errors on the first layer at 11.

The second command uses only the Python standard library. It reads the rotations, enumerates the whole projective plane at each new prime and obtains the next digits directly. It skips the intermediate endpoint pruning and checks all 1,344,783 candidate cells. The 68 levels contain 26,621 retained cells in total, including 9,205 terminal cells. The latter yield 227 distinct norms, the largest 16,253,147,170. It also checks five altered inputs and reproduces the six finite modules and 99 prime modules byte for byte in a temporary directory. For a quick example use `python3 audit.py --mutations --regenerate 11`. The separate [generator](generate.py) can be run from an empty directory with any subset of the 31 new primes.

The third command audits 615 pairs containing 2,206,840 sites. It finds 47,708 surviving directions and 145 distinct norms, the largest 2,078,616,106. It also checks eighteen deliberate errors, recomputes the class counts and regenerates all 156 individual and joint certificate files.

The fourth command compares both C++ scans with exhaustive enumeration at small cutoffs and checks the recorded losses by independent integer square tests. To repeat the full scans, allow a few hours and run

```sh
c++ -std=c++20 -O3 -march=native range.cpp -o range
./range 10000000000000 8
./range 10000000000000 9
```

The standalone C++20 program [scan.cpp](scan.cpp) repeats the six congruence scans with 64-bit words. It uses no generated files or Lean code. To run it separately use

```sh
c++ -std=c++20 -O3 -march=native scan.cpp -o scan
./scan
```
