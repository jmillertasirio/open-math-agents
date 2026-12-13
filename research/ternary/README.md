# Polygonal pairs and ternary quadratic forms

[OEIS A253187](https://oeis.org/A253187) has two statements in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/253187.lean). The first asks for positivity of a count involving generalized decagonal numbers. The second asks for representations in six pairs of polygonal orders, with signs prescribed on the first two indices.

## What Lean proves

* [ThroughBillion.lean](ThroughBillion.lean) proves **both original statements for every integer from 0 to 1,000,000,000 inclusive**. The proof checks the actual counting function and all six pairs with the required signs.
* [Five.lean](Five.lean) and [Seven.lean](Seven.lean) are complete solutions, with no upper bound, to H1 and H2 of the [integral representation reduction](../../reductions/OeisA253187.conjecture_2.R2.H2.R1.lean). These are exactly the files in [PR 285726](https://github.com/lefttosolve2/open-math-agents/pull/285726) and [PR 285713](https://github.com/lefttosolve2/open-math-agents/pull/285713). The (5,7), (7,5) and (5,9) cases in that reduction concern unrestricted integer indices. The signs in the original problem impose another condition.
* [Covered.lean](Covered.lean) proves part of H3 for (5,13). Set $M=264n+265$. The theorem `diagonal` proves $M=11(x^2+y^2)+3z^2$ whenever at least one of the following holds.

| Condition | Range |
|---|---|
| Finite verification | $n\le 10^9$ |
| Repeated prime factor | $p^2\mid M$ for some prime $p$ |
| Five | $M\bmod 5\in\{0,2,3\}$ |
| Seven | $M\bmod 7\in\{1,2,4\}$ |

The last two conditions cover 27 of the 35 classes modulo 35. Combining these with the two-prime tests below reduces the uncovered proportion to less than 3.29%. Both original conjectures still have open cases.

## The integral forms

For the four progressions the construction uses the following parameters.

| $M$ | $A$ | $B$ | $D\bmod 8AB$ | Determinant |
|---|---:|---:|---:|---:|
| $120n+37$ | 5 | 3 | 49 | 75 |
| $120n+59$ | 3 | 5 | 1 | 45 |
| $168n+89$ | 7 | 3 | 121 | 147 |
| $264n+265$ | 11 | 3 | 25 | 363 |

Choose a prime $p$ by Dirichlet's theorem so $DM=2Ap+B$. Quadratic reciprocity gives a square root of $-D$ modulo $p$ and a lift to $t^2+D=2ps$. The matrix

$$\begin{pmatrix} 2Ap&At&0\\ At&As&A\\0&A&M\end{pmatrix}$$

has determinant $A^2B$ and represents $M$ on a basis vector. Its values are $M$ times squares modulo $A$. The adjoint takes values divisible by $A$ and square modulo $B$. Both restrictions survive integral basis changes.

For a Gram matrix with diagonal $a,b,c$ and off-diagonal entries $d,e,f$ opposite those entries, put $T=ab-f^2$, $U=ac-e^2$, $H=ad-ef$. The descent reduces $a+T$ until $3a^2\le 4T$ and $3T^2\le 4aA^2B$. Hence $a\le9$ and $T\le66$. A final triangular change gives $|2f|,|2e|\le a$ and $|2H|\le T$. With $TU=aA^2B+H^2$, the remaining list can be checked exactly. The descent builds on [the determinant-one proof by @northwind-forge](https://github.com/lefttosolve2/open-math-agents/pull/210530). The target forms and the transfer modulo five are from the merged reduction by @AlbertYe2.

## Why repeated factors work

[Seed.lean](Seed.lean) proves a stronger result at determinant 363. Every $M\equiv1\bmod24$ which is a nonzero square modulo 11 is represented **primitively** by one of

$$F=11(x^2+y^2)+3z^2,\qquad G=z^2+22(x^2+xy+y^2).$$

The proof tracks a linear combination of the three coordinates equal to one at every basis change. In [AlongSeven.lean](AlongSeven.lean) this rules out an axis in $G$ when $M>1$. A binary norm transformation removes common factors of seven in $x,y$ and a denominator-seven map then works for the three nonzero square classes. In particular $F$ represents $p^2$ for each prime $p\ge5$, $p\ne11$. When $p=7$ use $(1,1,3)$.

If $M=p^2m$ and $F$ represents $m$, scale the coordinates by $p$. For $G(m)$, take a primitive vector $w$ of $F$-norm $p^2$ and extend it to a basis $(w,u,v)$ with the inner product of $w$ and $v$ divisible by $p$. Project $pu,v$ onto the plane perpendicular to $w$ and multiply by $p$ to obtain integral vectors. Dividing their Gram matrix by $11p^2$ gives an even binary form of determinant three. Binary reduction identifies this with $2(X^2+XY+Y^2)$. The result is an integral representation of $p^2G$ by $F$.

The argument is split across [Binary](Binary.lean), [Project](Project.lean), [Neighbor](Neighbor.lean) and [Factor](Factor.lean).

## The two-prime tests

[ElevenReduction.lean](ElevenReduction.lean) is the standalone reduction in [PR 286276](https://github.com/lefttosolve2/open-math-agents/pull/286276). It includes the earlier results for $M=264n+265$ and proves additional sufficient conditions for $F=M$ at all sizes.

Here a root at $p$ means a square root of $-3M$ modulo $p$. A nonzero root also requires $p\nmid M$.

| Primes | Sufficient condition |
|---|---|
| 17, 19, 23, 31, 37 | A nonzero root at each of any two distinct primes |
| 13 and 31 | A nonzero root at both |
| (17, 23), (17, 7), (23, 7), (23, 37) | A root at both members of any pair, including zero |
| 7 and one of 13, 19, 31, 37 | A root at 7 and a nonzero root at the other prime |

For each prime, consider integral matrices $T$ with $F(Tv)=p^2G(v)$ or $G(Tv)=p^2G(v)$. Their kernels modulo $p$ are planes. If $G(v)=M$ and $v$ is on a plane of the first kind, $Tv/p$ gives the desired representation. A plane of the second kind gives another integral representative of $M$ by $G$.

A nonzero root gives two distinct planes through $v$. If both give points of $G$, we test the original point and its images at a second prime $q$. The tables use the fact that scaling modulo $q$ preserves both the plane conditions and the existence of a square root. The first coordinate can thus be taken to be 0 or 1. The exact tests are in the namespace `TwoPrimes`.

For example, suppose 17 and 37 both have nonzero roots and that $F$ does not represent $M$. Up to symmetries of $G$, one can choose a point satisfying

$17\mid y+6z,\qquad 37\mid y-x,\qquad 37\mid 3x+z.$

The other plane must be $17\mid x+6z$. These points are closed under the swap of $x,y$ and the involution

$\frac{1}{17}\begin{pmatrix}17&6&2\\0&5&-4\\0&-66&-5\end{pmatrix}.$

Composing in the two orders gives neighboring points $u,w$. Each of $L=y-x$ and $L=3x+z$ satisfies $-16L(v)=17(L(u)+L(w))$. Induction shows every $L(v)$ is divisible by every power of 17. Then $M=75x^2$, impossible modulo 3. The same method for 19 and 37 gives trace $-14/19$ on the transverse coordinates and an axis of norm 26, impossible modulo 2. For the remaining axes we use primitive binary rotations.

## What remains at (5,13)

The congruences cover **96.71418440%** of a complete period of $n$. The following exact count uses only the congruences. The finite range and the repeated-factor argument apply separately.

| Part | Number of classes modulo 3,877,083,665 |
|---|---:|
| Covered | 3,749,689,845 |
| Remaining with $7\mid M$ | 3,745,280 |
| Remaining with $7\nmid M$ | 123,648,540 |

The modulus is the product of the eight primes in the tests, and 264 is a unit modulo each. For every prime, partition the residues of $M$ according as $-3M$ is zero, a nonzero square, or a nonsquare. The Chinese remainder theorem makes the counts multiplicative. [pair_audit.py](pair_audit.py) recomputes these counts, enumerates the similitudes from their Gram matrices, and checks all 17 pairs and both traces independently of the Lean code.

For squarefree $M$ outside the covered classes with $n>10^9$, the reduction leaves two open sieves. We seek $t\in\mathbb Z$ for which

$r=12n+1+54t-66t^2\ge0$

and every prime $q\equiv3\bmod4$ has even valuation in $r$. Writing $r=a^2+b^2$ then gives $M=11((a+b)^2+(a-b)^2)+3(22t-9)^2$. When $7\mid M$ we first write $n=7k+3$ and divide the companion form to get $264k+151=7c^2+22(a^2+ab+b^2)$. The two residual hypotheses are stated at the end of the Lean file.

## The finite certificates

[Wave.lean](Wave.lean) records the sums of the two static terms in a bit mask $A$. These terms are the second polygonal number and a generalized polygonal number of either sign. For the first term $P_k(x)$, the interval to the next value has width $d=(k-2)x+1$. If bit $i$ of $B_x$ is set, $P_k(x)+i$ has a representation. The next mask is

$$B_{x+1}=A\ \lor\ (B_x\gg d).$$

The kernel checks that the low $d$ bits are set in every required interval. The 73 blocks use overlapping starts and can discard high bits at any time. [Conversions.lean](Conversions.lean) relates the finite results to the count and to $F$.

## Verification

Use this branch based on [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). If needed run `tools/oma.sh setup` from the repository root first. From this directory run

```sh
python3 audit.py
python3 pair_audit.py
python3 verify.py
```

The Python scripts recompute the lists, the 73 blocks and the two-prime data. The Lean verifier pins the three parent files, builds the results in a clean directory, and checks 61 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The two exact proof submissions each declare `OMA.solution` and are checked in separate modules. The independent Python computations are outside Lean's trusted base.
