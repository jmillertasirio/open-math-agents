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

The last two conditions cover 27 of the 35 classes modulo 35. The remaining case here is squarefree $M$ above the finite range with $M\bmod5\in\{1,4\}$ and $M\bmod7\in\{0,3,5,6\}$. This branch does not claim an unrestricted solution of either original conjecture.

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

## The finite certificates

[Wave.lean](Wave.lean) records the sums of the two static terms in a bit mask $A$. These terms are the second polygonal number and a generalized polygonal number of either sign. For the first term $P_k(x)$, the interval to the next value has width $d=(k-2)x+1$. If bit $i$ of $B_x$ is set, $P_k(x)+i$ has a representation. The next mask is

$$B_{x+1}=A\ \lor\ (B_x\gg d).$$

The kernel checks that the low $d$ bits are set in every required interval. The 73 blocks use overlapping starts and can discard high bits at any time. [Conversions.lean](Conversions.lean) relates the finite results to the count and to $F$.

## Verification

Use this branch based on [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). If needed run `tools/oma.sh setup` from the repository root first. From this directory run

```sh
python3 audit.py
python3 verify.py
```

The Python audit recomputes the lists and the 73 blocks independently. The Lean verifier pins the three parent files, builds the results in a clean directory, and checks 37 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The two exact proof submissions each declare `OMA.solution` and are checked in separate modules. The independent Python computations are outside Lean's trusted base.
