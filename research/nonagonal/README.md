# A generalized heptagonal number, a pentagonal number and a nonagonal number

For every integer $n\ge 0$ there is a representation

$$n=\frac{5a^2-3a}{2}+\frac{3b^2-b}{2}+\frac{7c^2-5c}{2},\qquad
a\in\mathbb Z,\quad b,c\in\mathbb N.$$

We can require $\gcd(10a-3,6b-1,14c-5)=1$. This is the $(5,9)$ case
of the first list in [Sun's A255916 conjecture](https://oeis.org/A255916).

**Verification status.** This is a computer-assisted argument. There are
two independent kinds of verification.

* Lean proves the existence of a primitive representation with all
  indices allowed to be signed, unconditionally. It also proves that the
  sign condition below implies the stated result with the definitions
  in Formal Conjectures. See [Roots.lean](Roots.lean) and
  [A255916.lean](A255916.lean). The theorem `Nona.sun_759` takes
  `Nona.SignCondition n` as an explicit hypothesis.
* The sign argument below uses a finite calculation checked in C++.
  [check.cpp](check.cpp) implements the checks. They have not been
  formalized in Lean. The theorem above relies on both parts.

## Reproducing the calculation

With Python 3.11 or later and a recent GCC supporting C++20,
128-bit integers and the undefined behavior sanitizer, run

```sh
python3 verify_signs.py --test
```

This builds [search.cpp](search.cpp) and generates approximately 293 MB
of temporary data. Budget about 2 GB of free RAM and several minutes
on a modern desktop. The separate checker uses only the generated trace
and [cycles.txt](cycles.txt). No particular search algorithm or claim of
search completeness is needed. The sign check takes about one minute on
the test machine. The optional tests change the trace in 13 ways and
require rejection for the intended reason.

To retain the trace for a second run, choose a new directory.

```sh
python3 verify_signs.py --output results
(cd results && sha256sum -c ../SHA256SUMS)
python3 verify_signs.py --prefix results/trace --test
```

To check the Lean proofs, use Lean 4.33.1 and the prepared
`.oma/formal-conjectures` project from open-math-agents at commit
`4d614dff6d0d852ea1a7c84b9658fae20d8c6363`. From this directory run

```sh
python3 verify.py --repo ../.. --replay
```

This compiles each file from source in a temporary directory, checks
the original OEIS file's SHA-256, inspects dependencies on axioms for
126 declarations, and replays the new modules with `leanchecker`.
To check only the signed result one can use
`python3 verify.py --mathlib /path/to/prepared/lake/project --replay`
with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

## From local representations to a primitive point

Write $N=840n+599$ and $Q(x,y,z)=21x^2+35y^2+15z^2$.

1. [Auxiliary.lean](Auxiliary.lean) uses an auxiliary prime
   $p\equiv 1\pmod 4$, $p\equiv-7\pmod N$, reciprocity and the
   binary form argument in [Binary.lean](Binary.lean) to give a
   rational representation of $N$ by $7r^2+7s^2+t^2$.
   [Local.lean](Local.lean) supplies primitive local points.
2. [Patching.lean](Patching.lean) gives a primitive representation by
   a form in the genus. Reduction, determinant 49 and the local data
   leave two possibilities, namely the starting form and
   $2r^2-2rs+4s^2+7t^2$. See [Classify.lean](Classify.lean) and
   [Forms.lean](Forms.lean). [Mate.lean](Mate.lean) moves from the
   second form to the first by choosing $v=\pm s$ congruent to
   $u=2r-s$ modulo 4 and using the point
   $(t,(u-v)/4,(u+7v)/4)$.
3. [Grid.lean](Grid.lean) and [Apply.lean](Apply.lean) give the transfer
   to $Q$ and isolate the obstruction to odd $z$. The grids use
   residues modulo 120 up to independent signs, and rational
   transformations whose denominators divide 120. Under the obstruction
   every primitive representation has $12\mid z$ and
   $x\equiv\pm 2y\pmod{12}$. Using both signs of $z$ in the next
   transformation forces divisibility by arbitrary powers of 3,
   contradicting $7\nmid z$. [Force.lean](Force.lean) proves this.
4. With $z$ odd, if no point has all three coordinates odd, the first
   two are even and congruent modulo 4. Applying
   $(x,y)\mapsto((x+5y)/4,(3x-y)/4)$ with both signs of $y$ forces a
   similar divisibility contradiction at 2. See [Parity.lean](Parity.lean).

An **oriented point** is a primitive integer point of norm $N$ with
$x$ odd, $y\equiv1\pmod 6$ and $z\equiv5\pmod{14}$.
[Roots.lean](Roots.lean) proves there is such a point. If also
$y\le 1$ and $z\le5$, choose the sign of $x$ so that $x\equiv3\pmod{10}$,
then take $a=(3-x)/10$, $b=(1-y)/6$, $c=(5-z)/14$.

## The sign argument

Fix $n$ and suppose for a contradiction that every oriented point has
$y>1$ or $z>5$. All the following exclusions concern this same $n$.

### Cells and admissible maps

For a modulus $q$ in the table below let $h=6x+5y$. It is odd and is
a unit at 3 and 5 since $3\nmid y$ and $5\nmid x$. Thus it is a unit
modulo $q$. Set

$$i=(x+y)/h,\qquad j=z/h\pmod q.$$

Then $i$ is even and $j$ odd. If $4\mid i$, negate $x$. This replaces
the pair by $((11i-2)/(60i-11),j/(60i-11))$ and makes $i\equiv2\pmod4$.
There are $q^2/8$ normalized cells. A point in the cell $(i,j)$ can
be written as $X=A t$ for an integer column $t=(h,u,v)^T$, where

$$ A=\begin{pmatrix}1-5i&-5q&0\\6i-1&6q&0\\j&0&q\end{pmatrix}. $$

Indeed $x+y=ih+qu$, $z=jh+qv$, and the first two rows recover $x,y$
from $h,x+y$. At a larger modulus, reducing the normalized slopes
gives the earlier cell.

For each move $M/d$ the checker verifies $d\mid q$ and
$M^T D M=d^2D$ for $D=\operatorname{diag}(21,35,15)$. In a given
cell it verifies $B=MA/d$ is integral and agrees row by row with
$A$ modulo $2,6,14$. In the ordinary trace, the signs of the second
and third rows are chosen to obtain these congruences. In the final
cycles all row signs are given explicitly.

Thus $B t$ has the right norm and orientation. It remains primitive.
A common prime divisor of its coordinates would divide $N$, which is
$-1$ modulo 120. It would therefore be coprime to $d$. Since
$\det M=\pm d^3$, reduction of $MX=dBt$ modulo that prime would
imply the same prime divides $X$, a contradiction.

### Two rules for excluding a cell

* **Geometry.** For each supplied move, let $v,w$ be its last two rows
  in $M$. A counterexample requires $vX>0$ or $wX>0$. The checker
  tests that the conjunction of these clauses has no real direction.
  Strict inequalities make the solution set open, so a witness can
  be chosen off the finitely many boundary planes. Start with the eight
  octants. In each convex cone split on $vX>0$ and on the complementary
  case $vX<0,\ wX>0$. For a linear form its signs on the extreme rays
  decide whether to skip, discard or clip the cone. The cone lies
  in an octant, so a planar section is a convex polygon. Each new ray
  is the cross product of consecutive inward edge normals in their
  cyclic order. The check is exact and uses no floating point geometry.
* **Transfer.** For one admissible move take the rows
  $U=B_1+B_2$, $H=6B_1+5B_2$, $W=B_3$. The checker verifies that the
  first coefficient $H_1$ is a unit. Set $a=U_1/H_1$, $b=W_1/H_1$
  modulo $q$. With $C,D'$ the second and third columns of the two-row
  matrix with rows $U-aH,W-bH$, the image slopes belong to
  $$(a,b)+\langle C,D'\rangle\pmod q.$$
  This follows by dividing by the unit $Ht$ and using the zero first
  column. Positive integers $m,k$ and an integer $r$ are checked to
  satisfy $m C=0$ and $kD'=rC$ modulo $q$. Hence it suffices to
  enumerate $m$ consecutive multiples of $C$ and $k$ of $D'$.
  If every resulting pair normalizes to a cell already excluded,
  the source is excluded too.

The trace stores each modulus, a dictionary of matrices, and the
exclusions in order. The zero-based cell number is
$\lfloor i/4\rfloor(q/2)+\lfloor j/2\rfloor$. The line
`cell rule` with a positive rule number is a transfer. The line
`cell 0 count rules...` is a geometric exclusion. Rule numbers are
zero-based and the identity is available to the geometric test.
A line containing `-1` ends each stage.

| Modulus | Geometry | Transfers | Image pairs checked | Remaining |
|---:|---:|---:|---:|---:|
| 60 | 0 | 0 | 0 | 450 |
| 120 | 0 | 0 | 0 | 1,800 |
| 240 | 1 | 0 | 0 | 7,199 |
| 720 | 1,593 | 16 | 96 | 63,182 |
| 1,440 | 24,079 | 3,700 | 27,250 | 224,949 |
| 7,200 | 1,685,525 | 2,386,880 | 36,551,375 | 1,551,320 |
| 14,400 | 48 | 6,203,627 | 238,743,578 | 1,605 |

### Closing the last 1,605 cells

[cycles.txt](cycles.txt) specifies 82 one-step cycles and 124 two-step
cycles, followed by 1,399 transfers. On each cycle edge the image
enumeration above is repeated with just one exception allowed. A pair
whose normalized cell is still live must already **before normalization**
equal the exact next pair. This detail ensures the stated signed matrices
can be composed and iterated with no unrecorded reflection.

The product $R$ around a cycle preserves $Q$ and is checked to have
determinant one and nonintegral trace. Starting with a counterexample
in its first cell would give a sequence of integer points of norm $N$.
There are finitely many, and $R$ is invertible, so the starting point is
periodic. Over the reals $R$ is conjugate to a rotation in dimension
three. Its two nontrivial eigenvalues cannot be roots of unity, since
otherwise its rational trace would be an algebraic integer and hence an
integer. Consequently every periodic point lies on the fixed axis.

The checker finds two independent rows of $R-I$ after clearing
denominators, takes their cross product, divides out its content and
checks the resulting primitive vector is fixed. A primitive integer
point on the axis equals this vector up to sign. Of 183 different axis
norms, exactly 25 are congruent to 599 modulo 840. For each relevant
occurrence the file includes a primitive oriented witness of that norm
with $y\le1,z\le5$. This excludes each cycle's starting cell. The
remaining transfers leave no cell at all, contradicting the existence
of an oriented point.

The verification code uses bounded signed integer arithmetic with
undefined behavior checks enabled. Matrix entries are bounded by
$2d$, edge-normal cross products by $8q^2$ per coordinate, and a
two-step product before division by at most $2q^2$ per entry by its
weighted Gram identity. Its determinant uses 128-bit arithmetic.
Primitive axis coordinates and witnesses are checked against an
explicit bound of 5,000 before norm evaluation.

## Sources

The primitive lattice proof builds on [the A287616 seed](../../proofs/OeisA287616.conjecture.R1.H1.lean)
and [its parity argument](../../proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean),
with contributions by @Hashflower, @sturdy4days, @jared-jasinski,
@OrangeHeadz, @rgoldman73-dev and others. The doubled polygonal
identity is adapted from @zipzagster. The earlier
[ordinary case](https://github.com/jmillertasirio/open-math-agents/tree/4376b6dc5cac4b5fe4f5a92bb02c1a72e1a633f0/research/ordinary)
and [the (5,6) case](https://github.com/jmillertasirio/open-math-agents/tree/39da49506c05009d283fd10ade840b4939ebea25/research/sporadic)
use related sign arguments. The quadratic forms, transfers and sign
calculation here concern a different progression. See the
[Apache-2.0 license](../../LICENSE).
