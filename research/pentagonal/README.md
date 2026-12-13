# Pentagonal numbers with prescribed signs

Let $N=6n+1$. The theorem `both_problems` in [Companion.lean](Companion.lean) proves **both** of the following representations with nonnegative integer indices, possibly different in the two lines.

$$n=\frac{t(t+1)}2+(2j)^2+\frac{k(3k-1)}2$$

$$n=\frac{t(t+1)}2+(2j)^2+\frac{k(3k+1)}2$$

The hypotheses allow any of these conditions.

* $N$ has a repeated prime factor.
* $N\bmod 5$ is $2$ or $3$.
* $N\bmod 7$ is $3$, $5$ or $6$.
* $n\leq 5$.

The congruences alone cover 23 of the 35 classes modulo 35. The first equation is the conjecture in [OEIS A160325](https://oeis.org/A160325). For the second the theorem proves positivity of the actual count in the [A254661 statement](../../statements/oeis-a254661.lean). Its assertions on uniqueness and on coefficients 2 and 3 are separate questions.

## All assertions through one billion

There is a separate exact finite result. `PentaBound.billion` in [Billion.lean](Billion.lean) proves every assertion in both statements for each $0\leq n\leq 10^9$. In particular, the plus-sign count is positive everywhere in this range, and is one precisely at

$0,\ 1,\ 2,\ 4,\ 9,\ 11,\ 13,\ 20,\ 35,\ 69,\ 75,\ 188.$

For $196\leq n\leq10^9$ it gives two representations with **different middle indices**. The result also proves existence with middle term $2j^2$ or $3j^2$ in the plus case throughout the range.

[Frame.lean](Frame.lean) defines the computation and [SoundBound.lean](SoundBound.lean) proves its soundness. Bit $r$ of $A$ records a witnessed sum of a triangular number and a pentagonal term of the chosen sign. At row $y$, bit $r$ of $B_y$ represents $cy^2+r$. When $y$ increases by one, shift by $d=c(2y+1)$.

$B_{y+1}= A\ \lor\ (B_y\gg d),\qquad D_{y+1}=(D_y\gg d)\ \lor\ (A\ \land\ (B_y\gg d)).$

Here $D_y$ witnesses two distinct middle indices. The intersection combines one solution at the new index with another at a strictly smaller index. Each block starts with $B=A$ and $D=0$ and checks a consecutive range, allowing overlap for the initial shifts. The proof combines the following 33 blocks with the [existing direct count](../../reductions/oeis-a254661.R2.lean) for the small values.

| File | Middle term | Sign | Blocks | What is verified |
|---|---|---|---:|---|
| [RangeMinus](RangeMinus.lean) | $4j^2$ | minus | 6 | existence |
| [RangePlus2](RangePlus2.lean) | $2j^2$ | plus | 6 | existence |
| [RangePlus3](RangePlus3.lean) | $3j^2$ | plus | 6 | existence |
| [RangePlus4](RangePlus4.lean) | $4j^2$ | plus | 15 | at least two for $n\geq196$ |

## Multiplicity and two more coefficients

[PentagonalReduction.lean](PentagonalReduction.lean) is the exact submission in [PR 285451](https://github.com/lefttosolve2/open-math-agents/pull/285451) for [A254661](https://oeis.org/A254661). The theorem `covered` proves all its assertions under **either** of two hypotheses, $n\le10^9$ or $6n+1$ divisible by the square of a prime. Above the cutoff at squarefree $6n+1$, `H1` asks for two representations and `H2` and `H3` ask for existence at coefficients 2 and 3 respectively.

For $N=p^2m$, start from a representation of $m$ by $F_c=x^2+3y^2+6cz^2$. The key identity is

$$(x+3y)^2+3(x-y)^2+24cz^2=4F_c.$$

For $c=4$, the proof argues by contradiction. If at most one triple were counted, every oriented point would have the same projections onto $x$, $z^2$ and $x+3y$. The proof uses the chosen sign of $x-y$ in deriving the first of these constraints. Varying the signs of the second and third inputs to a quaternion transformation yields polynomial identities. Changing signs inside the quaternion then forces $y^2=8z^2$, hence $y=z=0$. Two choices of third coordinate are incompatible with uniqueness. For primes below 90 there are separate Gram matrix calculations and a check on the axis. The two exceptions with a repeated prime factor are 4 and 20.

For $c=2$, the starting point is a representation theorem for $u^2+v^2+3w^2$. The determinant-three argument uses primes in arithmetic progressions and a reduction of positive ternary forms. The adjoint modulo 3 distinguishes the two possible classes. For $c=3$, the proof uses a sublattice of the three-square form. Explicit maps of multiplier $p^2$ give the required orientations in both cases.

The standalone submission uses a second version of the finite calculation above. It splits each block according to the remainder modulo $c$, reducing the peak memory for the combined proof. [audit.py](audit.py) independently reads the submitted Lean file, checks all 122 small-prime matrices, 27,648 shifts and 8,124 quaternion witnesses, and recomputes coverage in 47 blocks at the original scale. These external tests are optional. Lean verifies the statements without them.

## Two squares and one ordinary pentagonal number

[SquarePentagonal.lean](SquarePentagonal.lean) is the exact reduction in [PR 285583](https://github.com/lefttosolve2/open-math-agents/pull/285583) for [A160326](https://oeis.org/A160326). Here the relevant integer is $M=24n+1$. The theorem `covered` proves

$$n=u^2+v^2+\frac{k(3k-1)}2,\qquad u,v,k\ge 0$$

for every $n\le10^9$, every $M$ with a repeated prime factor and every $M$ such that $-M$ is a nonzero square modulo both 5 and 7.

The identity

$$(1-6k)^2+3(2u+2v)^2+3(2u-2v)^2=24n+1$$

explains the orientation. The proof starts from a representation of $M$ by $x^2+3y^2+3z^2$. It seeks $x\equiv 1\pmod 3$ and $x\le1$, allowing $k=0$. In the repeated-factor case a map of multiplier $p^2$ gives both signs. In the joint split case the proof uses the inequalities that a failure would impose after rational isometries with denominators 5 and 7 and their compositions. Positive linear dependence excludes all but four of the 60 joint projective classes up to symmetry. One more move rules out one of these. The remaining classes force integral orbits under rotations of denominators 25 or 125. A divisibility recurrence on a bounded orbit forces three consecutive equal first coordinates. The two possible axes have norms 34 and 61, neither compatible with $M\equiv1\pmod8$.

The two remaining hypotheses concern large squarefree $M$ with exactly one or neither of the two split conditions. [check_squares.py](check_squares.py) independently rechecks 79 positive dependencies and 16 blocks of bit masks for the finite range.

## How to check this

Use this branch based on [the pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). First run `tools/oma.sh setup` at the repository root if needed. Then run these commands here with Python 3.11 or later.

```sh
python3 certify.py
python3 audit.py
python3 check_squares.py
python3 verify.py
```

[certify.py](certify.py) regenerates the quaternion table and the two reflection certificates with integer arithmetic. [verify.py](verify.py) rebuilds the statements, the two existing reductions and all the Lean files here in an empty temporary directory. It checks the 68 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The Lean proofs check every certificate independently, so the Python search procedure is outside the trusted base. The statement placeholders inherited from the project appear only through their types.

## Repeated factors

[MinorReduction.lean](MinorReduction.lean) is the exact reduction in [PR 284945](https://github.com/lefttosolve2/open-math-agents/pull/284945). It treats the case above 200 left by the [first reduction](../../reductions/oeis-a160325.R1.lean). The repeated-factor result in it has no cutoff.

Set $F(x,y,z)=x^2+3y^2+24z^2$. Legendre's three-square theorem applied to $2N$ yields an integral representation $F=N$ after a parity and divisibility adjustment. The identity

$$(x+3y)^2+3(x-y)^2+96z^2=4F(x,y,z)$$

explains the sign issue. Both $x+3y$ and $x-y$ are odd. For the first problem one seeks $x+3y=6k-1$ with $k\geq0$. For the second one seeks $6k+1$.

Suppose $N=p^2m$. Starting with a positive first coordinate in a representation of $m$, scaling by $p$ gives one of the two unit residues modulo 3. A second map of multiplier $p^2$ reverses the first row modulo 3 and keeps its leading coefficient positive. The signs of the other two inputs can be chosen to keep the output positive. Taking the absolute value of the new second coordinate now suffices.

For $p\geq3600$, one of six consecutive choices of $a$ below or at $\lfloor\sqrt p/3\rfloor$ makes $p-9a^2$ smaller than $9a^2$ and a sum of three squares of like parity. Choose signs and order so that the first two roots have sum a multiple of six. This gives

$$p=9a^2+18i^2+2j^2+d^2,\quad 9a^2+18i^2>2j^2+d^2.$$

The quaternion identity in `from_quat` gives the required map. Smaller $p$ use a table of checked witnesses and eight direct identities. The sign idea builds on [the note by @wzwzwz9394](https://lefttosolve.com/p/oeis-a160325) dated 2026-12-12. The three-square proof adapts [@northwind-forge's formalization](https://github.com/lefttosolve2/open-math-agents/pull/210530).

## Squarefree inputs

[SplitProof.lean](SplitProof.lean) proves H1 of the new reduction. It can be checked on this branch before the parent PR merges. The general lemma `orientedSplit` applies to either sign.

Consider points $(a,b,c)$ on $a^2+b^2+c^2=2N$, with $a,b$ odd, $c$ even, and sum divisible by four. If the sum is also divisible by three, then

$$x=(a-b)/2,\quad y=(a+b-2c)/6,\quad z=(a+b+c)/12$$

give a representation by $F$ with $x+3y=a-c$. Under failure of the desired sign, the orientation modulo 3 now forces a strict linear inequality. Apply the same observation after any valid rational orthogonal change of coordinates producing another integral point.

For $p=5,7$ the split condition says that $-2N$ is a nonzero square modulo $p$. The proof uses the oriented residues modulo 3 and a projective point modulo $p$. At each step a reflection normal to $(1,\pm1,\pm1)$ with denominator three has only three possible successor residues. Additional maps with denominator $p$ provide more inequalities. A leaf either checks a positive linear dependence among the inequalities or certifies a fixed transformation back to the starting class.

| Prime | Starting classes | Branches | Contradictions | Returns |
|---:|---:|---:|---:|---:|
| 5 | 30 | 50 | 128 | 2 |
| 7 | 56 | 28 | 109 | 3 |

In a return class an integral point can be iterated indefinitely under the same transformation. The characteristic recurrence after squaring makes successive differences divisible by increasing powers of three. The orbit is bounded, so eventually it is fixed. The five possible axes have primitive squared lengths 11, 14, 5, 62 and 38. Squarefreeness of $2N$ forces a point on such an axis to be a primitive generator. For $n>5$ all five lengths are too small. This argument develops the divisibility recurrence used in [PR 284393](https://github.com/lefttosolve2/open-math-agents/pull/284393).

For the sign problems the remaining squarefree case above the finite bound has $N\bmod5$ in $\{0,1,4\}$ and $N\bmod7$ in $\{0,1,2,4\}$.
