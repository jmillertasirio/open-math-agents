# A reflection argument for Sun's triangular, square and pentagonal sum

**Claim.** Every integer $n\ge 0$ can be written as

$$
n=\frac{i(i+1)}2+j^2+\frac{k(3k-1)}2,\qquad i,j,k\in\mathbb Z_{\ge0}.
$$

This is the $(3,4,5)$ case of [Sun, Conjecture 1.1](https://arxiv.org/abs/0905.0635) and the positivity question for [A240088](https://oeis.org/A240088). Here is a proposed proof using the class number results specified in Section 6. Its reliance on recent preprint results is material. **The unconditional Lean result here is a reduction.** It isolates two inequalities for the usual three-square counts. A second Lean theorem takes three literature inputs, including Gauss's formula. All the other steps, including the finite computations and the constants in the comparison, have Lean proofs in this directory or the imported parent.

The main observation is that failure would put every point of a sphere in a small set of cones. Follow a point by rational reflections and record only the position of the even coordinate. A short record determines the point. Very few records are possible, which contradicts a lower bound for the number of points on the whole sphere.

## 1. Normalization and cones

Write $m=6n+1$, $N=2m=12n+2$, $D=4N$. Use $r_3(N)$ for the number of **ordered signed** integer triples of squared norm $N$. The following condition implies the claim.

$$
X^2+3Y^2+24Z^2=4m,\qquad X\equiv5\pmod6,\quad X\ge-1.
$$

Indeed $Y$ is odd by reduction modulo four. Take $i=(|Y|-1)/2$, $j=|Z|$, $k=(X+1)/6$. The [parent reduction by @andrewleber](../../reductions/OeisA240088.conjecture.R3.lean) proves existence for nonsquarefree $m$ by quaternionic scaling. We can therefore assume $m$ squarefree. Section 5 handles $n\le10^9$. Until Section 6 the counting argument works independently of squarefreeness.

At every point of norm $N$, two coordinates are odd by reduction modulo four. Two are units modulo three. Cyclically permute the coordinates to put the multiple of three last, and choose signs on the first two so that

$$
t=(x,y,z)\equiv(1,-1,0)\pmod3.
$$

Each normalized point accounts for at most twelve original triples, by three cyclic permutations and two independent signs. Write $e(t)=0,1,2$ according as the even coordinate is $z,x,y$.

Order and sign the coordinates of $t$ as $(a,b,c)$ with $c$ even and $a-c\equiv1\bmod 3$. We can choose the sign of $b$ so that $3\mid a+b+c$. In fact

$$
(a+b+c)(a-b+c)=2N-(a-c)^2-3b^2\equiv0\pmod3.
$$

Then $6\mid a+b+c$ and

$$
X=c-a,\quad Y=(a+c-2b)/3,\quad Z=(a+b+c)/6
$$

are integers with $X\equiv5\bmod 6$ and $X^2+3Y^2+24Z^2=2N$. Hence **failure implies $a>c$ for every such choice**. Applying this to the choices below gives three open cones.

| $e$ | Pairs $(a,c)$ | Required inequalities |
|---|---|---|
| 0 | $(x,\pm z),(-y,\pm z)$ | $x>\lvert z\rvert,\ -y>\lvert z\rvert$ |
| 1 | $(y,x),(\pm z,-x)$ | $y>x>\lvert z\rvert$ |
| 2 | $(-x,-y),(\pm z,y)$ | $-x>-y>\lvert z\rvert$ |

In particular $z$ is the smallest in absolute value. The signs of both $x$ and $y$ are known once $e$ is known. See [Cones.lean](Cones.lean).

## 2. The reversible walk

Let $R(x,y,z)=(z,x,y)$ and $J(x,y,z)=(x,y,-z)$. Set $s=(x+y+z)/3$ and let $d\in\{0,1,2\}$ be the residue of $s$ modulo three. Put

$$
F(t)=J R^d\big(t-2s(1,1,1)\big).
$$

The reflection is integral, since $s$ is integral. All three operations preserve the norm. Subtracting $2s$ from every coordinate adds $d$ to each residue modulo three, and $R^d$ restores the normalization. The reflection and sign change preserve coordinate parities, so

$$
e(Ft)\equiv e(t)+d\pmod3.
$$

The reverse move is $JFJ$. To see this, $JFt$ has coordinate sum $-3s$, so the next rotation is by $-d$ modulo three. The reflection commutes with cyclic permutations and squares to the identity. Thus $FJF=J$, proving injectivity. See [Walk.lean](Walk.lean).

### A word determines a point

Suppose two walks of the same norm have equal sequences of $2k+1$ marks $e$, including the initial mark. The successive differences give the same $2k$ digits $d$. Their middle points are congruent coordinatewise modulo $3^{k+1}$.

For $k=0$ this is normalization. For $k>0$, apply the induction hypothesis to the three overlapping words of length $2k-1$. At the middle time and either neighbor, differences are divisible by $r=3^k$. Write the middle difference as $r(u,v,w)$. Undoing the common rotation and sign of the next step shows that the two values of $2s$ differ by a multiple of $r$. As $r$ is odd, this holds for $s$ as well. Reversing the argument towards the previous step replaces $z$ by $-z$. Thus

$$
u+v+w\equiv u+v-w\equiv 0\pmod3.
$$

Equality of the norms, factored as a dot product of sum and difference, gives $2u+v\equiv0\bmod3$ after division by $r$. Together these imply $3\mid u,v,w$. This proves the induction. See [Digits.lean](Digits.lean) and [Words.lean](Words.lean).

The middle parities agree, so the congruence holds modulo $2q$ with $q=3^{k+1}$. If $N<3q^2$, the cone inequalities give $|z|<q$ and $|x|,|y|<2q$. Because the signs of the first two coordinates agree, congruence now forces equality in each coordinate. Injectivity recovers the initial point. Consequently under failure,

$$
N<3\cdot9^{k+1}\quad\Longrightarrow\quad r_3(N)\le 12 A_{2k+1},
$$

where $A_\ell$ is any upper bound on the number of possible length-$\ell$ mark words, uniform over failing inputs. See [Box.lean](Box.lean), [Marks.lean](Marks.lean) and [Sphere.lean](Sphere.lean).

## 3. A finite exclusion calculation

For a proposed word, the matrices of its walk are known in advance. Each cone is cut out by three or four strict homogeneous linear inequalities. Pull them back to the first point using

$$
B_d=J R^d(3I-2\mathbf{1}\mathbf{1}^{\mathsf T}),\qquad \mathbf{1}=(1,1,1)^{\mathsf T}.
$$

The factor of three clears the denominator without changing any sign. If the rows of the resulting inequalities have a nonempty positive linear combination equal to zero, the word is impossible. For example, $11$ requires $y>x>|z|$ and $d=0$. At the next step $x'-z'=-(x+4y+z)/3<0$, contradicting the second mark.

[Rules.lean](Rules.lean) contains 594 such exclusions of lengths up to 39. The kernel computes the rows and checks each combination. A number $256(w-1)+i$ in a leaf means positive weight $w$ on the zero-based row $i$. The rows for the most recent mark come first. See [Forms.lean](Forms.lean) and [Forbid.lean](Forbid.lean). Extra legal words in the resulting count would only weaken the bound. No completeness assumption on the exclusions is made.

Start with the empty word. Prepend each of $0,1,2$ and discard any result with a forbidden prefix. Induction shows that every true word survives. [Tally.lean](Tally.lean), [Packed.lean](Packed.lean) and [Counts.lean](Counts.lean) prove the following bounds.

| Length | 10 | 21 | 23 | 25 | 27 | 29 | 31 | 33 | 35 | 37 | 39 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 159 | 911 | 1109 | 1339 | 1603 | 1907 | 2239 | 2583 | 2953 | 3337 | 3743 |

Two independent ways to reproduce the numbers are in [certify.py](certify.py) and [audit.py](audit.py). The first clips cones in the normalized coordinates. The second can work with all twelve residue patterns before normalization. It also checks the linear combinations in reverse and counts words by appending and testing suffixes.

## 4. Two upper bounds under failure

For $N<3\cdot9^{15}$ take $k=14$ to get $r_3(N)\le12\cdot1907=22884$.

For larger $N$, choose $k\ge15$ with $3\cdot9^k\le N<3\cdot9^{k+1}$. We can take bounds satisfying

$$
400(k+1)A_{2k+1}<3^k.
$$

For $15\le k\le19$ use the table. The tightest check is $400\cdot16\cdot2239=14329600<14348907=3^{15}$. Increasing $k$ by five appends ten marks, so the bound costs a factor of at most 159. This works because $159(k+6)<243(k+1)$ and $243=3^5$. Thus failure would give

$$
400(k+1)r_3(N)<12\cdot3^k.
$$

See [Growth.lean](Growth.lean).

## 5. The first billion inputs

The bitset computation in [Billion.lean](Billion.lean) is adapted from [PR #287155](https://github.com/lefttosolve2/open-math-agents/pull/287155). For a block of consecutive square indices, make a mask $A$ of sums of a triangular and a pentagonal number using nonnegative indices. The truncations only remove possible witnesses. At square $j^2$ store bits for the offsets above it reached using square indices up to $j$. Advancing to $(j+1)^2$ shifts this mask right by $2j+1$ and takes its union with $A$. All bits below the next gap must be set on the checked portion of each block. Lean proves the implication from a set bit to an actual witness and checks each block by kernel reduction.

For a short independent calculation use [finite.py](finite.py). It builds one mask with offset cutoff 3,600,000 and checks every $0\le n\le10^9$.

## 6. The class number comparison

For the rest $n>10^9$, $m$ is squarefree and odd, $N=2m$ is squarefree with $N\equiv2\bmod4$, and $-D=-4N$ is a fundamental discriminant. Gauss's three-square theorem gives

$$
r_3(N)=12H(4N)=12h(-D).
$$

Here $H$ is the Hurwitz class number and $h$ the ordinary imaginary quadratic class number. See [Mortenson, Theorems 1.3 and 1.4](https://arxiv.org/pdf/1702.01627#page=3). For a fundamental discriminant below $-4$ there are no imprimitive or exceptional-weight terms.

**Middle range.** Here $D=48n+8>1{,}062{,}350{,}083$. [Kimura, Theorem 2](https://arxiv.org/pdf/2610.21511v2#page=3) gives $h(-D)>2000$, contradicting the first bound of Section 4.

**Large range.** Here $D\ge12\cdot9^k$ with $k\ge15$. Put $T=35.0131$. We have $\log D>T$ since $e^{T/2}<42{,}000{,}000$ and $42{,}000{,}000^2<12\cdot9^{15}$. All logarithms are natural.

The pointwise inequality is important. In the [proof of Proposition 9](https://arxiv.org/pdf/2610.21511v2#page=9), keep $\ell=\log D$ in the penultimate estimate, before replacing $e^{\ell/2}/\ell$ by its value at $T$. For the parameters used in the proof of Theorem 10, last row, put

$$
C=(1-\varepsilon)c_{2000} e^{-P}/\pi.
$$

That proof gives $C e^{T/2}>2000 T$. No rounded value of $c_{2000}$ from the table is needed. The pointwise estimate for $L(1,\chi_{-D})$ and Dirichlet's class number formula give

$$
h(-D)\log D\ge C\sqrt D,\qquad
C>2000T/42{,}000{,}000>1/600.
$$

To see that this suffices, put $y=(27/8)3^k$ and $x=\sqrt D/y\ge1$. Since $\log3<1.1$ and $\log(9/8)\le1/8$, we have $\log y\le(9/8)(k+1)$. Using $\log x\le x-1$ gives

$$
\log D=2(\log y+\log x)\le \tfrac94(k+1)x,\qquad
600(\log D)3^k\le400(k+1)\sqrt D.
$$

Therefore $400(k+1)h(-D)>3^k$, contradicting the second bound of Section 4. This completes the argument with the specified external inputs.

[Estimate.lean](Estimate.lean) proves the real inequalities, including the exponential comparison, using rational bounds. [Classes.lean](Classes.lean) defines $h$ by counting reduced positive binary forms, with $-a<b\le a\le c$ and $b\ge0$ when $a=c$. Its theorem `from_literature` names the three external inputs `Gauss`, `Table` and `Estimate`. [Lower.lean](Lower.lean) supplies the two steps of the parent reduction and concludes the original statement.

### Status of the references

This argument uses [Kimura, version 2 of 22 October 2026](https://arxiv.org/abs/2610.21511v2). The preprint relies on a recent unrefereed argument concerning Landau–Siegel zeros as well as computational class number results. Those results and Gauss's formula are external to this Lean development. I have not independently verified the external formalizations or class number tables. The new geometric estimates, finite calculations and numerical deductions can be checked separately.
