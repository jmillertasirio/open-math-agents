# Upper bounds using the first free gap

Recall the [gap prescription](../README.md), a list of positive nonincreasing gaps. A gap is free if it exceeds the sum of the gaps to its right. Every nonempty list has at least one. Let $P$ be the first free gap from the left. All the free gaps are at most $L$ if and only if $P\le L$.

Two uses of this restriction are helpful for [the comparisons through 49,152](../bands/README.md).

1. At a small outer step $d$, only lists of large **inner** step can be left after the expansion. The gap $P$ on such an inner list is small. This gives an alternative bound at each individual output length.
2. For many large outer steps together, the case $P\le L$ of the **outer** list can be charged once at each of the two negative terms. The rest of the estimate then has the extra restriction $P>L$.

## Counting lists with a cap

Write $C_L(m,S)$ for the number at length $m$ having required borders $S$ with this restriction. Include the empty list. Let $A_L(m)=C_L(m,\varnothing)$. Write $a=\max(S\cup\{0\})$ after deleting the two endpoints. Use the [marked recurrence and its reductions](../../compact/README.md). They still apply, with one change to the free sum. Indeed, contraction of a forced period $p\le m/2$ deletes a prefix of length $p$ in gaps. Each deleted gap is at most $p$ and has length at least $m-p\ge p$ to its right. No free gap has been deleted. The gcd reductions concern the same word, and the first free gap depends only on its period set. Taking a suffix of the gap list at any border preserves the condition.

For $m>2a$, $m\ge2$, the recurrence takes the form
$$
 C_L(m,S)=
 \sum_{\max(a,m-L)\le j<m/2} C_L(j,S)
 +1+\sum_{1\le p\le m/2} M(\lfloor m/(2p)\rfloor)
       \big(C_L(m,S\cup\{m-p\})-1\big).
$$
Here $M$ is the summatory Möbius function. The free gap is $m-j$ in the first sum. All the forced queries include the all-ones list and the sum of the weights is one, by summing the Möbius function over divisors. This explains the two unit changes. At $m=1$ use only the free sum.

[Bounded.cpp](Bounded.cpp) computes upper bounds. It groups equal forced queries before dropping negative weights. All remaining multipliers are nonnegative, and every parenthesis is nonnegative even before taking an upper bound.

* For $p\le a$, combine the two forced periods $p,m-a$ into $g=\gcd(p,m-a)$. In descending order over divisors $g$ of $m-a$ at most $a$, start with $\sum_{1\le i\le a/g}M(\lfloor m/(2gi)\rfloor)$ and subtract the groups already computed for proper multiples of $g$. This leaves precisely the required sum of weights. The group $g=1$ is zero after removal of the all-ones list. Reduce any remaining mark and contract as usual.
* For $p>a$, put $m=q p+x$, $0\le x<p$, $y=p+x$. The weight is $M(\lfloor q/2\rfloor)$. The child at $y$ has the added mark $x$. When $y>2a$ it is enough to canonicalize the marks and take upper bounds on this row. Otherwise write $y=a+g$, $1\le g\le a$. The largest required border $a$ forces period $g$. Here $0\le x<g$ and $m=qy-(q-1)x$. Contract after applying the gcd rule to this forced period and the remaining marks.

After normalization suppose the required marks are $a>b>c>0$ and $2a<m$. Discarding any one gives an upper bound. If the upper count at $(a,\{b,c\})$ is one, the prefix at $a$ has all borders, since that is always one possibility. Requiring $a,a-1$ is then sufficient for the upper bound. For two marks only use stored values when $4m-2a-b\le B$, where $B$ is a chosen pair budget. Above that budget use the smaller of the two single-mark bounds. The usual budgets $2m-a\le N$ and $m\le N$ apply to single marks and the unmarked case. The queries tested by the program meet these budgets by the [budget inequality](../../compact/README.md).

The children of each stored row are shorter than $2m/3$ since $x<p$ and $q\ge2$. Thus parallel processing at lengths $l,\ldots,\lfloor 3l/2\rfloor$ reads only earlier blocks. Integer sums use 128 bits. Values stored for the next pass round up to eleven significant binary digits. The program checks the two bounding values on each conversion. For the arithmetic sizes here $N\le49152$. The sum of the absolute forced weights in a row is at most $\lfloor m/2\rfloor(1+\log m)$ by $|M(i)|\le i$, which also bounds each group and prefix sum. Stored upper values are below $2^{62}$. This leaves ample space in the accumulator for the row and for the estimates below.

## Small outer steps

Use the independent marks of [the signed expansion](../spectrum/README.md). If an unexpanded remainder at the root with step $d$ requires inner step $e\ge D$, its inner list has length $m\ge eP$. At length $k$ it can contribute only when $(d+1)m+d\le k$, so
$$P\le\left\lfloor\frac{k-d}{(d+1)D}\right\rfloor.$$
Use this bound on the whole remainder only if **all** relevant root terms satisfy it. The root's empty term has already been evaluated.

For $d\mid12$ the difference of the progression has finite support,
$$(1-X)(1-X^{12})\frac{X^d}{1-X^d}
    =(1-X)\sum_{j=1}^{12/d}X^{jd}.$$
[Pulses.cpp](Pulses.cpp) charges only the adverse coefficients of each independent-mark family on all inner lists satisfying $P\le L$. It allows the empty list as well. Let $x_i$ be the marked prefix lengths, so $m-x_i$ are required borders. For a positive family, sum the upper counts at all solutions of
$$(d+1)m+\sum_i a_i x_i=k-jd-1,\qquad 1\le j\le 12/d.$$
For a negative family use $k-jd$. At step one, first cancel to $X-X^{13}$. The only adverse term uses $m=(k-13)/2$ if this is a nonnegative integer.

| $d$ | Positive weights | Negative weights |
|---:|---|---|
| 2 | $(1)$ | |
| 3 | $(2)$ | |
| 4 | $(2,1)$ | |
| 6 | $(3,2)$ and $(4,1)$ | $(5)$ |

For two marks the computation visits $x\le y$ and includes both assignments when distinct. It suffices to take $y\le k-(d+1)m-(d-2)x$, since both coefficients are at least one and their sum is $d-1$. For $k\le2N$ the nominal two-mark budget required before rounding is at most $N$. In the case $d=4$, $4m-2(m-x)-(m-y)=m+2x+y\le (5m+2x+y)/2$ since $2x+y\le3m$. The swapped equation and the two families at six only increase the right side. The single-mark budget $m+x$ at step two follows in the same way from $x\le m$. Each histogram uses fewer than $8(N+1)^3$ terms and the final sums have at most twelve shifts.

## Large outer steps

Write the full progressions as in [the step estimates](../bridge/Steps.md),
$$dP+m+\sum_i a_i x_i,\qquad P>m.$$
For steps 32 through 255, [Outside.cpp](Outside.cpp) drops the exclusions between marks and upper bounds the count at the two adverse lengths $k-1,k-12$. A fixed assignment has at most one solution in $P$ across both lengths since $d>11$. Use the same rank estimates, congruence bound for the last choice and 96 bins as [the calculation for steps 32 through 128](../near/Subsets.md). If a bin gives $\sum_i a_i x_i\ge d m b/96$, we have the two necessary conditions at $k\le n$
$$m\le\min\left\{\frac{n-d}{d+1+db/96},\frac{n-d(L+1)}{1+db/96}\right\}.$$
The second comes from $P>L$. For the last-choice estimate use the displacement from the other marks. When $n<d(L+1)$ the cost is zero.

[Tall.cpp](Tall.cpp) applies the [congruence estimate](../bridge/Steps.md) for steps from 256 on, using the same second restriction and the same zero test. These conditions only decrease the permitted lengths as the step increases, preserving the summation by parts in that estimate. The projection counts are exact through 255, as checked separately. The largest possible step is at most $65536/17<4096$. For empty tails pay $n+1$ for all steps together, since the solution for a given step is unique. For $L=16$ also record twice the fixed-length bound of [Cap.cpp](../bridge/Cap.cpp) for the small gaps. For other $L$ we will use the upper bounds at $k-1,k-12$ from the capped recurrence.

[Signed.cpp](Signed.cpp) records a **different** bound for a whole step, grouped by number of marks. It uses [the signed subset and residue estimates](../near/Subsets.md) without a restriction on $P$. The two signed coefficients of opposite sign at a single exponent have already been combined in the independent expansion. All families below step 32 use the subset calculation. The other signed rows can also use the two-equation rank estimate. Positive and negative coefficients there have adverse distances 11 and 13, respectively. Each selected profile uses its actual multiplicity.

## Reproduction

From `shape` use the [forest prerequisites](../forest/README.md). The first command checks the capped recurrence against enumeration of binary words and an exact recursion with no loss of negative terms. It also checks the five columns of adverse coefficients, including the possible ordering of repeated marks. With `--forest work/forest` it compares the projected masses through 255 to independent enumeration.

```sh
python3 -B ceiling/verify.py --sanitize --forest work/forest
python3 -B ceiling/verify.py --save work/ceiling --forest work/forest --jobs 4
```

The second command creates the full input tables for [the comparison](../bands/README.md), including [the two forced estimates](../forest/Forced.md) for steps 16 and 32. The last two use the additional moments exported with `-DHIGH_POWERS`. The parts can also be run individually with `--only`. Use `--help` for the list. The full run can take several hours.
