# Starting points for uniform bounds on border signs

For a finite binary word, keep only its set of periods. Count equal sets once. Let $A(n)$ count the resulting objects at length $n$, identified with [legal gap lists](../README.md). For a list $L$ of length $m$ let $B_L$ be the suffix lengths, including $0,m$, and write $\sigma(L)=\sum_{v\in B_L}(-1)^v$. Include the empty list once. Put

$$
\begin{aligned}
T(n)&=\sum_{m\le n}A(m),\\
C_+(n)&=\sum_{|L|\le n}\sigma(L),& C_-(n)&=T(n)-C_+(n),\\
H_+(n)&=\sum_{|L|=n}\big(\sigma(L)-(-1)^n\big),& H_-(n)&=A(n)-H_+(n).
\end{aligned}
$$

Thus $H_+$ is the excess of even over odd **proper** borders at a single length. Use
$$
\Phi(y)=\sum_{j\ge0}\frac{y^j}{j!\,2^{j(j-1)/2}},\qquad P(n)=\Phi(n+2).
$$

## Proposed result

Each entry gives the **least integer** from which the strict inequality holds at every larger length, including that integer. The preceding integer fails in each case.

| Quantity | First bound | From | Stronger bound | From |
|---|---:|---:|---:|---:|
| $C_+(n)/P(n)$ | $>2$ | 660 | $>2.22$ | 1,722 |
| $C_-(n)/P(n)$ | $>3$ | 1,691 | $>3.15$ | 3,155 |
| $H_+(n)/\Phi(n/2)$ | $>1$ | 448 | $>1.11$ | 532 |
| $H_-(n)/\Phi(n/2)$ | $>2$ | 733 | $>2.02$ | 753 |

In particular
$$\Phi(n/2)<H_+(n)<A(n)-\Phi(n/2)\qquad(n\ge448).$$
For $n>2^{19}$ the two proper ratios are even greater than 2 and 3 respectively. No optimality is claimed for this last cutoff.

These are proposed mathematical bounds with reproducible finite checks. The [Lean modules](../README.md) prove combinatorial results used in the broader project. The inequalities here still need mathematical review.

The [quarter-length comparison](../quarter/README.md) uses the bounds 2.22 and 3.15 for the main term in Rowland's inequality.

## 1. Using the cumulative bounds at smaller arguments

[The weighted recurrence](../../compact/Weighted.md) supplies exact values through 7,680. [verify.py](verify.py) compares integers using both endpoints of the [series enclosures](../range/prices.py). A lower enclosure for the series is used to certify failure and an upper enclosure to certify success. This also checks nonnegativity of both cumulative sums through that length.

Above the exact base, [Uniform.cpp](Uniform.cpp) uses the [finite induction](../discrete/Finite.md) through $2^{60}$. For a function $f$ on nonnegative integers write
$$Ff(n)=\sum_{i=0}^{n-1}f(\lfloor i/2\rfloor).$$
The main term of $C_\eta$ is $FC_\eta$, with $\eta$ denoting either sign. On a grid cell $(M,N]$ we have lower bounds on $C_\eta/P$ at half arguments. Their minimum $d$ gives a lower bound $d(P(n)-P(M))$ on the increase of $FC_\eta$ for $M<n\le N$. Indeed $P'(z)\le P(\lfloor i/2\rfloor)$ for $i\le z\le i+1$. The errors from the other lists are bounded separately.

For each cell above 7,680 through $2^{21}$ take the maximum of this ordinary lower ratio and the corresponding bound from the [more detailed signed calculation](../bridge/Charges.md), rounded down in its [table](../bridge/charges.tsv). Every cell lies wholly within one of its rows. This strengthening is used at all subsequent half arguments. It leaves the separate cost estimates and the value already accumulated for the main term unchanged. Thus the lower bounds propagate by the same induction.

## 2. Proper borders at a single length

At a fixed $n>7680$ the lists beginning with a free gap contribute exactly $C_\eta(\lfloor(n-1)/2\rfloor)$. Use the [proper-border calculation](../discrete/Proper.md) for the cost from other lists, with two refinements below. On $(M,N]$ take the smaller of the lower ratios for the half arguments at $M/2$ and in $(M/2,N/2]$. Divide the upper cost by a lower bound on $P(M/2)$ before subtracting. This gives a lower bound for
$$H_\eta(n)/P(\lfloor(n-1)/2\rfloor).$$
The denominator here is greater than $\Phi(n/2)$.

### Step two through 23,040

The exact [step-two calculation](../discrete/step2.py) covers this entire step through 11,520. From 11,521 through 23,040 we handle just two subfamilies exactly and bound the rest.

A step-two output starts with a copied gap and then a free gap $P=m+1+y$, $y\ge0$, over a list $L$ of length $m$. The copy uses a border $v\in B_L$. Its length is $P+m-v$. Thus the output length and proper sum are
$$n=4m+2-v+2y,\qquad \sigma(L)-(-1)^y.$$
Every choice is legal. The copy is either $P$ or strictly between $P$ and $2P$.

* For $v=m$, start at $3m+2$ with the exact count and full sum at $m$. This needs $m\le7680$.
* For $v<m$ and $L$ beginning free, write $m=2b+1+s$, $s\ge0$. The mark $v$ is any border of the residual list $D$ of length $b$. We obtain
  $$
  n=8b+6-v+4s+2y,\qquad
  \sigma(D)-(-1)^s-(-1)^y.
  $$
  Since $v\le b$, it suffices to use the [single-mark counts and weights](../../compact/Weighted.md) through $b=3840$. At $8b+6-v$ add the pair for $(b,v)$ to the arrays of starts.

The operation `lift(a,d,sign)` returns the coefficients after division by $1-\mathrm{sign}\,X^d$. For counts and old weights use sign $+1$ at each stride, two for $y$ and four for $s$ when present. For each alternating term, start from the counts and use sign $-1$ at the associated stride and $+1$ elsewhere. Subtract those arrays from the propagated weights. If the two subfamilies together have count $c$ and proper sum $p$, the possible losses are $\max(0,-p)$ and $\max(0,p-c)$. Divided by $\Phi(n/2)$ the largest upper bounds rounded up in millionths are 100,459 and 74,677. The computation uses the larger allowances $1/8$ and $3/32$ in the proper ratios. These are valid also with their larger denominators.

Only proper marks on forced tails remain at step two in this interval. For the one-positive-prefix pattern [SmallSteps.hpp](../discrete/SmallSteps.hpp) omits the free-tail terms. Its age-zero class includes every small forced tail and all later repeated leading runs. Every remaining forced tail is in a switched class. This covers all required terms. The unchanged estimate for step two resumes above 23,040.

### Step two above $2^{30}$

In [the four-switch bound](../discrete/ProperTail.md) the case $j=0$ with minimum run size is a free gap copied once. The case $j=1$ with both sizes minimal is a single switch above a single free gap. Together these are precisely step two. Indeed one gap copied over the first free gap has coefficient one, and two or more such gaps give step at least three. The two cases are the unique entries $z=1$ in their respective rows. Remove them before applying the general cost and include the two ordinary step-two pattern bounds from [the small-step calculation](../discrete/Proper.md#2-steps-from-2-to-15). Their proof uses the age moments at smaller arguments and applies through the full grid.

## 3. Beyond the finite induction

[The output](bounds.tsv) gives $C_+/P\ge2.2205$ and $C_-/P\ge3.157$ throughout $7680<n\le2^{60}$. The following continuation loses less than $0.000114$ from either bound.

Apply the [cumulative sign argument](../beyond/Signs.md#2-cumulative-signs-at-all-large-lengths). Write $U(n)$ for the sum of $h+1$ over nonempty forced lists of length at most $n$, with $h$ the number of gaps. If $c$ is the current lower multiplier, $c\le4$, through $2^j$, then for $2^j<n\le2^{j+1}$, $j\ge60$,
$$
C_\eta(n)\ge c(P(n)-P(2^{14}))-1-T(n/2)-U(n).
$$
Here we discarded the nonnegative terms of $FC_\eta$ with index below $2^{14}$. All remaining half arguments are at least 8,192. Also $1+cP(2^{14})\le5\Phi(n/2)$.

For $60\le j<96$ let $M_1,M_2$ be the multipliers for $(h+9),(h+9)^2$ in [the envelope table](../range/envelope.tsv) at $2^{j+1}$. For $N=2^j$ the loss at this doubling is bounded by
$$
\frac{15\Phi(N/2)+\frac52(M_1+M_2)\Phi(2N/3)}{\Phi(N)}.
$$
Indeed $T(n/2)\le10\Phi(n/2)$ by [the same envelope](../range/Envelope.md). For $U$ keep the factor $(1+3/2)(M_1+M_2)$ before the last relaxation in [the run bound](../beyond/Signs.md#1-forced-lists). The ratios of scaled series are nonincreasing and $P(n)\ge\Phi(n)$. The sum is below 110 millionths by integer enclosures.

For $j\ge96$ the previous [geometric bound](../beyond/Signs.md#2-cumulative-signs-at-all-large-lengths) still works. In the coefficient of $2^{-A}$ replace $3$ by $5$. The initial check becomes
$$133\cdot 2^{-54}+0.0126<0.013.$$
Starting 36 doublings later leaves less than $0.06\cdot 2^{-14}$, below four millionths. This proves the cumulative assertions.

For proper borders above $2^{60}$ use the [fixed-length bound](../beyond/README.md#consequence-for-proper-borders). It charges less than $0.04\Phi(n/2)$ for the forced lists. Subtracting this from the free contribution, with the two cumulative multipliers $2.22$ and $3.15$, proves both remaining assertions.

## Verification

From `shape` run the quick check with

```sh
python3 -B uniform/verify.py
```

This checks the input and output digests, exact thresholds, interval coverage and continuation. For the two partial families, use the original [weighted output](../discrete/README.md#reproduction) under the filename below. The [bridge calculation](../bridge/README.md) also generates it. The script additionally cross-checks both subfamilies together by direct enumeration through length 88.

```sh
python3 -B uniform/verify.py --borders work/wm7680.txt
python3 -B uniform/verify.py --run --borders work/wm7680.txt
python3 -B uniform/verify.py --sanitize --borders work/wm7680.txt
```

The last two commands regenerate all 50 interval summaries, once with ordinary checks and once with undefined-behavior checks. The finite calculations use the [same directed rounding conventions](../discrete/Finite.md) as the earlier calculation. The source tables have separate reproduction instructions for the [signed bounds](../bridge/README.md), [exact inputs and step two](../discrete/README.md) and [moment estimates](../range/README.md).
