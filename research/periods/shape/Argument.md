# A proposed proof of Rowland’s inequality for binary period sets

**Claim.** Let $A(k)$ count distinct sets of periods of binary words of length $k$. Then
$$A(n+13)-A(n+12)>A(n+1)-A(n)\qquad(n\ge1).$$

This is the inequality in [A005434](https://oeis.org/A005434/internal) and the [Lean statement](../../../statements/oeis-a005434.lean). A prefix equal to the suffix of length $v$ is equivalent to the period $k-v$. We can include or delete the two fixed endpoints without changing the number of sets.

The argument below uses finite computations. Its combinatorial identities have substantial Lean support. The bounds and their implementation still need independent review. The [finite Lean proof](../README.md) goes through $n=307$. The argument for all $n$ works directly with the difference and does not assume either of the sufficient conditions in [PR 283431](https://github.com/lefttosolve2/open-math-agents/pull/283431).

## How to read the proof

Write $k=n+13$ and
$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13).$$
It suffices to show $G_A(k)>0$ on the integers $k\ge14$. All arguments of $A$ here are positive. The auxiliary counts include one empty word at length zero.

**From sets to progressions.** Take the gaps between successive periods, including the endpoints. The [gap rule and partition](README.md) give each nonempty legal list a unique progression, determined by the choices above its first free gap and by the remaining list. Varying that free gap by one adds a fixed positive step $d$ to the total length. If $T_d(k)$ counts the lists contributed at length $k$, then
$$G_A(k)=\sum_{d=1}^k G_{T_d}(k).$$
The [signed expansion](Projection.md) expresses each $T_d$ by independent choices of borders on shorter lists. This is an equality of integer counts. It allows the same shorter list to be used for multiple requirements, including repeated equal choices. The signs enforce restrictions on neighbouring choices. The [marked expansion](Marked.md) can repeat this operation inside a term.

**Below $2^{17}$.** At first the recurrence by required borders is small enough to give $A(k)$ itself. Beyond that, keep the signs in the four-term difference as long as possible. A single progression starting at $b$ contributes
$$
 [X^k]\,X^b(1-X)(1-X^{12})/(1-X^d).
$$
Sums of these contributions can be small even when each of the four underlying counts is very large. For frequently occurring terms [expand the inner lists](forest/Expansion.md) until an [exact histogram](marks/README.md) is available. For other terms retain just enough information to bound the loss, meaning the negative of the contribution. Bounds for the same contribution can be combined by taking the best one. The plans specify which terms are treated in full and which are bounded. The two interval proofs below justify the grouping, including how to charge for lists excluded by a cutoff.

**From $2^{17}$ on.** Isolate a gain from the first two steps. A step-one progression starts at $2m+1$, one per list of length $m$. A step-two progression starts at $4m+2-v$, one for each border $v$ of such a list. Its contribution is $(-1)^{k+v}$ exactly for starts between $k-11$ and $k$, and zero otherwise. On a list whose leading gap is free, write $m=2b+1+y$ with $y\ge0$. Each proper border is a border of the tail of length $b$. Put
$$Q(Y)=\sum_{L}\sum_{v\in B_L}(-1)^v\,\mathbf1_{8|L|-v\le Y},\qquad Y_i=k-6-4i.$$
Here $B_L$ contains both endpoints and $|L|$ is the sum of the gaps. As $y$ varies, the starts are spaced by four. Counting the starts in the window therefore gives the contribution $(-1)^k\sum_{i=0}^2 Q(Y_i)$ from the proper borders of free lists. Replacing $8|L|-v$ by $8|L|$ gives a cumulative signed count. The replacement has an explicit error at the moving boundary. At odd $k$ a gain from step one supplies the complementary cumulative count. The [main-term calculation](range/Differences.md) gives the details.

Divide the estimates by a positive value of
$$\Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}}.$$
The argument of $\Phi$ is $k/8$ or a fixed endpoint divided by eight, as specified in each interval proof. The smaller ranges use finer estimates for the losses, particularly for the second step and for lists whose leading gap is forced. For the unbounded range the same estimates can be relaxed using the [height moments](beyond/Height.md). Here the key combinatorial observation is that in a list with $h^2\ge64|L|$ and $h>0$ gaps, a single run has at least $31h/32$ gaps. The [Lean proof of the resulting count](Tall.md) reduces the moment estimate to inequalities on numerical functions.

## Interval proofs and their joins

Both endpoints of each row are included. A shared endpoint gives two checks. Every other join is between consecutive integers. In the last seven rows the reported lower bounds are rounded down in millionths of the positive scale used in that row. In the first row the scale is $A(\lfloor(k-1)/4\rfloor)$. These are lower bounds on individual differences. They do not estimate the minimum of $G_A$ over all lengths.

| Length $k$ | Calculation | Smallest margin in the saved comparison |
| --- | --- | ---: |
| 14 to 8,192 | [Exact recurrence by required borders](../compact/README.md) | $7890/7729$ at 280 |
| 8,193 to 53,248 | [Expansion, residues and caps](bands/README.md) | 89,242 |
| 53,249 to 131,072 | [Expansion and bounds for forced lists](forest/README.md) | 38,225 |
| $2^{17}$ to $2^{18}$ | [Ordered and signed choices](near/README.md) | 205,707 |
| $2^{18}$ to $2^{24}$ | [Six doublings](bridge/README.md) | 158,306 |
| $2^{24}$ to $2^{36}$ | [Window and spacing estimates](window/README.md) | 508,486 |
| $2^{36}$ to $2^{96}$ | [Intermediate estimates](range/README.md) | 795,659 |
| $2^{96}$ to infinity | [Moment and sign estimates](beyond/README.md) | 2,832,992 |

For the first interval the ratio is calculated directly from the integers. The next two intervals contain 672 and 352 cells respectively, each with a separate inequality for each parity. In the second interval the least even margin occurs at 18,436 and the least odd one at 16,387. In the third they occur at 53,776 and 53,251. At the other end the [unbounded comparison](beyond/costs.tsv) gives three units of gain with a total cost at most $167008/10^6$. It sums the costs before rounding. Even summing the individually rounded costs gives only $167019/10^6$. Every lower bound is strictly positive, giving the claim subject to the interval proofs and numerical checks.

## Dependencies and review

* The bounds on cumulative signs in the intermediate and unbounded estimates follow from the [finite signed calculation](discrete/Finite.md) and [its continuation](beyond/Signs.md). The latter uses [upper envelopes](range/Envelope.md) and the moment estimate. These use counts of smaller lists without assuming the desired difference inequality. There is also a [separate route for the last interval](discrete/README.md).
* The small and medium comparisons use tables of upper bounds from the larger-scale calculations. Rebuild them in dependency order. The [instructions for the longer finite comparison](forest/README.md) include the bridge, refinements and marked archive. Then follow [the instructions for the shorter one](bands/README.md), including the [residue](blocks/README.md) and [cap](ceiling/README.md) jobs.
* The stronger claims about individual signs of proper borders and about the [quarter-length count](quarter/README.md) are unnecessary for this implication. In particular, the stronger proposed inequality with factor $49/48$ would be false at $k=280$.

Run the following from this directory for a short check of the final arithmetic, endpoints and saved plans.

```sh
python3 -B check_intervals.py
python3 -B bands/verify.py
python3 -B forest/verify.py
python3 -B beyond/verify.py
```

[check_intervals.py](check_intervals.py) calculates the exact differences through 8,192, checks the stored comparisons, verifies that the ranges join, and checks both choices of the last interval. The short commands cannot validate the mathematical bounds or regenerate the expensive tables. For that work use the individual proofs and regeneration commands linked above. Keep assertions enabled. The [Lean instructions](README.md) are separate. No unchecked numerical table is introduced as a Lean theorem.
