# Comparing the difference with the count at a quarter of the length

For the [binary period-set count](../../README.md) $A$, set
$$G(k)=A(k)-A(k-1)-A(k-12)+A(k-13),\qquad w(k)=A(\lfloor(k-1)/4\rfloor).$$

## Proposed bounds

| Arguments | Conclusion |
|---|---|
| All $k\ge2^{28}$ | $G(k)>w(k)$ |
| All $k\ge2^{29}$ | $48G(k)>49w(k)$ |
| Odd $k\ge2^{24}$ | $8G(k)>9w(k)$ |

The second claim **cannot** extend to every $k\ge14$. At $k=280$, the [Lean certificate](../../Sharp.lean) gives $G(k)=7890$ and $w(k)=7729$, so $48G(k)-49w(k)=-1$. In the [exact calculation through 8,192](../spectrum/README.md) this is the only exception to that comparison. Whether there is a second exception at an intermediate length is open here.

Rowland's original inequality asks for $G(k)>0$ alone. The three stronger estimates above use written proofs and computer-assisted bounds. They need independent review. The formal results at smaller lengths are separate.

## 1. The main term

Use units of $F=\Phi(k/8)$ with
$$\Phi(x)=\sum_{j=0}^\infty\frac{x^j}{j!\,2^{j(j-1)/2}}.$$
By the [first two steps of the difference formula](../range/Differences.md#1-the-main-term), before charging the remaining errors, we have a lower bound
$$
\sum_{i=0}^2 C_\eta\big(\lfloor(k-6-4i)/8\rfloor\big),
\qquad
\eta=+\text{ for even }k,\quad \eta=-\text{ for odd }k.
$$
Here $C_+$ is the cumulative sum of the signs of all borders and $C_-=T-C_+$ with $T$ the cumulative count.

The [uniform estimates](../uniform/README.md) give lower bounds $2.22\Phi(t+2)$ and $3.15\Phi(t+2)$ for $C_+(t),C_-(t)$ at all the required arguments. Write $t_i=\lfloor(k-6-4i)/8\rfloor+2$. Then $\sum t_i\ge3k/8$ by the eight residues of $k$ modulo eight. For $k=8a+r$ the three-term sum minus $3a$ is respectively $1,1,2,2,2,2,4,4$. Since $\Phi$ is increasing and convex,
$$\sum_i\Phi(t_i)\ge3\Phi(k/8).$$
Thus there is no need for the former one-unit shift allowance. The main lower bounds are $6.66F$ and $9.45F$.

The [count estimate](Counts.md) gives $T(y)\le6.109\Phi(y)$ for every $y\ge0$. At $q=\lfloor(k-1)/4\rfloor$ the lists starting free give exactly $T(\lfloor(q-1)/2\rfloor)\le6.109F$. The remaining lists have step at least two and satisfy one fixed equation. Charge these separately as explained below.

## 2. Costs through the first thirteen doublings

Write $K=2^\ell$. A level covers the whole interval $[K,2K]$. For $24\le\ell\le36$ use the [window calculation](../window/Difference.md) for steps 1 through 31 with these changes.

* Use the [refined step counts](../bridge/Steps.md) whenever the table on fixed equations or cumulative counts is queried. Both sets of estimates cover the same quantities, and the smaller valid upper bound is available.
* Use the [refined displacement bound](../bridge/Shift.md) to cover the change from $Q$ to $C_+$. Use the function at $q=4$ in the estimate of a first difference and three times the bound at $q=8$ for the main term. Here $q$ denotes the denominator of a displacement. The shift removed in Section 1 is separate.
* The first 31 estimates are [shared with the earlier program](../window/First.hpp). The upper bound on steps 32 and higher is charged separately. Through level 35 take the same single fixed-equation cost as in the [window proof](../window/Difference.md#4-two-excesses-and-the-remaining-steps). At level 36 take twice the fixed-equation price $R^=(1,32,0)$ from the [range proof](../range/Prices.md#3-many-switches-or-a-large-step), once for each negative evaluation.

[Compare.cpp](Compare.cpp) divides each level into 256 equal cells $[L,N]$. For steps 1 through 31 use $N$ in the numerators and $\Phi(L/8)$ in the denominator. For the forced part of $w(k)$ use the fixed-equation count of steps at least two through the bound $N/4$ on the length, with the same denominator. The [cost table](costs.tsv) gives the maxima rounded up in millionths. Its first two total columns already include motion. The other costs listed separately are not in those totals. A dash means the bound is supplied by a different calculation.

Here are the domains for the additional evaluations. The window tables on lists extend through $2^{36}$. For $k\le2^{37}$ the queries for the first 31 steps require length at most $k/2$, apart from the internal rounding on the grid. The equality case occurs in the evaluation of steps at least four inside step one. The [kernel calculations](../window/Kernels.md) have their own cutoffs and evaluate the final prices at arguments bounded by $\lceil k/c\rceil$ with $c\ge 2$. The calculation of step 32 and higher would require length up to $k$, explaining the switch there.

For the [displacement calculation](../bridge/Displacement.hpp) enable `LONG_MOTION`. Its output goes through $2^{35}$ and its inputs through $2^{36}$. This also gives the bound on the moving term at level 37. The proof uses the same depth 24, with the final estimate by all marks. The optional refinement `lowerOld` retains its original length restriction. Other length indices are checked against the input grid. Products involving the large displacement denominators use wide integers where needed. Both ordinary and checked builds keep the directed floating-point conventions of the [earlier calculations](../window/README.md).

## 3. All later levels

For $37\le\ell\le95$ use the [range argument](../range/Differences.md) with the main lower bounds from Section 1. See [compare.py](compare.py). The following changes apply to the prices.

1. Cap the multiplier of $\Phi$ for $T$ at seven using [the new count bound](Counts.md). The other moments keep their original multipliers.
2. At level 37 use the motion bound from [the table](costs.tsv). At the higher levels perform the [moving-cutoff calculation](../range/Differences.md#2-the-moving-boundary) with final depth $\min(20,\lfloor\ell/2\rfloor-3)$ in place of 14. The summands and the final estimate using all remaining marks apply at any such depth, with the price calculation checking that the required decay bounds exist.
3. At levels 37 through 43 use [the congruence modulo five](Five.md) at the last removal in the exceptional marked pattern at step five. From level 44 use the original estimate for that term.
4. Subtract the sum of the costs with the one-unit shift omitted and charge the extra step-one cost only at odd arguments. For the forced part of $w(k)$ take $R^=(4,2,0)$, since $4q$ is fixed and at most $k$.

Above $2^{96}$ the [discrete continuation](../beyond/README.md) applies. Use its entire upper cost for either parity, retaining even its redundant allowances. For the forced part of $w(k)$ use its fixed-equation estimate $R^=(4,2,0)$ at the same scale. The allowance for this part is at most one millionth of $F$.

## 4. Final comparisons

[The result table](bounds.tsv) gives lower bounds $a,b$ for $G(k)/F$ by parity and an upper bound $c$ for $w(k)/F$, all in millionths. The last three columns use $a-c$, $48a-49c$ and $8b-9c$ in the same units. The smallest entries over their claimed ranges are

| Expression | First level used | Minimum lower bound in millionths | Level attaining it |
|---|---:|---:|---:|
| $G-w$ at even arguments | 28 | 10,827 | 28 |
| $48G-49w$ at even arguments | 29 | 349,091 | 29 |
| $8G-9w$ at odd arguments | 24 | 461,934 | 24 |

Each is positive. Since $9/8>49/48>1$, the odd result supplies the odd arguments of the first two claims as well. Negative lower bounds outside a claimed range do not decide those cases.

## Reproduction

Use Python 3.11 or later with assertions enabled. From `shape` the first command checks the saved data, inputs and comparisons. The second also regenerates the price calculation.

```sh
python3 -B quarter/verify.py
python3 -B quarter/verify.py --prices
```

For the full run use the [bridge calculation](../bridge/README.md) with `--cache work --save work/post` to supply the single-mark file and temporary tables. The [first fifteen columns](../marks/README.md) have a separate verification procedure. The two C++ programs use GCC with C++20, extended-precision `long double` and directed rounding. Temporary bridge files must be from the same platform and type layout. The verifier builds in a temporary directory and reads the bridge files without replacing them.

```sh
python3 -B quarter/verify.py --run --cache work --bridge work/post
python3 -B quarter/verify.py --sanitize --cache work --bridge work/post
```

To check the signed inputs and the estimates beyond the finite tables, follow the [uniform](../uniform/README.md#verification), [range](../range/README.md) and [continuation](../beyond/README.md#verification) instructions as well.
