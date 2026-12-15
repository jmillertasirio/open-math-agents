# A discrete argument from $2^{96}$ onwards

**Proposed result.** For the number $A(k)$ of distinct period sets of binary words of length $k$,
$$
G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0\qquad(k\ge2^{96}).
$$
This continues [the intermediate comparison](../range/README.md) indefinitely. It uses only gap lists, cumulative counts and the positive comparison series $\Phi(x)=\sum_{j\ge0} x^j/(j!\,2^{\binom j2})$. The numerical constants in this continuation can be checked using integer arithmetic. As with the intermediate calculation, the argument needs mathematical review.

## Inputs and order of proof

1. Use [the upper envelopes](../range/Envelope.md) through $2^{96}$ and [the finite signed calculation](../discrete/Finite.md) through $2^{60}$. These use the small exact counts. Neither calculation requires a conclusion about $G_A$ at larger lengths.
2. [A fifth moment](Height.md) proves, for all $y\ge0$ and $0\le j\le5$,
   $$
   \sum_{L,\ m\le y}(h+9)^j\le 2^{7+8j}g(y)\Phi(y),
   \qquad g(y)=\max(1,(y/2^{96})^{1/8}).
   $$
   Here $m$ is the sum of the gaps and $h$ their number. The [recurrence for the fifth moment](../Tall.md) now has a Lean proof. It counts lists with a distinguished run using a weight for the initial singleton runs. The series starting at a high degree absorbs all further extensions of that list.
3. [Signs and the moving cutoff](Signs.md) gives $C_\pm(n)\ge\Phi(n+2)$ for integers $n\ge2^{32}$. This supplies the hypothesis used from $2^{36}$ through $2^{96}$ in [the intermediate difference calculation](../range/Differences.md). It also bounds all three moving-cutoff errors at $k\ge2^{96}$ by $0.21\Phi(k/8)$ in total.
4. Retain [the decomposition of the difference](../range/Differences.md) and [the estimates for each term](../range/Prices.md), with the changes detailed below. The terms besides the three moving-cutoff errors cost less than $0.002\Phi(k/8)$ in total. This leaves at least $(3-0.212)\Phi(k/8)$.

Thus one may use this continuation in place of [the estimates via real generating functions](../discrete/Sharper.md) for Rowland's inequality. It also supplies the needed continuation of the cumulative signs. The separate problem about **pointwise** signs of proper borders is not needed for this argument.

## Uniform bounds for the remaining terms

Fix $k\ge 2^{96}$, $x=\log_2 k$. After integrating $p$ free excesses the scale in [the basic estimate](../range/Prices.md#1-a-normalized-bound-for-each-dilation) is $\beta=A/2^p$, with $A$ the length coefficient. The outside factors $\prod_{i=0}^{p-1}2^i/c_i$ for the excess coefficients $c_i$ stay unchanged. Use cutoffs at the actual $k$ and the upper bounds from Step 2 for every required moment through $k$. These also bound the moments of $\binom hj$.

### Ratios

Only use $\beta\ge9$. For $\gamma=\min(128,\beta)$, on $k/\gamma\le y\le k/8$ the logarithmic derivative of $\Phi$ is at least
$$
x-7-\log_2(x+2)\ \ge\ 80+0.9(x-96)
$$
by [Section 1 of the moment bound](Height.md#1-scale-and-run-estimates). Since $0.9\log_2(9/8)>1/8$, integration in logarithmic coordinates gives
$$
g(k)\frac{\Phi(k/\beta)}{\Phi(k/8)}
\le (8/\gamma)^{80}.
$$
Consequently an upper price at order $j$ before the outside factors is
$$
2^{7+8j}\beta^p(8/\gamma)^{80}.
$$
The function `Tail.basic` in [verify.py](verify.py) uses this bound. The order and scale are checked in the calculation.

### Sums over run sizes

For [an arbitrary step cutoff](../range/Prices.md#3-many-switches-or-a-large-step), the estimate also uses a decay exponent $\rho$ for increasing the length coefficient by a factor $Z$. Here the base $\beta$ is already at most 128 and $1\le Z\le k$. Take $\rho=30$. With $Y=k/\beta$, the term of order 72 gives
$$
\Phi(Y)\ge \frac{(k/128)^{72}}{72!\,2^{\binom{72}2}}
   \ge 2 k^{30}\ge k^{30}\Phi(Y/k).
$$
The middle inequality holds at $2^{96}$ and improves with $k$. The chord in logarithmic coordinates gives $\Phi(Y/Z)\le Z^{-30}\Phi(Y)$. Thus we can use the same summation over the run sizes, including the factor $Z^p$ for the integrations.

### Selection of bounds

Use the functions of [the intermediate calculation](../range/prices.py) to enumerate the forms and add their costs. For a run estimate discard any choice of stopping depth that would require more than five moments or a scale below nine. In the exceptional marked term at step five, stop after three free removals with the direct estimate for all the remaining positive prefixes. In the moving-cutoff term use the separate argument of Step 3. All other formulas and multiplicities are unchanged.

The main lower bound before the errors is $3\Phi(k/8)$ since each $C_\pm$ is evaluated at $\lfloor(k-6-4i)/8\rfloor$, $0\le i<3$, with the argument shifted by two inside $\Phi$. As in the intermediate calculation, we pay the possible unit shift separately using $\Phi'$. The [saved bounds](costs.tsv) are in millionths of $\Phi(k/8)$ and rounded up. The total is rounded up once after adding the internal upper bounds.

## Consequence for proper borders

Let $H(n)$ be the sum of $(-1)^v$ over proper borders $v$ and all period sets at length $n$, including $v=0$ and excluding $v=n$. The same estimates give
$$
\min(H(n),A(n)-H(n))>\Phi(n/2)\qquad(n>2^{32}).
$$

Through $2^{60}$ this follows directly from the [pointwise calculation](../discrete/Proper.md) and the last two columns of [its table](../discrete/bounds.tsv). Their denominator $\Phi(\lfloor(n-1)/2\rfloor+2)$ is greater than $\Phi(n/2)$.

For an independent bound at $n\ge2^{34}$, the lists starting free contribute exactly $C_+(\lfloor(n-1)/2\rfloor)$ and $C_-(\lfloor(n-1)/2\rfloor)$, respectively. By [the cumulative argument](Signs.md#2-cumulative-signs-at-all-large-lengths), both are at least $1.04\Phi(n/2)$ since the total loss from $1.1$ is below $0.06$.

Each remaining list can subtract at most $h$ from either sum. Count these lists with one of their $h$ positive prefixes distinguished. With $k=4n$ this is exactly the situation of [the fixed equation bound](../range/Prices.md#3-many-switches-or-a-large-step) $R^=(4,2,1)$ with the chosen prefix having coefficient zero. The list has step at least two and satisfies the equation that its length equals $n$. The scale $\Phi(k/8)$ is now $\Phi(n/2)$.

For $2^{34}\le n\le2^{94}$ use the intermediate calculation at the corresponding 60 levels. The cost is below $0.26$ on all levels and below $0.04$ for $n\ge2^{40}$, using the level beginning at $2^{42}$ for $k=2^{42}$. For $n\ge 2^{94}$ use the uniform calculation above. The cost there is below $10^{-7}$. This establishes the desired continuation and gives $0<H(n)<A(n)$ for every $n\ge2$ together with the finite pointwise calculation.

The [uniform calculation](../uniform/README.md) supplies stronger cumulative estimates and uses this same fixed-length argument above $2^{60}$. It lowers the starting point for the displayed inequality to 448.

## Verification

From the `shape` directory, run

```sh
python3 -B beyond/verify.py
```

This uses Python 3.11 or later. It checks the constants by raising inequalities to integer powers or using rational enclosures. The finite price calculation rounds up on a grid of spacing $2^{-180}$. The script compares its result with the saved upper bounds. The underlying [height table](../range/envelope.tsv) and [sign table](../discrete/bounds.tsv) have their own reproduction instructions in [range](../range/README.md) and [discrete](../discrete/README.md).
