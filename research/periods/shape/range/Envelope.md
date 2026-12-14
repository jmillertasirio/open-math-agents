# Uniform cumulative moment bounds through $2^{96}$

This is the first calculation for [the intermediate range](README.md). The envelopes are needed for upper bounds on unsigned counts. They use the [height census](../census.tsv) only. All uses of signed information in the proof of the inequality are separate.

Use the [gap lists](../README.md). Let $m$ be length, $h$ height, and $B_L$ all border lengths including 0 and $m$. Put
$$D(L)=\sum_{v\in B_L}v/m \quad (m>0),\qquad D(\varnothing)=0,\qquad
\Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{j(j-1)/2}}.$$

For each integer $0\le l\le96$, [envelope.tsv](envelope.tsv) gives upper bounds on the following sums **divided by $\Phi(N)$**, uniformly for $0\le N\le 2^l$. Each sum runs over the lists of length at most $N$. Nonintegral $N$ are included by monotonicity of the denominator.

| Columns | Summands |
|---|---|
| `choose0` through `choose8` | $\binom hj$ |
| `shifted1` through `shifted8` | $(h+9)^j$ |
| `borders` and `borders1` through `borders4` | $D(L)\binom hj$ for $j=0,\ldots,4$ |

In particular $T(N)=\sum_{m\le N}A(m)\le10\Phi(N)$ in this range. The cost bounds in [Prices.md](Prices.md) depend on having a **single** multiplier valid throughout every smaller interval. The argument below gives an upper envelope for a recurrence that includes counts repeated at many lengths.

## 1. Grid and the free part

[Envelope.cpp](Envelope.cpp) uses every integer through $B=1024$, then 256 equal subintervals per doubling. At integer arguments between grid points we may use the next grid point for nonnegative cumulative quantities. At every endpoint we keep the running maxima of ratio bounds through that endpoint. The ratio bounds themselves apply to entire cells.

Write $T_j$ for the cumulative sum of $\binom hj$. Putting a free gap at the front is the operation
$$(Fg)(n)=\sum_{i=1}^n g(\lfloor(i-1)/2\rfloor).$$
Indeed at output length $i$ any old length $m\le(i-1)/2$ is possible, and the gap is determined by $i,m$. The height increases by one. In particular the free contribution to $T_j$ is $F T_j+F T_{j-1}$, omitting negative orders.

Let $(M,N]$ be a grid cell and use $U$ for the lookup endpoint at $\lfloor(N-1)/2\rfloor$. Use two upper bounds for $F T_j(N)$.

* Add $(N-M)T_j(U)$ to the earlier upper bound at $M$.
* If $C_j$ is an envelope for $T_j/\Phi$ through $U$, then $F T_j(n)\le C_j\Phi(n)$ throughout the cell and below. Indeed $\Phi'(x)=\Phi(x/2)$, so $\Phi(i)-\Phi(i-1)\ge\Phi(\lfloor(i-1)/2\rfloor)$.

We take the smaller. If the remaining, forced contribution through $N$ is bounded by $Z_j$, then
$$T_j(n)/\Phi(n)\le C_j+C_{j-1}+Z_j/\Phi(M),\qquad M<n\le N.$$
Also use the direct upper bound on $T_j(N)$ divided by $\Phi(M)$. The empty list is included among the forced lists in this calculation.

## 2. Forced contributions

Use the same [run and age bounds](../discrete/Finite.md) as for the signed induction. We give the details of the variant used here to specify the unsigned calculation independently. Remove a whole first run of $k$ copies of the gap $p$, leaving length $m$ and height $h$. A fresh run has $p=m+y$ with $y\ge1$. In a switched run, $p$ is an eligible prefix sum, larger than $m/2$ and not a multiple of the first residual gap. In particular the latter gap is strictly less than $p$. The output length and height are $m+kp,h+k$.

At lengths through $B$ the age counts initial free gaps, capped at 7. At larger lengths the age is zero if $k\ge2$, otherwise one more than the old age, still capped at 7. Keep separate cumulative arrays by age, always using $\binom hj$ with the **full** height. Keep also the fresh singleton contributions by output age. For each such contribution apply the increment rule for $F$ in Section 1 to the input age or ages, translating by one in height. Take the minimum with the full fresh singleton upper bound. These arrays can overlap in the upper estimates.

At lengths through $B$ use the census for the total. At fixed length and height subtract from its exact count the fresh singleton count obtained from the earlier census rows. This gives the small age-zero array exactly before multiplying by binomial coefficients. At these small lengths keep an upper bound on active choices in age zero using $\max(h-1,0)$. In the larger cells retain the small age-zero totals and these active bounds in the respective age-zero arrays. In the **total** forced count start just with the empty list. The transitions below generate all the other forced lists, including small ones. Overcoverage in the auxiliary arrays can only increase the bounds.

### Runs starting with a fresh choice

For $k\ge2$ the excess $y$ has at most
$$\left\lfloor\frac{N-(k+1)m}{k}\right\rfloor_+
 \le\frac{k+1}{2k}\left(\left\lceil\frac{2N}{k+1}\right\rceil-2m\right)_+$$
choices. Use the factor $(k+1)/(2k)$ times the $F T_j$ array at the rounded argument on the right.

### Switched runs

Use all $k\ge1$. For a residual age of zero or one, the increasing list of eligible gaps $p_i$ obeys
$$p_i/m\ge \frac{1}{2-i/(h-1)}.$$
For $h\le1$ there are none. Otherwise the first gap $q$ and at least $i$ further gaps are included in $p_i$. Thus $p_i\ge q+i(m-q)/(h-1)$ by the order of the gaps. Also $p_i>m-q$ by subtraction of periods. Minimize the maximum of the two bounds. As in the [rank estimate](../sign/Tail.md), an upper bound on the number fitting is $h-1$ times the integral of the fitting indicator in the parameter $i/(h-1)$ on $[0,1]$, with zero choices for the empty list. Use a left sum with 64 equal subintervals for $k\le2$, eight through $k=8$ and one thereafter. At parameter $v$ take the input through $\lfloor N/(1+k/(2-v))\rfloor$.

At age zero also take the smaller active-choice upper bounds at
$$\lfloor2N/(k+2)\rfloor,\qquad
\max(B,\lfloor3N/(3+2k)\rfloor).$$
The second bound works because above $B$ the residual list begins with at least two equal gaps $q$. The next switched gap is at least $2q$ and exceeds $m-q$, hence is at least $2m/3$. The active-choice array for a newly created age-zero list uses the height **before** adding the run. A switch over this list must include a positive prefix beyond the run, as the initial multiples are forbidden.

At residual age $r\ge2$ the first $r$ runs are singletons. Let $(f_0,\ldots,f_7)=(2,3,5,8,13,21,34,55)$. The suffix after $l$ gaps has length at most $2m/f_l$ for $1\le l\le r$ by the [age argument](../discrete/Finite.md). Sum one term per position $l=2,\ldots,r$ with input through $\lfloor N/(1+k(1-2/f_l))\rfloor$. For the remaining positions use $h-r$ times the term for $l=r$. Position one just repeats, so is excluded.

### Multiplicities

An upper bound for multiplication of binomial moments by $h-r$ uses $\max(0,j-r)$ times order $j$ plus $j+1$ times order $j+1$. This follows by expanding the product and discarding any negative coefficient. Translation by $k$ in height uses the convolution with $\binom ki$ before adding to the output. Orders start at eight. In a backward pass require one more at the rounded endpoint $2N/3$ for any $N>B$, retaining every required order also at all earlier endpoints. The active-choice arrays for larger lengths need one order less. At small lengths the active bounds are computed directly through the maximum order.

Use individual run sizes through 15, then successive groups $[k,K]$ with $K=\min(N,k+\lfloor k/4\rfloor)$. Use the lower size for all length restrictions and for the decreasing factor of the fresh term, and the upper size for translating in height. The active weight is the height before translation. Multiply by the number of sizes. All such grouped outputs have age zero.

## 3. Relative border lengths and reporting

On a free extension $D$ is at most one plus half its previous value. Otherwise $D\le h+1$. Let $V_j$ be the previous normalized envelope through the point $U$ from Section 1, now for the moment weighted by $D$. An upper bound for the new cell is the sum of

* the bound for $T_j/\Phi$ on this cell,
* $(V_j+V_{j-1})/2$ by the free estimate,
* $(j Z_j+(j+1)Z_{j+1})/\Phi(M)$ from the additional $h$ on the forced inputs.

Through $B$ use $D\le h+1$ directly, with the bound computed separately at each integer. Empty lists contribute zero to the weighted sums. To report the ordinary shifted moments use multiplication by $h+9$ in the binomial basis, $j+9$ times order $j$ plus $j+1$ times order $j+1$.

The calculation keeps grid arguments and products of integer scale parameters in signed 128-bit integers. All census subtractions are on exact signed 64-bit counts. In conversions of large integers the high and low 64-bit halves are converted exactly and then combined with directed rounding. The program uses upward rounding in extended binary precision. Negating before and after the relevant operations gives the lower estimates. For $\Phi$ it uses the terms through order 160, adding a further copy of the last term to the upper bound since subsequent ratios are below $1/2$. It checks the floating-point environment and the absence of invalid operations, division by zero, underflow and overflow. The table rounds the resulting upper bounds up to integers.
