# Bounding marked counts by prefix ranks

[The marked recurrence](Marked.md) reduces a coefficient estimate to a counting question. For a finite family $A$ of legal gap lists, how many labelled choices have exponent at most $n$? On a list of total $m$ with $h$ gaps, the choices have the form

$$
c m+\sum_{i=1}^s v_i x_{j_i},\qquad
0\le j_i\le h,\quad x_j=\text{sum of the first }j\text{ gaps}.
$$

Here $c$ and the $v_i$ are positive integers. The ranks are chosen independently, so equal choices are allowed. Write $D_A(n)$ for this count and $V=\sum_i v_i$. The two main Lean results are [`Rank.lower`](RankCost.lean) for a cutoff at a positive step and [`Rank.full_lower`](ByGroups.lean) for an omitted series. They express a lower bound on a coefficient using only binomial counts and a majorant for the negative coefficients of the multiplier.

## Lower bounds on prefix lengths

A profile specifies $r\le h$, a positive integer $W$ and lower locations $L_j/(L_j+W)$ for $0\le j\le r$. The check is

$$
L_j m\le (L_j+W)x_j.
$$

* With $r=0$ and $L_0=0$ this works for all lists, even the empty list.
* If the first gap is greater than the sum of the rest, use $r=1$, $W=1$ and $L_j=j$.
* If the first $r$ runs of identical gaps are singletons, take $W=2$ and $L_j=f_j-2$ where $f_0=2,f_1=3$ and $f_{j+2}=f_{j+1}+f_j$.

[Runs.lean](Runs.lean) derives the order of the gaps from the legal extension rule. In particular, for a list starting $p,q$ with $p\ne q$, the sum after $q$ is less than $p$. If it were at least $p$, the prefix of length $p$ in the tail starting with $q$ would have to have length divisible by $q$. The extension rule excludes that multiple at a switch. [Fibonacci.lean](Fibonacci.lean) uses this fact to show that the sum $S_j$ left after $j$ gaps satisfies $f_j S_j\le 2m$. For any $1\le j\le r$, start from $S_{j-1}\ge 3S_j/2$ and work backwards using $S_i\ge S_{i+1}+S_{i+2}$ for $i+2\le j$. [Locations.lean](Locations.lean) packages the three cases as profiles.

## An integer grid for the other ranks

Set $H=h-r$ and $L=L_r$. The gaps are nonincreasing. For $0\le i<H$, the next prefix $x_{r+i+1}$ covers at least $(i+1)/H$ of what remained at rank $r$. Split each of the $H$ choices into $W$ equal atoms and move atom $j$ of choice $i$, with both indices starting at zero, to

$$
\frac{L+\lfloor(iW+j)/H\rfloor}{L+W}m,\qquad 0\le j<W.
$$

No atom moves right. Moreover, $iW+j$ runs through $0,\ldots,HW-1$ exactly once. Thus every numerator from $L$ to $L+W-1$ occurs $H$ times. For $H=0$ there are no atoms to move. [Grid.lean](Grid.lean) and [Uniform.lean](Uniform.lean) prove this using integer inequalities.

For each mark of weight $v$ and a common positive resolution $B$, put $a=Bv$. Replace $L,W$ by $aL,aW$ in the grid. Assign the mark a bin number $k$ representing the contribution $kVm/B$ to the exponent. The following are the integer weights in bin $k$, before division by $aW$.

* Each precise rank $j\le r$ contributes $aW$ at $k=\lfloor aL_j/(V(L_j+W))\rfloor$.
* The other ranks contribute $H$ times the length of the intersection of $[aL,a(L+W))$ and $[kV(L+W),(k+1)V(L+W))$.

[Bins.lean](Bins.lean) and [Histogram.lean](Histogram.lean) show that the new bins can only increase the sum of a nonincreasing test function, after division by $aW$. [Independent.lean](Independent.lean) applies this one mark at a time. In particular the test may be the indicator that the total exponent is at most $n$.

## Summing a group

Write each bin weight as $A_{ik}+H R_{ik}$, with $i$ indexing the mark. For a tuple of bins $(k_i)$ of total $K$ it suffices to count lists with

$$
m\le M_K=\left\lfloor\frac{Bn}{Bc+KV}\right\rfloor .
$$

Only $K\le B$ can contribute because $k_i V\le Bv_i$ on the support. Expand the product of the bin weights. If $U$ is the set of marks using the second term, its contribution is bounded using the moment

$$
\sum_{\ell\in A,\ m(\ell)\le M_K} (h(\ell)-r)^{|U|}.
$$

Multiply this moment by $\prod_{i\in U}R_{ik_i}\prod_{i\notin U}A_{ik_i}$ and sum over $U$ and the tuples of bins. Divide the total by $\prod_i(Bv_i W)$, rounding down. This bounds $D_A(n)$ by [Binning.lean](Binning.lean), [Support.lean](Support.lean) and [Moments.lean](Moments.lean). With no marks, only the count at $\lfloor n/c\rfloor$ is needed.

For a group with the given profile, suppose the input table bounds the sums of $\binom{h-q}{j}$ for $0\le q\le r$ fixed. To obtain the power moments use

$$
x\binom{x}{j}=j\binom{x}{j}+(j+1)\binom{x}{j+1}.
$$

Starting with the coefficients for $1$, multiplication by $x-(r-q)$ sends the coefficient at $j$ to $(j-r+q)d_j+j d_{j-1}$, with $d_{-1}=0$. At each requested degree, take only positive coefficients when applying the table. Keep the signed coefficients to continue the recurrence. [Shifted.lean](Shifted.lean) proves this bound. [ByGroups.lean](ByGroups.lean) permits one to sum separate bounds over a partition of the lists and take the minimum with a bound from a single profile. Only orders up to $s$ and lengths up to $\lfloor n/c\rfloor$ enter.

## Charging only the first offsets

For a step cutoff $d>0$ let $A$ consist of nonempty lists of step at least $d$. If the negative coefficients of the multiplier through degree $N$ are confined to an interval of width $J$, [the early-offset bound](Early.lean) allows us to retain just the first $t=1+\lfloor J/(cd)\rfloor$ offsets of each such progression when bounding the loss.

The height stays constant along a progression and the total increases. Thus the binomial sums through any length for these early offsets are bounded both by the sums for $A$ and by $t$ times the sums for its starts. [StartsOnly.lean](StartsOnly.lean) proves this comparison. [Binomials.lean](Binomials.lean) uses $q=r=0$, so the coefficients converting the binomial sums to power moments are nonnegative. We may take the smaller bound separately at every order and length.

For each $m\le N$, let $g(m)$ be the resulting bound for the cumulative assignments. Given price increments $u_i\ge0$ satisfying $-[X^j]p\le\sum_{i\le j}u_i$ for $0\le j\le N$, [RankCost.lean](RankCost.lean) shows that the retained coefficient at any degree through $N$, less

$$
\sum_{i=0}^N u_i g(N-i),
$$

is a lower bound for the original coefficient.

## Scope

The [replay command](README.md#reproduction) checks all these implications without numerical tables. To apply them one must justify the input bounds, the price increments and the grouping of lists. The Lean proof uses integer sums. It does not verify the implementation of the numerical estimates or the final sign of Rowland's difference.
