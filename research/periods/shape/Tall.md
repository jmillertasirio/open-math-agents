# A finite test for a bound on the fifth moment

The [large-length argument](beyond/Height.md) needs a bound on how many gaps a legal list can have, summed over all lists of length up to a cutoff. A few lists have as many gaps as their length. Counting every list as if it had this many gaps is too costly.

The Lean theorem [`all_lengths`](InductMoment.lean) reduces the required bound to inequalities on numerical functions. A second theorem `smaller_moment` handles all the lower powers in the calculation. The analytic verification of the numerical hypotheses is [a separate argument](beyond/Height.md).

## 1. Finding the long run

The length of a [gap list](README.md) is its sum $m$. Its height $h$ is the number of entries. A run is a maximal block of equal entries. Write the run sizes in order as $k_1,\ldots,k_s$, so that $h=\sum_i k_i$. For example a block of five copies contributes five to the height regardless of the common gap.

There is a short bound for the number of pairs of positions in different runs.
$$
\sum_{i<j} k_i k_j \le m.
$$
In fact let $p$ be the gap in run $i$. When another run follows it, the [switch rule](Runs.lean) makes $p$ larger than the sum of all gaps after the first gap of that next run. The sum is at least the number of entries in it, giving $p\ge\sum_{j>i}k_j$. Multiply by the number of copies of $p$ and sum. [RunSizes.lean](RunSizes.lean) also proves existence and uniqueness of the run sizes.

Let $r=\max_i k_i$. By expanding the square and using $k_i^2\le r k_i$,
$$h^2\le rh+2m.$$
For $m\le n$ call a list tall if $64n\le h^2$. Each such nonempty list has $32r\ge31h$. If $K$ is the greatest power of two at most $r$, then
$$
K\le r<2K,\qquad h<3K,\qquad 4n<K^2.
$$
Indeed $31h<64K$, so $64n\le h^2<9K^2$. At $n\ge2^{96}$ this gives $K=2^i$ for $i\ge50$. Two runs of size at least $K$ would already give $K^2$ pairs, so the indicated run is unique. See [Dominant.lean](Dominant.lean) and [MarkedRun.lean](MarkedRun.lean).

## 2. Numerical functions for the short lists

Write
$$
M_*(n)=\sum_{L,\ m\le n}(h+256)^5,\qquad
a_k=(1+k/256)^5,\qquad H=\lfloor\sqrt{64n}\rfloor.
$$
All list sums here take legal lists once. Given a function $f$ on natural numbers put
$$
F_k f(n)=\sum_{1\le u\le n/k} f\left(\left\lfloor\frac{n-ku}{k+1}\right\rfloor\right).
$$
Remove the first run of $k$ copies, leaving a list of length $m'$ and height $h'$. The increase in weight costs at most a factor $a_k$. A gap larger than $m'$ has value $m'+u$, $u\ge1$. This gives the operator $F_k$. Every other choice is a switch to a new gap at a prefix position. There are at most $h'$ such choices, and the shorter list has length at most $2n/(k+2)$.

At $k=1$ we need a more precise count. The prefix includes the first entry and at least one more. Number the other entries from 1 to $d=h'-1$. A prefix ending at number $i$ has sum $p$ satisfying
$$
d m'\le (2d-i)p,\qquad m'+p\le n.
$$
Indeed the remaining $d-i$ entries have total at most the fraction $(d-i)/d$ of the total after the first. The latter is less than $p$ by the switch rule. This proves the claim when a switch exists, in which case $d\ge1$. See [RanksSwitch.lean](RanksSwitch.lean).

Take any positive integer $b$ and set
$$
y_j=\left\lfloor\frac{(2b-j)n}{3b-j}\right\rfloor,\quad 0\le j<b.
$$
If a switch at index $i$ is possible then $m'\le y_j$ for every $j$ satisfying $jd\le bi$. For $s>0$ possible indices the greatest is at least $s$. Thus $bs\le d\cdot\#\{j:m'\le y_j\}$. This remains true when no switch is possible. In fact [RankGrid.lean](RankGrid.lean) proves it even for the larger set of indices passing the length tests.

For the lists with $h^2<64n$ we can use $d\le H$ before interchanging the sums. The resulting function of a proposed majorant $f$ is
$$
\begin{aligned}
L_b f(n)={}&256^5+a_1F_1 f(n)
 +\frac{a_1H}{b}\sum_{j=0}^{b-1} f(y_j)\\
 &+\sum_{k=2}^{n} a_k\left(F_k f(n)+Hf(\lfloor 2n/(k+2)\rfloor)\right).
\end{aligned}
$$
The first term covers the empty list. [Light.lean](Light.lean) proves the covering by these families, [LightPrices.lean](LightPrices.lean) bounds their weights, and [LowBound.lean](LowBound.lean) proves this bound whenever $M_*(i)\le f(i)$ for $i<n$.

## 3. Removing runs from tall lists

For a fixed $K$ take all legal lists with $h\le3K$ whose largest run lies in $[K,2K)$. This enlarged family is preserved when a run before the long run is removed. Let $q$ count consecutive singleton runs at the front, capped at two. For $w\ge1$ let $S(n)$ be the sum of $w^{2-q}$ over this family through length $n$.

Use nonnegative real functions of the integers. Write $T$ for an upper bound on the count of legal lists and take a proposed bound $f$ on $S$. In the expressions below round arguments down. The operator in [RunBound.lean](RunBound.lean) is
$$
\begin{aligned}
D f(n)={}&K\lfloor n/K\rfloor w^2 T(2n/K)+F_1 f(n)\\
 &+3K\left(w^{-1} f(2n/3)+f(5n/8)\right)\\
 &+w^2\sum_{k=2}^n\left(F_k f(n)+3K f(2n/(k+2))\right).
\end{aligned}
$$

* When the long run is at the front, choose its size in $K$ ways, its gap in at most $\lfloor n/K\rfloor$ ways and a list of length at most $2n/K$ below it. This gives the first term.
* Adding a singleton never increases the weight. If $q<2$ it multiplies it by $1/w$. If $q=2$ a switch must include both of the first two gaps, whose sum is at least $3/5$ of the old length by the [prefix bound](Fibonacci.lean). This gives the smaller length cutoff $5n/8$.
* For longer runs the weight factor is at most $w^2$. Each switch has at most $3K$ choices of prefix.

[Phases.lean](Phases.lean) proves the cutoff and weight rules. [Bands.lean](Bands.lean) covers the family by the actual finite sets. [Mass.lean](Mass.lean) and [Restoration.lean](Restoration.lean) bound the sums. All these estimates count overlapping descriptions as an upper bound. By induction $S(n)\le f(n)$ if $f$ is nonnegative below $K$ and $D f(j)\le f(j)$ from $K$ through $n$.

## 4. The test

Choose a base size $b>0$ for the grid and proposed bounds $M,T$ with $M(i)\le256^5T(i)$. The latter condition allows using $T$ for counts since each list costs at least $256^5$ in $M_*$. The theorem needs the following inputs.

1. For $n\le2^{96}$ check $M_*(n)\le M(n)$.
2. For each $n>2^{96}$ use the powers $K=2^i$ with $50\le i\le \lfloor\log_2 n\rfloor$ and $4n<K^2$. For each such $i$ choose $w_i\ge1$, a function $f_i$ passing the test in Section 3 and $U_i\ge f_i(n)$. These choices may depend on $n$.
3. Check $L_b M(n)+\sum_i (4K)^5 U_i\le M(n)$.

[TallMoment.lean](TallMoment.lean) proves the sum in the last step bounds all tall lists. Indeed $h+256\le4K$ and the list weight in $S$ is at least one. [InductMoment.lean](InductMoment.lean) completes the induction, including the strict decrease of the arguments in the first term of $D$. The conclusion is $M_*(n)\le M(n)$ at every length.

The [numerical application](beyond/Height.md) takes $b=128$, $M=T=2^{46}\Phi$ on the base interval and $M=T=2^{47}g\Phi$ thereafter. The finite sum over the grid avoids an integral over switch positions. The other comparisons with series and integrals in that application still require mathematical review.

## Verification

Use the [replay instructions](README.md#reproduction) for all Lean modules. To repeat the numerical checks on the constants, including the grid, run `python3 -B beyond/verify.py` here. The script also checks the downstream cost table using the supplied finite data.
