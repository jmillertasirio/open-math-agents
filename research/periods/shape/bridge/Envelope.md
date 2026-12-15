# Loss bounds on subsets of the marks

The distinguished terms at $d=7,8,16,32$ have independent marks of weights $(2,4)$ for seven and $(1,2,\ldots,d/2)$ in powers of two for the others. We give an upper bound on the negative part of
$$\sum_{L,v_i}K_d\left(z-Cm+\sum_i a_i v_i\right),\qquad z\le Cn,\quad C=2d\cdot2^p.$$
Here and below $z$ is an integer. Each $v_i$ ranges independently over the borders of $L$, including zero and its length $m$. The weight of a set $S$ of indices is $V(S)=\sum_{i\in S}a_i$ and the complete set is $F$, with $V(F)=d-1$. We use a different table for each $d$. The [shared definitions](Subsets.hpp) give the table dimensions and the index for each subset.

| $d$ | Exact lengths through $B$ | Subdivisions $Q$ | Maximum $n$ at $p=0$ |
|---|---:|---:|---:|
| 7 | 256 | 4 | 65,536 |
| 8 | 256 | 4 | 131,072 |
| 16 | 128 | 2 | 32,768 |
| 32 | 64 | 1 | 8,192 |

## 1. A bound on a single list

For each subset $S$ and list $L$, use nonnegative masses $e_j(L,S)$ at $0\le j\le QV(S)$ such that for every integer $x$
$$-\sum_{(v_i)_{i\in S}} K_d\left(d-x+\sum_{i\in S}a_i v_i\right)
\le \sum_{jm/Q\ge x} e_j(L,S).$$
With the empty subset, or on the empty list, use one unit at zero. Indeed $K_d=f_d(z)-f_d(z-1)-f_d(z-12)+f_d(z-13)$ for the indicator $f_d$ of positive multiples of $d$. Both negatives cannot occur simultaneously at these four steps.

[Base.cpp](Base.cpp) uses [Sampler.hpp](Sampler.hpp) to enumerate lists by the gap rule through $B$ and records masses as follows. Form the histogram $D[t]$ of the weighted border sum, convolving one subset at a time. The left side $g(x)$ is zero above $V(S)m$, and
$$g(x)=g(x+d)+D[x+1]-D[x]+D[x+12]-D[x+13].$$
Sweep downwards, keeping a separate value per residue. The last increments can occur at $-13$ so one further complete period suffices. Each increase in the running maximum, starting from zero, gives a mass equal to the increase at $j=\max(0,\lceil Qx/m\rceil)$. Moving it to the right is safe. Blocks of $d$ values can be computed together. A block that cannot raise the maximum needs no further processing.

### Extending by a run

Suppose the new length is $M=m+kp$ after prepending a run of $k$ copies of $p$. It adds borders $m+p,\ldots,m+kp$. The choice over the old list is either free ($p>m$, put $q=1$) or a switch ($p>m/2$, put $q=2$). Use $k_0=k$ through 20. Thereafter group consecutive run lengths from $k_0$ through $k_0+\lfloor k_0/8\rfloor$, starting at 21.

For $T\subseteq S$ the marks in $T$ can be on the new borders and the others on the old. Add $k^{|T|}$ times each old mass at $i$ for $S\setminus T$ to the new bin
$$j=QV(T)+\left\lceil\frac{iq}{q+k_0}\right\rceil.$$
This follows by bounding each of the new borders by $M$ and using $m/M\le q/(q+k_0)$.

There is a refinement when $\varnothing\ne T=S$ and $k>2$. Let $c(S)$ be the least positive $p$ for which **no** $a_i$ in $S$ has $\gcd(a_i p,d)\mid12$. This exists since $d\nmid12$. At $p<c(S)$ the mass in this case can use $2k^{|T|-1}$ instead. Indeed sum first on one of the coordinates that passes the divisibility test. Its $k$ choices sample $-K_d$ on an arithmetic progression of positive stride $w=a_i p$ with $\gcd(w,d)\mid12$. Every finite interval on that progression has sum at most two. The same activation bin $QV(T)$ still applies.

[Envelope.cpp](Envelope.cpp) uses [RunBounds.hpp](RunBounds.hpp) to check the interval bound and tabulate $A(w)$, the maximum loss on a prefix of such a progression starting at its first nonnegative argument. For each starting residue modulo $w$ keep a prefix sum and the largest sum over intervals ending at the current term, including the empty interval. Above $d+13$ the values repeat with cycle length $\operatorname{lcm}(w,d)$ in the argument. A full cycle sums to zero, checked independently. Two cycles past the initial segment suffice. For $w\ge 2d+13$, all possible first terms below $d+13$ are available, and the remaining first terms represent every periodic class. All later terms are periodic. Thus strides in this range can be reduced to the smallest such stride congruent modulo $d$.

## 2. Upper bounds for cumulative masses

For lengths above $B$ **define** masses by the extension rule with the refinement at $p<c(S)$. Sum masses at fixed subset and bin through each endpoint $N$. Use all integers through $B$ and then $B$ equal cells per doubling through twice the maximum $n$. Use the next grid point inclusive after taking the floor for an integer length cutoff.

Use the age $r$ and free/switch distinction of [the window count](../window/Counts.md). Store moments weighted by $\binom{h-r}j$ where $h$ is the height. Also keep sums on all lists and nonempty forced lists with weight $\binom hj$. On age zero, store an additional array `active` weighted by the number of possible switches. The empty list has no switches. At the exact lengths this number for nonempty lists is $h-\lfloor m/p\rfloor$, using the first gap $p$. The multiples of $p$ up to $m$ are all prefixes. In an extension by a nonsingleton run use the **previous** height as an upper bound on the number of switches possible afterwards.

At each endpoint keep orders through $b+|F|-|S|$, one fewer for `active`. Start with $b=1$. Propagate backwards to the previous grid point, and from $N>B$ require $b+1$ at $\lfloor 2N/3\rfloor$ rounded up on the grid. This supplies the extra moment for multiplication by height. For example, writing $l=h-r$,
$$l\binom lj=j\binom lj+(j+1)\binom l{j+1}.$$
Shifts of height use Vandermonde's identity. When going from age $r$ to $r'$ translate by $k+r-r'$. These shifts and all coefficients in the sums are nonnegative.

### Counting extensions

For free choices use the operator
$$\mathcal F g(N)=\sum_{j=1}^N g(\lfloor(j-1)/2\rfloor)$$
on cumulative input arrays before translation. This weights each old list of length $m$ by $(N-2m)_+$. Evaluate by a right sum on the grid. For $k=1$ use this in each class, with new age $\min(7,r+1)$. For $k\ge2$ use the all-list array and
$$\frac{k+1}{2k}\mathcal F g(\lceil 2N/(k+1)\rceil).$$
Indeed writing $p=m+y$ requires $(k+1)m+ky\le N$ with $y\ge1$.

For switches over age zero use `active` with $p/m\ge2/3$. Over positive age use the [window inequalities](../window/Counts.md). Put $f_i=2,3,5,8,13,21,34,55$ starting at zero. Let $c_i=2/f_i$, or $1/f_{i-1}$ for a free first gap at $i\ge1$, with $c_0=1$. For positions $i=2,\ldots,r$ use $p/m\ge 1-c_i$. For the rest use
$$p/m\ge 1-c_r(1-t),\quad 0\le t\le1,$$
with uniform mass $h-r$. At age one with a switched first gap take the maximum with $1/(2-t)$. Use left sums with 32 parts at $k=1$, eight through $k=3$, one thereafter. The input cutoff from any lower bound $\beta$ is $N/(1+k\beta)$. A singleton increments age subject to the cap. Any other run resets it.

Within a group use $k_0$ for restrictions and the free factor, the largest size through $N$ for height shifts and powers of $k$, and multiply by the group size. Use the refined all-new coefficient only if $N<k_0 c(S)$, which ensures $p<c(S)$ throughout. Both choices of coefficient are nondecreasing in $k$ in the group.

### Correction through the exact cutoff

The preceding extension bounds generate all nonempty outputs, including lengths through $B$. At these small lengths we want the masses from the exact calculation. For each residual list through $B$, [Sampler.hpp](Sampler.hpp) records how often it can be extended by each run size and type to a length at most $B$, grouped by the old height and resulting class. For a switch count the eligible nonmultiple prefixes directly. This second table counts exactly one predecessor for each nonempty list. Both totals are checked.

Subtract a **lower bound** for the masses assigned to these outputs by the extension estimate and add their actual base masses. More precisely, for a given $N>B$ compare with the extension rule on each individual output, using its true $k$, the grouped bin above, and the refined coefficient only if $N<k_0 c(S)$. This hypothetical sum is bounded by the extension estimate. It dominates the defining masses on outputs above $B$. Through $B$ we can subtract this hypothetical sum exactly in principle. For `active` it uses the residual height before the run, just as in the estimate. The program subtracts downwards-rounded products with the ordinary coefficient and adds back upwards-rounded differences for groups using the refined coefficient. The empty list is included separately. This proves the cumulative induction even for bins where the correction is negative.

## 3. Using the masses

For any subset $S$ at cutoff $Cn$, the direct price sums its masses in each bin $j$ through $m\le Cn/(C-j/Q)$. This drops the positive onset $d$. Use all lists or just forced lists.

For repeated sums we use the following two rules. Suppose an independent positive integer $y$ enters with cost $wy$. At each fixed assignment, if $\gcd(w,d)\mid12$, sum on $y$ first for price $A(w)$. For counting assignments one can bound every remaining mark by the old length. Use $H^s$ for $s$ such marks with $H=h+1$, obtained by applying the multiplication rule to the empty-subset bin with $H=(h-r)+(r+1)$.

Alternatively, if the restriction on bin $j$ after taking account of the old marks is $am+wy\le Cn$ with $a>0$, sum the masses with multiplier
$$\frac{(Cn-am)_+}{w}\le\frac{a}{2w}(\lceil 2Cn/a\rceil-2m)_+.$$
This is the same $\mathcal F$ calculation, available also in each age class. In both rules a length or number of choices can be enlarged only **after** the signed sum it bounds has been taken.

### Free lists

All proper marks give the question at $2C$ and argument $z-Cy$. Use the cumulative right sum $\mathcal U$ of [the displacement calculation](Shift.md). If $T\ne\varnothing$ consists of the full marks, put $w=C-V(T)$ and use the old subset $F\setminus T$. Its bin $j$ gives $a=2w-j/Q$ in the repeated sum. In the case of zero drift use $A(w)$ with $m\le (Cn-w-d)/(2w-V(F\setminus T))$.

### Forced lists of internal step two

All these lists have length $4m+2y-u$ with $u$ an old border. The new borders are this length and $2m+y$. Write $A,B'$ for the two disjoint sets of marks on these borders respectively and $R=F\setminus(A\cup B')$. Put
$$Y=C-V(A),\qquad w=2Y-V(B').$$
For $u/m\le1-t$ the restriction at bin $j$ for $R$ uses
$$a=2w-Y(1-t)-j/Q.$$
For zero drift use $A(w)$ times the count of $H^{|R|}$ with $j/Q$ replaced by $V(R)$ in this formula and cutoff $am\le Cn-w$. Otherwise apply the integrated mass rule. To sum over $u$ use the full choice, positions $i=1,\ldots,r$ with $t=1-c_i$ and the remaining uniform part with $t=1-c_r(1-x)$, $0\le x\le1$, of mass $h-r$. Use two left samples for the zero-drift bound and twelve otherwise. The empty old list contributes just the full choice.

### Remaining forced lists

Remove the initial run as before. Internal step two already includes a free choice repeated twice and a switch of size one over a list beginning with a free gap. These descriptions are exhaustive for that step by projection. For a switched run of size $k$ exclude the latter case at $k=1$. If $T$ is the set of marks on new borders, pay $k^{|T|}$ times the old mass in each bin $j$ for $F\setminus T$, using
$$ (C-V(T)-j/Q)m+k(C-V(T))p\le Cn.$$
Use the same switch inequalities, here with 16 parts at $k=1$, four through $k=4$, one thereafter. For a free choice repeated $k\ge3$ times use the integrated rule with
$$a=(k+1)(C-V(T))-j/Q,\qquad w=k(C-V(T)).$$
Both estimates use each run length through 12, then group $k$ through $k+\lfloor k/5\rfloor$, using the smallest for restrictions and largest for the power. In the free estimate this is valid by first bounding the original number of excesses at the smallest $k$. Only $k\le Cn/(C-V(F))$ is needed.

## 4. Combination

Take the smaller of the direct forced price and the sum of the two forced estimates in Section 3 at depths zero through five. At steps seven and eight also use the [separate estimates](Kernels.md) for the forced price, the full-mark part on free lists and the entire sum where available. Add one for the empty list to the three parts (forced, free with some full, and free with all proper). Compare the result to the direct all-list price. Stop with the direct price at depth 18, taking running maxima over endpoints throughout. [Compare.cpp](Compare.cpp) can thus use these bounds on either parity.
