# Counting the larger steps

This refines [the window count](../window/Counts.md). For a gap list write $m$ for its length (sum), $h$ for its height (number of gaps), $H=h+1$, and $B_L$ for its set of suffix lengths, called borders. A prefix of length $u$ corresponds to the border $m-u$. Include both endpoints. An **ordered** selection of $s$ positions means distinct positive prefixes in increasing order. Independent marks, when specified, may be repeated or zero.

[Tables.hpp](Tables.hpp) stores intermediate arrays for one build. [Census.cpp](Census.cpp) constructs the upper bounds of [Counts.hpp](../window/Counts.hpp) and [Steps.hpp](../window/Steps.hpp) without changing the recurrences. In particular, at a real cutoff for an integer length, take the floor and then the least grid point at least that large. The grid has all integers through 1,024 and then 256 cells per doubling. The ordering of upper estimates between nearby arguments is immaterial when the underlying counts are cumulative.

## 1. Questions about step at least $D$

A nonempty list has a first free gap $P$ with a tail $L$ to its right. Thus $P>m$. The gaps before it are copied from prefixes. In this section let $n$ denote the **output** length and $j$ the number of gaps through $P$. Project the part before $P$ to the coefficients of $P$ in its gaps. By [the projection rule](../discrete/Proper.md) it is a list of length $d-1$, height $j-1$, with every free gap minimal. The integer $d$ is the step. Its $f$ minimal free gaps record the copies reaching $P$. Each makes one choice from the $H$ prefixes of $L$. Write these choices as $u_1,\ldots,u_f$ in construction order.

Use the following two counts through $N$, each with $s\in\{0,1,2,3\}$ ordered positions on the output.

* $F_s(N,D)$ counts tails, instructions and position indices admitting at least one $P$ with $n\le N$, for $d\ge D$. It ignores the multiplicity of $P$.
* $R_s(N,D)$ counts these with the multiplicity of $P$.

The first bounds a single equation on the length and the selected positions, with positive integer coefficient $a$ on length and nonnegative coefficients on the positions. Increasing $P$ by one increases this expression by at least $ad$. For $e$ equations with the same left side and right sides in $b$ consecutive integers use
$$\min(e,\lceil b/(aD)\rceil) F_s(N,D).$$
The window bounds on both counts remain available. [Ranks.cpp](Ranks.cpp) forms another pair of bounds through $2^{24}$ and takes coordinatewise minima.

### Small $P$

[Cap.cpp](Cap.cpp) bounds both questions by all nonempty lists with $P\le16$, counted with their ordered positions. Through 2,048 use the gap rule directly. At every insertion, all free gaps are restricted to be at most 16. This is equivalent to the condition on the first one, by the nonincreasing order of the gaps. The count is 8,020,353,515. The enumeration records an output before testing whether any further gap can fit. It records age (leading singleton runs, capped at seven) and the number of available switches at age zero.

Beyond 2,048 use the same switch calculation as for the window, with two simplifications. Use the weaker switched singleton inequalities for all singletons. Group run sizes $k$ from 24 through $K=\min(N,k+\lfloor k/12\rfloor)$ at a time. Earlier sizes stand alone. If a run starts with a free choice over a tail of length $b<16$, its multiplicity in that choice is bounded by
$$\big(\min(16,\lfloor (N-b)/k\rfloor)-b\big)_+.$$
Use the height moments for that exact length. For switches use the earlier input restrictions at $k$, and for both use height shift $K$ and multiplicity $K-k+1$. For a new nonsingleton run of gap $p$ over a residual list of height $h$, the number of available future switches is $h$ for a free choice and $h-1$ for a switch. Indeed the old length in the second case is in $[p,2p)$.

We will also need a separate price $J(N)$ for **one fixed length**, without marks, in this class. Remove the first run of size $k$. Its gap is determined by the equation and the residual list. For a free choice over length $b<16$, use all $k\le (N-b)/(b+1)$. For a switch over length $b$ use $b\le N/(1+k\beta)$ at residual ages zero, one and at least two respectively, with $\beta=2/3,1/2,3/5$. These are the repeated-run lower bound, the general switch bound and the lower bound on the second prefix. The switch goes beyond the first gap. Group these $k$ as before, allowing even a complete last group. This bound is only used for the two separate equations in Section 3.

### Empty tail

Here every gap equals $P$. Allow all $P$ and use the [window estimates](../window/Counts.md) $\binom{N+1}{s+1}$ for $F_s$ and $N\binom Ns/s$ for $R_s$ when $s>0$. At $s=0$ use $N(1+\operatorname{bitlength}(N))$ for $R_0$. The overlap with the small-$P$ count is harmless.

## 2. Weighted prefix ranks

Take $m>0$, $P\ge17$, $d\ge2$. Allow the $f$ choices independently. We have
$$n=dP+m+\sum_i\alpha_i u_i,\qquad \sum_i\alpha_i=d-1,\qquad 2^f\le d.$$
Use lower weights $c_i\le\alpha_i$. For $f=1$ use $d-1$. Otherwise use
$$c_1=\lceil d/2\rceil,\qquad c_i=2^{f-i}\quad(2\le i\le f).$$
Each new choice doubles all previous totals. For the first weight, immediately after the first choice the coefficient of $P$ is two in the total and one in the gap just inserted. Both are at most twice the respective coefficient of $u_1$. A copy stopping before $P$ adds such bounds on individual gaps. A copy through $P$ uses the bound on the whole total. This proves the first inequality inductively.

Set $Z=(d+1)m+\sum_i c_i u_i$. For $F_s$ use $Z\le N$, $16d\le N$. For $R_s$ integrate the same count in the endpoint $Y$ from 0 to $N$, with factor $1/d$. In fact the number of admissible $P$ is at most
$$\frac{(N-\max(16d,Z))_+}{d}.$$
This follows separately by starting at $P=17$ and at $P=m+1$. In both questions multiply by
$$\binom{h+j}s=\sum_{l=0}^s\binom hl\binom j{s-l}.$$

Use a partition of the tails into free first gap, repeated first run, and switched first gap with age $1,2,\ge3$. Use $r=1,0,1,2,3$ respectively. In addition use the complete nonempty family with $r=0$ as an alternative. Write $f_i=2,3,5,8,13,21,34,55$ starting at zero. Prefixes at positions $i\le r$ have normalized length at least $1-\beta_i$, with $\beta_i=2/f_i$ or $\beta_i=1/f_{i-1}$ on the free class at $i=1$. Always take $\beta_0=1$.

Overcount each mark by the zero prefix, these $r$ lower locations, and the uniform distribution on $[1-\beta_r,1]$ with mass $h-r$. Indeed the next $l$-th prefix is at least $1-\beta_r(1-l/(h-r))$ in units of $m$, by nonincreasing gaps. The cutoff is nonincreasing in each choice, so independent upper integrals apply. This argument uses the ranks of the actual gaps and makes no assumption about random lists.

The computation rounds down each contribution $c_i u_i/(dm)$ to multiples of $1/96$. For the continuous part use the overlap of the scaled uniform interval with each bin. Accumulate over the number $v$ of continuous choices. The required height weights are $(h-r)^v\binom hl$. Compute their coefficients in the binomial basis by repeated multiplication, using
$$(h-r)\binom hj=(j-r)\binom hj+(j+1)\binom h{j+1}.$$
On the free class use the stored height $h-1$ and Pascal's identity. Drop negative coefficients after forming the polynomial. The intermediate signed coefficients fit in 128 bits. The sum of their absolute values starts at most two and grows by a factor below 50 for each of at most 20 multiplications.

### Summing the steps

At fixed $f,l$, use the cumulative projected counts weighted by $\binom jl$ from [Cores.hpp](../discrete/Cores.hpp), as described in [the window calculation](../window/Counts.md). The step masses are exact at least through $d=128$. At higher steps summation by parts moves the increments of a dominating cumulative sum to the leftmost integer $d$ of each block, raised to $2^f$ if necessary. This applies to the **underlying** relaxed count before estimation by tables. At fixed $f$, the lower weights are nondecreasing in $d$, so this count and the rate for integration are nonincreasing. The smallest possible step and all the step thresholds used in the final estimates are respected.

For speed group the resulting masses again at thresholds $2,\ldots,16,20,24,32,64,\ldots,2^{20}$, doubling from 32. For a group beginning at $a$ and summed bin number $b$, replace $d+1+db/96$ in the length restriction by
$$\frac a{96}\left\lfloor \frac{96(d+1)+db}{a}\right\rfloor.$$
Use $16a$ for the onset, retaining $1/d$ in the rate. No $d>2^{20}$ matters. For each group take the better of the partitioned and complete family bounds, then use a right sum of the rates for the cumulative count.

## 3. A congruence for steps from 33 onwards

For $2^{16}\le N\le2^{19}$ we compute a second bound on the loss from $d\ge33$. The two negative length equations use $k-1,k-12$ with $k\le N$. For small $P$ allow $2J(N)$, and for empty tails allow $N+1$. At larger $P$ on nonempty tails, each assignment gives at most one solution across the two equations, since $d>11$. Use Section 2 at cutoff $N-d$ for $Z$, keeping the test $N\ge16d$. Here steps are priced individually after the projected-count calculation.

One may instead drop the last mark from the length restriction and bound its possibilities by congruence. Denote its true coefficient by $z$, and the step just before it was introduced by $c$. At that insertion the step doubles and $z$ starts at one. All later copies stop before $P$ and preserve
$$d\ge c(z+1),\qquad c\ge 2^{f-1}.$$
Indeed, the step contribution in each added gap is at least $c$ times its coefficient of the last mark. Hence $d/\gcd(d,z)\ge o=1+2^{f-1}$. This is the spacing between possible last prefix lengths for one right side. Both equations can contribute only if $\gcd(d,z)$ divides 11. Then the spacing is at least $e=\max(o,\lfloor d/11\rfloor)$, and one may take $e=d$ when $11\nmid d$. Use this last improvement only through step 128.

If the remaining restrictions give an upper limit $m_0$ on $m$, the price for the last mark is at most
$$\max\{1+\lfloor m_0/o\rfloor,\ 2+2\lfloor m_0/e\rfloor\}.$$
For summation by parts one can first use the actual $m$ in this bound, then enlarge it after the rank integrations. Both the unrestricted cost and this second cost are nonincreasing in $d$ above 128. Use the smaller of the two per projected mass.

The program also records the same estimate starting at step 129 for the [next comparison](../near/README.md). It includes the same two extra terms for small free gaps and empty tails.
