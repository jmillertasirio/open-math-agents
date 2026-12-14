# Counting marked lists for the window calculation

Use the [gap rule](../README.md). Length $m$ is the sum of the gaps, height $h$ their number. A mark can be a prefix sum, or equivalently the complementary suffix length. The latter is called a border. There are $H=h+1$ borders including zero and the full length, counted once each. A tuple of **positions** will mean distinct, increasing positive prefix sums. Thus a tuple of size $s$ has $\binom hs$ choices. Independent borders will be specified explicitly and may coincide.

We need upper bounds on nonnegative counts through a variable endpoint. Use the grid of every integer through 1,024 and then 256 equal cells per doubling through $2^{36}$. At a real argument of a cumulative count on integer lengths, take the floor, then the next grid point inclusive. Upper estimates need not be monotone to make this lookup valid. When a running maximum is required, it is taken explicitly.

## 1. Cumulative height moments

[Counts.hpp](Counts.hpp) is a variant of the [unsigned induction](../range/Envelope.md). Here are the details of the changes. We store sums of $\binom hj$ in the classes below, keeping orders through 40 everywhere. Propagate requirements backwards. The previous row must have the current order, and for $N>1024$ the row at $2N/3$ must have one extra order. For an initial run of $k$ equal gaps, adding the run translates moments by
$$\binom{h+k}j=\sum_{i=0}^j \binom{k}{i}\binom{h}{j-i}.$$
Weighting by $h-r$ uses
$$(h-r)\binom hj=(j-r)\binom hj+(j+1)\binom h{j+1}.$$
Replace a negative coefficient by zero for an upper bound. Active-choice moments, used below, are only needed one order lower.

The **age** is the number of consecutive singleton runs at the front, capped at seven. Age zero includes the empty list and lists whose first run has size at least two. At positive age keep separate counts for a free first gap and for a switch. A forced list in this note is nonempty and has a nonfree first gap. Arrays that include the empty list remove its known contribution when pricing forced lists.

Through 1,024 use the [height census](../census.tsv). Obtain free counts exactly by translating the census counts at all lengths below half the output length by one in height. [Ages.cpp](Ages.cpp) enumerates the forced part, retaining the age and also, for age zero, the total number of eligible switches. It can stop visiting a list of length $m$ and first gap $p$ if $m+p>1024$. Every further gap would have to be at least $p$. Forced outputs are recorded before the test for continuing. The number of eligible switches over a list with first gap $p$ is $h-\lfloor m/p\rfloor$. The excluded multiples are all prefix sums by periodicity. The program checks every forced count at fixed length and height against the difference from the census.

### Free first gaps

Write $T_j(N)$ for the full cumulative moment, $T=T_0$. The operation
$$\mathcal F g(N)=\sum_{i=1}^N g(\lfloor(i-1)/2\rfloor)$$
adds a free gap before translating the height. Use the two bounds from [Section 1 of the unsigned induction](../range/Envelope.md). The first adds the width of a cell times the input bound at its right endpoint. The second uses a uniform ratio bound for $T_j/\Phi$ through $\lfloor(N-1)/2\rfloor$ times $\Phi(N)$, since $\Phi'(x)=\Phi(x/2)$. Here
$$\Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}}.$$
For the running ratio bound on a cell $(M,N]$ either divide the total upper bound at $N$ by $\Phi(M)$ or add the two input ratio bounds for the free contribution to the remaining contribution divided by $\Phi(M)$. Through 1,024 use the exact census numerator with the lower bound on $\Phi$ at each integer.

A free singleton increments the age, subject to the cap. Sum the corresponding input classes by the first method, translating the height after insertion. Each such contribution also admits the full free bound. For a run of $k\ge2$ equal gaps starting with a free choice from the right, use $\mathcal F T_j$ at $\lceil 2N/(k+1)\rceil$, times $(k+1)/(2k)$ before translation. Indeed, over length $m$ the excess $y\ge1$ must satisfy $(k+1)m+ky\le N$.

### Switched runs

Remove a run of $k$ copies of $p$ created by a switch over a residual list of length $m$, height $h$, and first gap $q$. Then $p>m-q$ and $p>m/2$ by the [run rule](../Asymptotics.md). Every lower bound $p/m\ge\beta$ means we may use input through $N/(1+k\beta)$. This requires no distributional assumption about the gaps.

* At residual age zero use the rank bound $p_i/m\ge 1/(2-i/(h-1))$ for the $i$-th eligible switch, with no switches if $h\le1$. This follows by combining $p_i\ge q+i(m-q)/(h-1)$, from the decreasing order of the gaps, with $p_i>m-q$. Replace the right sum over ranks by $h-1$ times the integral on $[0,1]$ and bound by a left sum with 64 parts through $k=2$, eight through $k=8$, one thereafter. Also use the active-choice bound at both $2N/(k+2)$ and $3N/(3+2k)$. Indeed the repeated first gap forces $p\ge 2q$, so $p\ge 2m/3$. To obtain active-choice bounds on newly created age-zero lists, multiply by the height **before** their run. Any future switch must go beyond the run and choose a positive prefix of what remains.
* At residual age $r\ge1$ let $m_i$ be the length after $i$ removals. Put $f=(2,3,5,8,13,21,34,55)$. For $1\le i\le r$ we have $m_i/m\le c_i=2/f_i$. If the first gap is free we can use $c_i=1/f_{i-1}$. These are the [singleton inequalities](../discrete/Finite.md), obtained from $m_{i-1}>m_i+m_{i+1}$ and $m_{i-1}\ge 3m_i/2$ at a singleton. Use $\beta=1-c_i$ separately for positions $i=2,\ldots,r$. The first position only repeats.
* For the remaining $h-r$ positions, the nonincreasing order of the gaps gives $m_{r+j}\le m_r(1-j/(h-r))$. Use $\beta=1-c_r(1-t)$ in a left sum for the integral over $0\le t\le1$, with weight $h-r$. Use 32 parts at $k=1$, eight through $k=3$, and two thereafter. At age one with a switched first gap also take the maximum with $1/(2-t)$ in the same integrand. The rank bound applies to the individual prefix after $j$ further gaps whenever it is eligible, even if earlier positions are ineligible.

A singleton increments age, a longer run resets it. For the latter keep contributions separately by $k=2,3,\ldots,6,\ge7$. Include runs through $k=N$, grouping from size 16 through $K=\min(N,k+\lfloor k/4\rfloor)$ at a time. Use the smallest size for the input restrictions and the factor $(k+1)/(2k)$, the largest for height shifts, and multiply by the group size. The estimates at $N>1024$ generate the entire forced part, starting with one empty list. For the small inputs the repeated-run counts are kept together, without separating $k$.

## 2. Many internal steps

[Steps.hpp](Steps.hpp) stores two types of bounds, denoted by $R^=(N,D,s)$ and $R(N,D,s)$, for $s=0,1,2,3$. Consider a nonempty output list of length $n\le N$ and step $d\ge D$, with $s$ positions. As in the [coefficient projection](../discrete/Proper.md), the first free gap $P$ occurs over a tail of length $m$, height $h$. Before $P$ is a projected list of positive coefficients of length $d-1$ and height $j-1$. Each of its $f$ minimal free gaps selects a prefix $u_i$ of the tail, possibly zero. Overcount by allowing the selections independently. We have
$$n=dP+m+\sum_i\alpha_i u_i,\quad P\ge m+1,\quad
 \sum_i\alpha_i=d-1,\quad\alpha_i\ge 2^{f-i}.$$
Number the selections in construction order, from right to left. When a prefix reaches $P$, the new gap copies every gap already present through $P$, plus $u_i$. This doubles the total coefficients of all earlier selections. At each copy the sum of the prefix coefficients is the coefficient of $P$ in the copied gap, starting with the first gap before $P$. This proves both bounds. Also $2^f\le d$.

For the fixed-equation estimate impose any one equation on the output length and the selected $s$ positions, with positive coefficient on length and nonnegative coefficients on positions. Once the instructions, tail, and position indices are known, $P$ is determined if it exists. There are at most
$$(h+1)^f\binom{h+j}s$$
choices at $m\le(N-d)/(d+1)$. Expand the binomial by Vandermonde. Multiplication by $h+1$ in the binomial basis uses $(h+1)\binom hl=(l+1)(\binom hl+\binom h{l+1})$. Orders through $36+3$ suffice.

For the cumulative estimate drop the equation. The number of positive excesses $P-m$ is at most
$$\frac1d\int_0^N \mathbf1_{(d+1)m+\sum_i\alpha_i u_i\le Y}\,dY.$$
Use the same fixed-equation sum at endpoint $Y$ with the subtraction of $d$ omitted, weight by $1/d$, and use the upper right sum on the grid. Here and in the height induction, a right sum uses an upper bound for the actual nondecreasing integrand at each right endpoint.

### Refinements and end cases

* Keep nonempty tails separate. For $d\le127$ take a second estimate using the subset of nonzero selections. A subset with numerical bit mask $b$ (weight $2^{f-i}$ for selection $i$) has total coefficient at least $b$, or $d-1$ if all are selected. Its multiplicity is at most $h^{\operatorname{popcount}(b)}$ before the output positions are counted. For a free first gap, every positive prefix is at least $m/2$. For a switched singleton or a leading run of size two or three it is at least $m/5$, since the length after the run is less than twice the run gap. Use the all-list table with $1/2$, the forced table with $1/5$, and the remaining repeated-run table with zero. The latter includes all small repeated runs. Overlap just adds nonnegative terms. At high orders one may use the entire forced table for the last class.
* The projected-list moments are from the [minimal-list calculation](../discrete/Proper.md), with [the same code](../discrete/Cores.hpp) and the window settings. Keep $\binom{j}{l}$ through $l=3$ by translating the stored basis $\binom{j-2}l$ by two. Use exact enumeration to projected length 512, then 32 cells per doubling through $2^{36}$. Depth requirements are checked backwards as in the earlier calculation. For each $f,l$ take running maxima of cumulative upper sums and use their successive differences as masses at the **leftmost integer** of each cell. This is legitimate by summation by parts against the true nonnegative nonincreasing tail weight for $d>127$. The starting cumulative sums through 127 are exact small integers, and the step thresholds $D$ are all at most 32. Use the small-step refinement only where individual masses are exact.
* For $m=0$ all gaps equal $P$. At fixed equation use $\sum_{d=0}^N\binom ds=\binom{N+1}{s+1}$. For the cumulative count use $N\sum_{d=1}^N\binom ds/d$. For $s>0$ this is $N\binom Ns/s$, and for $s=0$ use $N(1+\operatorname{bitlength}(N))$.

For an equation taking any of $a_0$ values in a window of $b_0$ consecutive integers, if its length coefficient is $a$, the fixed cost is multiplied by at most
$$\min\left(a_0,\left\lceil\frac{b_0}{aD}\right\rceil\right).$$
Indeed one more unit of $P$ increases the length by $d$ and cannot decrease a selected position.

## 3. Ordered positive prefixes

The remaining prices in [Prices.hpp](Prices.hpp) correspond to
$$M(a,b,p)=2^{-\binom p2}\sum_{L,u}
 \frac{(N-am-\sum b_i u_i)_+^p}{p!}.$$
The tuple $u$ contains distinct increasing positive prefixes of $L$, and $p=0$ means the indicator of a nonnegative argument. The raw estimate drops the prefix costs, leaving the cumulative binomial moment of order $s=|b|$ at $N/a$ for $p=0$. For $p>0$ use the $p$-fold integral of that cumulative moment at $\lceil N/a\rceil$, times $a^p2^{-\binom p2}$. For a cell of width $l$, propagate the integrals by Taylor translation with coefficients $l^i/i!$. Use the upper endpoint cumulative count for the term of order zero if $l>1$. For $l=1$ the count is constant on the half-open cell and the left count suffices. Rational dilations use the same rule.

For forced lists take the smaller of the raw forced estimate and a sum over the classes below. For a class with first prefix at least $\alpha m$ and all later ones at least $\beta m$, write $B=\sum b_i$. Without choosing the first prefix use dilation $a+\beta B$, order $s$. With it use $a+\beta B-(\beta-\alpha)b_1$, order $s-1$. The binomial counts may include extra positions.

| Class | $\alpha$ | $\beta$ |
|---|---:|---:|
| Switched first gap, age at least four | $1/3$ | $3/5$ |
| Other switched singleton | $1/3$ | $1/2$ |
| Large-table run of size two | $1/4$ | $1/2$ |
| Large-table run of size three | $1/5$ | $1/5$ |
| Remaining repeated runs | 0 | 0 |

The first row uses the bound after two singleton removals. For the second row use the run rule if the second gap is a singleton. Otherwise it begins a repeated run. For a switch $p$ over remaining length $b$ with first gap $q$, $p>b-q$, hence $p+q>(p+b)/2$ in either case.

On free lists write $m=2z+y$ with $y\ge1$. Each positive prefix is $z+y$ plus a prefix of the old list. The first of these old prefixes may be zero. Putting $w=a+\sum b_i$, the price for the free part is at most
$$\frac{2^p}{w}\left(M(a+w,b,p+1)+M(a+w,b_{\rm tail},p+1)\right).$$
Use the decreasing integral over $y\ge0$ instead of the positive integer sum. This bound is used for nonempty tuples and at most four rounds. The full price always admits the raw estimate. When $s=0$ the raw estimate already includes the empty list.

### Expanding specified inner steps

For $a m+\sum b_i u_i$ with inner step $e$, [forms.py](forms.py) uses the [profile rule](../range/Prices.md) to produce forms
$$w y+c z+\sum t_i v_i,\qquad c=a+w,\quad w\ge ae,\quad y\ge1.$$
Here $z$ is the new tail length and $v_i$ are distinct positive prefixes of that tail. Each form has a multiplicity. For a fixed equation or window use $M(c,t,0)$ with the spacing rule above, replacing $aD$ by $w$. Above the last expanded step use $R^=(\lfloor N/a\rfloor,D,|b|)$ with spacing $aD$. Empty lists are handled separately. Further signed uses of the forms are in [the kernel bounds](Kernels.md).
