# The finite induction for cumulative signs

Use [the gap rule](../README.md). In particular a list determines one period set. A border is a suffix length of the gap list, including its total length $m$ and zero. Height $h$ is the number of gaps, hence also the number of proper borders. Let $\epsilon_i=(-1)^i$, $\sigma=\sum_{v\in B_L}\epsilon_v$ and

$$P_+=\sigma,\qquad P_-=1-\sigma,\qquad C_\eta(N)=\sum_{|L|\le N}P_\eta(L),\qquad
L_\eta=\max(0,-\eta(\sigma-1/2)).$$

Here $\eta=+1,-1$, so $P_\eta=1/2+\eta(\sigma-1/2)$. Distinguish the single-list loss $L_\eta$ from the list itself. The sum includes the empty list with $\sigma=1$. The two signs will always use the same estimates, with their corresponding losses.

Define

$$(Fg)(N)=\sum_{0\le j<N}g(\lfloor j/2\rfloor),\qquad
\Phi(x)=\sum_{l\ge0}\frac{x^l}{l!\,2^{l(l-1)/2}},\qquad P(x)=\Phi(x+2).$$

If $g$ is a cumulative sum, $Fg$ counts each object of size $m$ at all new sizes $2m+x$ with integer $x\ge1$. This is precisely the operation of putting a free gap $m+x$ at the front. We use the operator also for signed cumulative sums.

The [finite calculation](Finite.cpp) establishes a lower bound on $C_\eta/P$ by induction. For each integer beyond the exact base $N_0=7680$ it suffices to have

$$C_\eta(N)\ge(F C_\eta)(N)-E_\eta(N).\tag{1}$$

We use the nonnegativity of $C_\eta$ already proved at all smaller arguments. First we describe the auxiliary **upper bounds**, then the costs in (1), and finally how to pass from one interval to the next.

## 1. Runs and ages

Remove the first run of $k\ge1$ equal gaps $p$, leaving length $m$ and height $h$. The new length is $m+kp$.

* A **fresh** run uses $p=m+x$ with $x\ge1$.
* A **switch** uses $p=m-v$ where $v$ is a proper border of the residual list. Its first gap $q$ satisfies $q<p$ and $q\nmid p$. In particular $p>m-q$ by subtraction of periods, and $p>m/2$. See [the proof of the run rule](../Asymptotics.md).

Call a list forced when the first gap is not free. We include the empty list with the forced family in upper bounds. For lengths at most $B=1024$ let the age be the number of initial free gaps capped at 7. At a larger length a run of size at least two resets age to zero. A run of size one increments the old age, capped at 7. At a positive age we remember whether the first gap is free or a switch. This convention leaves every forced list of length at most $B$ in age zero.

Write $m_i$ for the suffix length after removing $i$ individual gaps. At age $r\ge1$ the first $r$ runs have size one. Consequently

$$m_i\le \frac{2m_0}{f_i}\quad(1\le i\le r),\qquad
(f_0,f_1,\ldots)=(2,3,5,8,13,21,34,55,\ldots). \tag{2}$$

Indeed one removal gives $m_{i-1}>\tfrac32 m_i$, and $m_{i-1}>m_i+m_{i+1}$ whenever the second suffix is present. For a switch use $p>m_i-q=m_{i+1}$. Backward iteration proves (2). When the first gap is free we may use $m_i\le m_0/f_{i-1}$ for $2\le i\le r$ by applying the previous bound starting one position later. Every mark after position $r$ has the bound for position $r$.

## 2. Arrays of nonnegative bounds

The grid consists of all integers from 0 to $B$, then 256 equal intervals per doubling up to $2^{60}$. For a nonnegative cumulative sum evaluated at a nongrid integer, a lookup rounds the argument up to the next grid point. In formulas involving counts always take the specified integer floor or ceiling first.

[Bounds.hpp](Bounds.hpp) stores bounds on sums of the three quantities $(1,L_+,L_-)$ with binomial factors. For the full family use $\binom{h}{j}$. For age $r$ use $\binom{h-r}{j}$. Subfamilies and every coordinate may have their own upper bounds. Lists that are counted twice can be kept in these arrays. We use upper bounds throughout this section.

* Increasing height by $k$ combines the moments with $\binom{k}{i}$ by the binomial identity. If $r$ also changes, use the increase in height minus age. In particular the shift at a singleton is zero unless the age cap was reached. For a reset the shift is $k+r$.
* With $z=h-r$, multiplying by $z+a$ gives moment $j$ equal to $(j+a)$ times moment $j$ plus $(j+1)$ times moment $j+1$ of the original array. The required orders are assigned in a reverse pass. All rows support at least order three. If an extra order is needed at argument at most $2N/3$, assign it at the rounded upper endpoint and at all earlier rows.
* A change of at most $k$ in $\sigma$ increases either loss by at most $k$. In a single fresh extension the change is $\epsilon_x$. Pairing consecutive $x$ gives average loss at most $L_\eta+1/4$, since $\sigma-1/2$ is a half-integer. An unpaired term costs at most another $3/4$ beyond this. This rule can be applied for each original list with its own range of $x$.

The initialization in [Inputs.hpp](Inputs.hpp) reads [the height census](../census.tsv). It converts proper sums and squares to full sums and squares. If a class of fixed height has size $a$, sum $s$ and square sum $q$, Cauchy's inequality gives

$$\sum L_\eta\ \le\ \frac{\sqrt{a(4q-4s+a)}-\eta(2s-a)}4.$$

To split the census by age, start with all lists. From those having at least $i$ initial free gaps compute the class having at least $i+1$ by one free extension. At output length $n$ each input of length at most $\lfloor(n-1)/2\rfloor$ occurs once, with height increased by one and sign sum increased by $\epsilon_n$ per list. Subtract these exact counts, sums and square sums before applying the inequality. Stop splitting at 7.

## 3. Propagation of the upper bounds

[Moments.hpp](Moments.hpp) uses the following rules, with arguments rounded as above. Put $U$ for the cumulative total count, and $D$ for the forced count including the empty list.

**Fresh runs.** For $k=1$ apply $F$ to each moment with the paired $1/4$ allowance above. On the interval $(M,N]$ of the grid the increment is bounded by $N-M$ times the input at $\lfloor(N-1)/2\rfloor$. For the final unpaired terms add $3/4$ times the corresponding count there. This gives the fresh contribution to the new age. We also retain the sum of the paired arrays translated to full residual height. This bounds $F$ applied to the original count and losses even without the pairing allowance.

For $k\ge2$ the number of positive excesses available at length $m$ is bounded by

$$\left\lfloor\frac{N-(k+1)m}{k}\right\rfloor_+
 \ \le\ \frac{k+1}{2k}\left(\left\lceil\frac{2N}{k+1}\right\rceil-2m\right)_+.$$

Here the subscript denotes positive part. Thus we can use the retained $F$ array at $\lceil2N/(k+1)\rceil$, with factor $(k+1)/(2k)$, a height shift of $k$ and loss allowance $k$.

**Switches.** For $r=0,1$ use the [rank bound](../sign/Tail.md). In increasing order of eligible prefix lengths $p_j$, for $h>1$ we have $p_j/m\ge 1/(2-j/(h-1))$. There are no switches at $h\le1$. Indeed $p_j$ includes the first gap $q$ and at least the next $j$ gaps, whence $p_j\ge q+j(m-q)/(h-1)$ by the order of the gaps. Also $p_j>m-q$. Minimize their maximum. For the decreasing indicator of fitting at length $N$, the right endpoint sum is bounded by the integral over $0\le y\le1$ times $h-1$. Use $h-r$ for this factor and an upper sum on 28 equal intervals for $k\le3$, three for $4\le k\le10$, one otherwise. At a left endpoint $y$ use all lengths up to

$$\left\lfloor\frac{N}{1+k/(2-y)}\right\rfloor.$$

For age zero take the minimum coordinatewise with another bound at $\lfloor N/(1+k/2)\rfloor$. In the small base use the height as a bound on the number of available choices. For a leading run of size at least two at a larger length the choices are at most the height **before** that run. In fact a switch cannot use an initial multiple of its first gap. A prefix ending beyond the run must select a positive prefix of the remaining list. This bound is stored at creation of the age-zero row, by multiplying by the earlier height before shifting. The stored order is one below the other arrays.

For $r\ge2$ position one cannot be used, as it just repeats the first gap. Use one term for each of positions $2,\ldots,r$ and $h-r$ terms with the bound for position $r$. If $v/m\le\alpha$ from (2) or its free version, use the input up to $\lfloor N/(1+k(1-\alpha))\rfloor$. Add $k$ to the loss allowance and shift as above. In the singleton case keep the contribution with a forced predecessor separately for Section 4.

For all larger-length rows add the small age-zero base. Fresh singleton outputs from the small range are already covered by the fresh rule, as are all small forced lists by the base. A switch or longer run already counted in that base can occur again in an upper sum. All such extra contributions are nonnegative.

**Grouping run sizes.** Use individual $k$ through 11, then consecutive groups $[k,K]$ with $K=\min(N,k+\lfloor k/3\rfloor)$. Use the smallest $k$ for every size restriction and for the decreasing factor $(k+1)/(2k)$, the largest $K$ for all height, loss and multiplicity upper bounds, and multiply by the number of terms. The age of all these outputs is zero.

## 4. The costs in (1)

Fix one of the two signs. All counts and costs here are cumulative through $N$. A **cost** is an upper bound on what has to be subtracted from $F C_\eta$. At the empty list the signed contribution is nonnegative.

For one fresh gap the old contribution is exactly $F C_\eta$. The alternating excess costs at most $U(\lfloor(N-1)/2\rfloor)$.

For a fresh run of $k\ge2$ gaps over length $m$ the added signs are $\epsilon_x$ in odd positions and $\epsilon_m$ in even positions, counting out from the residual list. At each fixed excess $x$ the old signed sum is nonnegative by induction. The odd positions cost at most $\lceil k/2\rceil U(\lfloor N/(k+1)\rfloor)$ by alternation over $x$. For the even positions we need the alternating sum of $A(m)$ up to $M_x=\lfloor(N-kx)/(k+1)\rfloor$. Split $A(m)$ into the free first-gap count and the forced part. The former is nondecreasing from zero at $m=0$ and hence its alternating sum has absolute value at most $A(M_x)$, omitting negative endpoints. Each endpoint occurs at most twice. Sum the forced part absolutely. The resulting cost for all positions is at most

$$\left(k+\lfloor k/2\rfloor\right)U(\lfloor N/(k+1)\rfloor)
+\lfloor k/2\rfloor\frac{k+1}{2k}(FD)(\lceil2N/(k+1)\rceil).$$

For a switch of $k\ge2$ the cost per choice is at most $L_\eta+k-1/2$, since the starting value is at least $1/2-L_\eta$. Use the same switch bounds as in Section 3. For $k=1$ use $L_\eta+1/2$ only on predecessors that are forced. The remaining predecessor starts with a free gap and needs a more accurate estimate.

## 5. A switch above one or more free gaps

The new list at a singleton switch above a free predecessor has a distinguished border $v$ of that predecessor. It is any proper border except the largest proper border. In fact for a free first gap $q$ at length $m$ we have $m<2q$, and every prefix longer than $q$ is eligible. Peel consecutive free gaps until reaching the suffix of length $v$, hitting a forced list, or removing five gaps. Let $t$ be the number removed, $1\le t\le5$, set $s=2^t$, and let $b$ be the length of the residual list $L$. Write $x_i\ge1$ for the excesses, starting with the outermost free gap. The length before the switch is $m=sb+\sum_{i=1}^t 2^{i-1}x_i$. The final length and signed contribution are

$$2m-v=2sb-v+\sum_{i=1}^t 2^i x_i,\qquad
P_\eta(L)+\eta\epsilon_v+\eta\sum_{i=1}^t\epsilon_{x_i}.\tag{3}$$

There are exactly two possibilities.

* The marked suffix is reached, so $v=b$. Here $2\le t\le5$, since the largest proper border is excluded. Any residual list is allowed.
* The border $v$ is proper in $L$. For $t<5$ the residual list must be forced. For $t=5$ all residual lists are allowed.

Conversely each choice in these two cases gives the specified switch, with exactly this stopping depth. In particular no sign is estimated by adding extra copies of a signed family.

Put

$$H=\left\lfloor\frac{(N-2)s}{4s-2}\right\rfloor,\qquad
J(c)=\left\lfloor\frac{N}{2-c/s}\right\rfloor.$$

**Alternating excesses.** For either family let $V$ count the residuals, including a choice of proper mark in the second family. The last sum in (3) costs at most $(s-1)F^{t-1}V(H)$. Fix all variables except $x_i$ and use alternation, leaving at most one contribution if the length with $x_i=1$ fits. For $i>1$ replace that coordinate by $\lceil x_1/2^{i-1}\rceil$ and set $x_1=1$. This cannot increase the length and has at most $2^{i-1}$ preimages. For $i=1$ the multiplicity is one. With $x_1=1$ and $v\le b$, the length constraint implies

$$2^{t-1}b+\sum_{i=2}^t2^{i-2}x_i\le H.$$

Summing the multiplicities gives $s-1$.

**The case $v=b$.** For fixed excesses the sum of $P_\eta(L)$ over $b$ is nonnegative by induction. For $\epsilon_b$ use the same free and forced split of $A$ as before. With $x_2,\ldots,x_t$ fixed, the endpoint in $b$ occurs for at most $s$ values of $x_1$, since the coefficient of $b$ is $2s-1$. Thus the free part costs at most $s F^{t-1}U(H)$. For the forced part use $F^t D(J(1))$, since $b\le m/s$ implies $m\le J(1)$.

**A proper mark in $L$.** First include all $m\le\lfloor N/2\rfloor$. Every proper mark then fits, giving exactly $(F^t Y_\eta)(\lfloor N/2\rfloor)$ for the first two terms of (3), where

$$Y_+(u)=\sum_{L:\,b\le u}\big((h+1)\sigma-\epsilon_b\big),\qquad
Y_-(u)=\sum_{L:\,b\le u} h -Y_+(u).$$

The family is forced for $t<5$ and unrestricted for $t=5$. The [signed table](../../compact/Weighted.md) supplies both functions through $u=3840$. For the forced family subtract the free contributions. Over an old list of height $h$ and sign sum $\sigma$, a free extension to length $b$ contributes $(h+2)\sigma+(h+1)\epsilon_b$ to $Y_+$, with $h+1$ proper marks.

Use the positive part of $Y_\eta$ through 3840 and zero afterwards as a lower credit. The negative part is at most six through 3840, checked during initialization. Beyond 3840 use the cumulative upper bound on $\sum h(L_\eta+1/2)$ in the appropriate family, increased to at least six for a nondecreasing majorant. Indeed the negative part of $P_\eta(L)+\eta\epsilon_v$ is bounded by $L_\eta+1/2$ per choice. Apply $F^t$ to both bounds. For the credit, the first $F$ is exact, giving a nonnegative nondecreasing function. For subsequent applications use lower sums at left endpoints. A credit used on a whole grid interval takes the lower endpoint of that interval.

**The extra lengths.** Let $Z(c)$ be the cumulative sum of $L_\eta+1/2$ per proper mark with $v>cb$ in the residual family. Any terms with $m>J(0)$ have $m\le J(1)$. For $J(c)<m\le J(d)$ the mark must satisfy $v>cb$, since $v\ge2m-N>(c/s)m\ge cb$. Hence their cost is at most the increase of $F^t Z(c)$ from $J(c)$ to $J(d)$. For unrestricted lists take just $[0,1]$. For forced lists split at

$$0,\ 2/34,\ 2/21,\ 2/13,\ 2/8,\ 2/5,\ 1/2,\ 2/3,\ 1.$$

Use (2) to count the possible positions at each age, allowing all $h-r$ deeper marks if the bound for position $r$ passes the cutoff. At age zero this just uses $h$. For $c\ge1/2$ and an upper length above $B$ take the minimum with an estimate using only the size $k$ of the first run as the number of choices. Indeed the length before a run of size at least two is at most half the output length. For a singleton switch at input length $m$ the proper borders below $m$ have length at most $m-q<p<(m+p)/2$. The second estimate is built over **all** switches and fresh runs of size at least two, including the outputs below $B$.

The interval calculation in [Signs.hpp](Signs.hpp) makes these costs uniform on a whole grid interval. Evaluate the two $J$ endpoints at its right edge, lowering the first endpoint by one. The length of the resulting integer interval majorizes the count at any earlier argument, since the unrounded width is increasing and rounding changes an integer count by at most one. The right endpoint only increases. The true increments of $F^t Z(c)$ are nonnegative and nondecreasing since $t\ge1$. Moving to the enlarged interval is therefore valid. For the sum over complete cells use the difference of two stored upper values. Each later value was formed from the earlier one by adding upper bounds on every intervening increment, rounding up, so this difference is an upper bound too. For partial cells use the corresponding upper slopes times the exact number of indices.

## 6. The signed induction and rounding

Write $D_\eta=F C_\eta$. All the preceding costs give (1) at every index of the cell, by using the upper endpoint for nondecreasing estimates and the interval rule of Section 5 for the extra lengths. A negative net cost may be replaced by zero.

For $N\le N_0$ initialize $C_\eta$ and $D_\eta$ exactly from the signed table and verify nonnegativity at every index. Up to $2N_0$ we can still evaluate every $D_\eta$. Beyond $2N_0$, for a cell $(M,N]$ use the minimum $d$ of the certified lower bounds on $C_\eta/P$ from the cells containing $M/2$ and $(M/2,N/2]$. The grid is aligned under doubling. From $\Phi'(x)=\Phi(x/2)$ we get, for $j\le x\le j+1$,

$$P'(x)=\Phi((x+2)/2)\le\Phi(\lfloor j/2\rfloor+2)=P(\lfloor j/2\rfloor).$$

Thus $D_\eta(i)\ge D_\eta(M)+d(P(i)-P(M))$ for every integer $M\le i\le N$. For the ratio to $P(i)$ take the smaller of the two normalized endpoint bounds. Indeed the interpolating expression divided by $P(i)$ is affine in $1/P(i)$. Subtract the upper cost divided by the lower bound on $P(M)$ to obtain a lower bound on $C_\eta/P$ throughout the cell. The code requires this to be positive. It can therefore use nonnegativity at all smaller indices in (1). Terms in Section 4 or 5 invoking that assumption have residual lengths less than the left endpoint of the cell.

The exact census arithmetic uses signed 64-bit integers for its small per-height entries and signed 128-bit integers for cumulative sums of the larger table. The grid arguments are integers, with 128-bit intermediates for rational cutoffs. Indices of moments, finite values and the rounding mode are checked. The nonnegative majorants use extended precision with rounding toward positive infinity. Lower arithmetic uses sign reversal of the corresponding upper operation. The square root used in the upper Cauchy bound is checked by squaring with downward rounding. For $P$ use terms through order 160. The entire remaining tail is bounded above by the term of order 160, since the subsequent ratios are below $1/2$. The code requires at least 64 bits of significand and a sufficiently wide exponent range and checks for floating-point exceptions other than inexact arithmetic.

The [continuation](Tail.md) uses the bounds in the last two octaves to pass to every larger integer.
