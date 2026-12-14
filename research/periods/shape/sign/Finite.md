# Bounding the series on a compact interval

This note describes the first calculation used in [Tail.md](Tail.md). It gives the inequalities checked in the computation, including the treatment of infinitely many possible run lengths. The arguments use the gap rule and the subtraction lemma from [Section 1 of the growth argument](../Asymptotics.md). The transfer to the individual coefficients is in [Transfer.md](../Transfer.md).

For a list $L$ let $m$ be its word length, $h$ its number of gaps, and $b$ a border. The zero border and the full length are included. There are $h$ proper borders and, when $m>0$, $h-1$ positive proper ones. Set

$$a=(-1)^m,\quad \sigma=\sum_{b\in B_L}(-1)^b,\quad
Z(t)=\sum_L e^{-tm},\quad Z_S(t)=\sum_L\sigma e^{-tm}.$$

Use $f(t)=1/(e^t-1)$ and $R(t)=e^t\prod_{j\ge0}(1-e^{-2^jt})^{-1}=f(t)R(2t)$. Our objective is lower bounds for $Z_S/R$ and $(Z-Z_S)/R$ on the last doubling interval, with upper bounds for several moments along the way.

## 1. An exact recurrence on lists

For a nonempty list let $q$ be its first gap and put $r=\lfloor m/q\rfloor$. The period $q$ implies that all its multiples through $rq$ are periods. A proper border $b$ is called active if $p=m-b$ is not a multiple of $q$. Thus the number of active borders, including zero when active, is $g=h-r$. Write $V$ for the sum of their signs. Each active border allows a switch to the new gap $p$. The subtraction lemma gives $m<p+q$, so $b<q$, $b<p$ and $b<m/2$.

Fix $M=344$. Lists of length at most $M$ are counted exactly. For any longer list read the gaps from the right, stopping at the first crossing of $M$ and including any further consecutive copies of the crossing gap. This is the initial contribution in Section 6. For every subsequent run of $k$ equal gaps $p$, the old length $m$ is above $M$ and the gap differs from the old first gap. This gives a disjoint decomposition by the final run attached. There are exactly two possibilities.

* **Fresh.** $p=m+x$ with $x\ge1$. Put $w=(-1)^x$. The new active borders are all the old proper borders. Indeed among the new proper borders the multiples of $p$ as periods exclude exactly the $k$ new ones.
* **Switch.** $p=m-b$ for an active border, $w=(-1)^b$. Now $m/2<p\le m$. The new active borders are all the old proper borders except $b$.

For both operations the new length is $n=m+kp$, the height becomes $h+k$, and the new proper borders consist of the old proper borders together with $m+ip$ for $0\le i<k$. Setting $d_0=\lfloor k/2\rfloor$, $d_1=k-d_0$, we have

$$\sigma'=\sigma+d_0 a+d_1w,\qquad
a'=\begin{cases}a&k\text{ even},\\w&k\text{ odd}.\end{cases}$$

For a fresh run $(g',V')=(h,\sigma-a)$, and for a switch $(g',V')=(h-1,\sigma-a-w)$.

## 2. Quantities stored

All sums in the main recursion are over $m>M$. Each quantity is summed against the price

$$\binom{h-1}j e^{-tm}/R(t),\qquad j\ge0.$$

We retain lower bounds for the following five signed quantities, for each $\eta\in\{1,-1\}$ and $c=(1-\eta)/2$.

$$P=c+\eta\sigma,\qquad G=gP,\qquad A=\eta a,\qquad D=gA,\qquad E=\eta V.$$

Here $A,D,E$ denote fields local to this calculation. The program stores the **negatives** of the lower bounds. A bar on a field below denotes the other choice of $\eta$. For the estimates without cancellation, the program stores upper bounds for

$$U=1,\qquad L_\eta=(-\eta(\sigma-1/2))_+.$$

The three nonnegative fields are also stored on marked lists, once for each **positive** proper border and separately once for each positive active border. The marks are placed in bins with the following upper endpoints $\omega$ for $b/m$.

$$\frac1{64}\{1,2,4,6,8,12,16,20,24,28,32,40,48,56,64\}.$$

The active bins stop at $32/64$. A bin need only be an upper bound for the ratio. When a mark is split among bins with nonnegative fractions summing to one, every receiving bin must satisfy this condition. The allocations described below are independent of $t$ and $j$. The same border may have different allocations in the active and proper tables. For long runs we store two special sums in place of the ordinary proper bins, described in Section 7.

### Height and price rules

For any field, multiplication by $h-1$ before summation is implemented at order $j$ by taking $j$ times order $j$ plus $(j+1)$ times order $j+1$. This follows by multiplying the binomial coefficient. For $h$ use $j+1$ in both terms. After the run calculations, adding $k$ to the height is the convolution with $\binom{k}{l}$ by Vandermonde's identity.

The cells are $[t_i,t_{i-1}]$ with $t_i=2^{1-i/224}$ for $1\le i\le77\cdot224$. For a dilation $\lambda>1$ the normalized price multiplier is $R(\lambda t)/R(t)$, increasing in $t$ by [Tail.md](Tail.md). If the underlying sum is nonnegative we can round the dilation **down** to $2^{d/224}\le\lambda$ before applying this rule. This uses monotonicity of the unnormalized sum with its fixed bin allocations. Then the input cell has index $i-d$. For signed sums the program uses $\lambda=k+1$ exactly. This dilated interval meets at most two cells apart from shared endpoints. Take the worse bound, and multiply using the endpoints of the price multiplier, with the appropriate direction for the sign. When $k=1$ the fresh multiplier including $f(t)$ is exactly one.

For $\tau\ge2$, every required input field is bounded in absolute value even before division by $R(\tau)$ by

$$\sum_{m>M}4^m (m+1)^3 e^{-2m}<2^{-210}.$$

Indeed the number of lists is bounded by the number of compositions, the binomial coefficient by $2^m$ and all remaining weights including marks by $(m+1)^3$. For the displayed estimate one may sum from $345$ with successive ratios below $0.55$. This bound also works after division by $R(\tau)\ge1$. For a dilation at most 9 that always lands there the multiplier is at most $e^{16}<2^{25}$ by the product for $R$.

The maximum signed order in cell $i$ is $\lfloor(77\cdot224-i)/224\rfloor$. The maximum unsigned order is $4+\lfloor(77\cdot224-i)/d_*\rfloor$ with $d_*=\lfloor224\log_2(3/2)\rfloor$. The signed inputs use dilations at least two, and the ordinary unsigned transfers at least $3/2$. The smaller dilations in Section 4 only feed the signed estimates. The longer runs in Section 7 that use up to four additional orders have dilation at least $5.5$ and $\lfloor224\log_2(5.5)\rfloor\ge4d_*$. The program checks all such lookups.

## 3. Signed sums for $1\le k\le8$

For fresh runs use the argument $(k+1)t$ and sum the geometric series on $x$. The extra price multiplier is $f(kt)$. The mean of $w$ is $-\delta$, $\delta=\tanh(kt/2)$. The contributions, before multiplication by these prices, are

$$P'=P+d_0 A-\eta d_1\delta U,\qquad
A'=\begin{cases}A&k\text{ even},\\-\eta\delta U&k\text{ odd},\end{cases}
\qquad E'=P+\bar A-cU.$$

A positive multiple of $U$ in the bias terms may be dropped for a lower bound. The $G',D'$ contributions are $h$ times $P',A'$.

For switches first give every active border the same price $e^{-(k+1)tm}$. Summing over these borders gives the fields

$$G+d_0D+d_1E,\qquad
\begin{cases}D&k\text{ even},\\E&k\text{ odd},\end{cases}
\qquad G+\bar D+\bar E-cgU$$

for $P',A',E'$ respectively. Use $g\le h-1$ on the last negative term. For $G',D'$ multiply the first two answers by $h-1$. All coefficients applied to signed lower bounds in these rules are nonnegative.

## 4. The extra switch price

For a positive active border the remaining price is

$$e^{-(k+1)tm}(e^{ktb}-1).$$

Only negative contributions need be charged to the lower bounds. The negative parts of $P',A',E'$ are bounded, in order, by

$$L_\eta+(k-1/2)U,\qquad U,\qquad L_\eta+(2-\eta/2)U.$$

These follow on writing $\sigma=(\sigma-1/2)+1/2$. Multiply by $h-1$ for the $G',D'$ estimates as before.

For $x\ge0$, $\beta\ge0$,

$$1-e^{-x}\le C(\beta)e^{\beta x},\qquad
 C(\beta)=\frac{1}{1+\beta}\left(\frac{\beta}{1+\beta}\right)^\beta,\quad C(0)=1.$$

Maximizing $(1-e^{-x})e^{-\beta x}$ gives this inequality. Thus for a mark assigned to $\omega$ one can use $C(\beta)e^{-\lambda tm}$ whenever $\lambda\le k+1-k\omega(1+\beta)$. [Transitions.hpp](Transitions.hpp) tries several grid dilations $\lambda\ge1.24$ and uses a lower approximation to $(k+1-k\omega-\lambda)/(k\omega)$ for $\beta$. Each gives a valid upper bound, so the minimum is also valid. The zero border has no extra price.

## 5. Counts, losses and mark propagation

For each extension carry $U$ unchanged and bound $L'_\eta$ by $L_\eta+kU$. For a single fresh gap the improved average is $L_\eta+(1/4+\delta)U$. Indeed the two equally likely steps $\pm1$ increase the mean positive part of a half-integer by at most $1/4$, and changing the mean of the steps by $\delta$ changes the result by at most $\delta$. The upper bins below are independent of $x$, as needed to use this average. Round each displayed mark ratio up to an available bin.

* For a fresh run use the total fields at $(k+1)t$ with factor $f(kt)$. An old positive proper mark assigned to $\omega$ contributes both a proper and an active mark at most $\omega/(k+1)$. The $k$ new proper marks have ratios bounded by $(i+1)/(k+1)$, $0\le i<k$. For the special proper total from long runs use $\omega=1$.
* For a switch chosen by an active mark at $\omega$, put $v=1-\omega$, so $p/m\ge v$. Apply the actual upper price at dilation $1+kv$ to that mark. For a possible zero choice use $v=1$ on the unmarked total, at most once per list. These operations give the unmarked fields for the new lists, and the $k$ new proper marks at ratios at most $(1+iv)/(1+kv)$, $0\le i<k$.
* For the inherited marks at switches use (4) in [Tail.md](Tail.md). Take $y=e/24$ for $0\le e<24$, $v=1/(2-y)$, at price dilation $1+kv$ with multiplicity $(h-1)/24$. An old positive proper mark at $\omega$ gives a new proper mark at most $\omega/(1+kv)$ and a possible active mark at most $\min(\omega/(1+kv),1/(k+1))$. Indeed for it to be active its length must be below the new first gap $p$, and $p\le m$. It is safe to include the removed mark as an additional upper bound.

For the last rule one can construct the allocations explicitly. For the $j$th eligible gap assign its inherited marks to the interval $[(j-1)/(h-1),j/(h-1)]$ with constant density $h-1$. Split that interval at the multiples of $1/24$. Each occupied part has $v$ bounded by the actual $p/m$, using the left endpoint of the larger grid interval. Filling unused portions and extending up to 1 only increases the majorant on each receiving bin. This argument avoids any assumption about the distribution of old labels conditional on the chosen gap. The exceptions in the special proper total are handled below.

## 6. First crossings

[Initial.cpp](Initial.cpp) generates every legal list up to length $M$ by the gap rule. It tracks the signs by adding the sign of each new full length. For each $m,h$ it records the count, sum and sum of squares of $\sigma$. For every allowed $p\le m$ with $m+p>M$ it also records these three statistics at $m,p,h$ **before** crossing. For $h<50$ it records the mark histograms with $U,2L_+,2L_-$, both on the initial lists and on the results of single prefix-copy crossings whose new height is below 50. No height truncation is used for the three statistics. The counters have an explicit visit bound.

For now take $1\le k\le8$ copies from the crossing onward. The following calculations determine the initial values of the same fields as above. Use the new height $h+k$ directly.

**Fresh crossing.** For an initial list of length $m$ the permitted range is $p=m+x$, $x\ge x_0=\max(1,M+1-2m)$. Use a base length $n_0=m+k(m+x_0)$, factor $1+f(kt)$, and mean $(-1)^{x_0}\delta$ for $w$. The formulas of Section 1 still apply, including for the empty list, where $\sigma=a=1$, $h=g'=V'=0$. For positive proper marks of the old list the new ratio is bounded by $\omega m/n_0$, and for the new proper marks by $(m+i(m+x_0))/n_0$. Omit the zero mark. At heights at least 50 assign all old positive proper marks to $\omega=1$ before scaling.

**Crossing by a prefix.** The gap $p$ is fixed. Here $n=m+kp$ and $w=(-1)^{m+p}$. Put $r=\lfloor m/p\rfloor$. The new first gap may continue the old first run. In all cases

$$g'=h-r,\qquad
V'=\sigma-(1+\lfloor r/2\rfloor)a-\lceil r/2\rceil w.$$

Indeed the excluded old lengths are $m,m-p,\ldots,m-rp$. Use the exact output histograms for $k=1$ and $h+1<50$. Otherwise each old positive proper mark has ratio at most $m/n$. There are at most $g'$ positive active marks, each of ratio at most $p/n$. Add the $k$ new proper marks at their exact ratios.

When a histogram for $L_\eta$ is unavailable the three statistics suffice for an upper bound. With $C$ lists and $Y=2(\sigma+d)-1$, where $d$ is a fixed increment, use

$$\sum L_\eta(\sigma+d)\le
 \tfrac14\left(\left\lceil\sqrt{C\sum Y^2}\right\rceil-\eta\sum Y\right).$$

This follows by Cauchy–Schwarz. The integer square root ceiling is checked by squaring. For the high fresh inputs use $d=0$ before adding the possible increase in Section 5.

### Combining the finite prices

For a fixed $n$ the function $e^{-nt}/R(t)$ has concave logarithm, so its minimum on a cell occurs at an endpoint. Its maximum is at most $1.001$ times the larger endpoint value. In fact

$$t^2(\log R)''(t)=\sum_{u=2^jt,\ j\ge0}\frac{u^2e^{-u}}{(1-e^{-u})^2}\le80$$

for $t\ge2^{-76}$. At most 79 terms have $u\le4$, each at most one by the hyperbolic sine bound. The rest sum to less than one by doubling from 4. Linear interpolation of the logarithm differs from it by at most $80/(8\cdot128^2)$ since the relative cell width is below $1/128$.

[Seeds.hpp](Seeds.hpp) keeps the sums with a common $n$ together for orders through 28. For higher orders it drops negative contributions to the **upper** signed sums before grouping with rounded-down lengths. The alternating coefficient of a fresh crossing, which is multiplied by $\delta$, has its own signed accumulator. Outside the middle range of arguments $[2^{-14},1/4]$ the calculation also uses a coarser bound. It drops favorable contributions before combining distinct prices, uses $n\ge M+1$ for all actual lengths, and replaces $1+f(kt)$ by $1+f(t)$. The extra $L_\eta$ allowance for a single fresh gap can be included on all fresh contributions in this bound. The already rounded lengths used for high orders do not alter the lower bound on the actual lengths.

## 7. Runs of at least nine copies

[LongRuns.hpp](LongRuns.hpp) handles both kinds of long run with the same final estimate. Use $h',g'$ for the output, $d=h'-1$, and store upper bounds on the binomial moments of the count and of $g'$. From each series we can also compute upper moments after multiplying by $d$ or $d^2$ using Section 2 twice.

* Bound the negative parts in the five signed fields by $d+2,g'(d+2),1,g',g'$. Bound the losses by $d+1.5$. In the special initial case $p=1$ the list consists entirely of ones. Then $\sigma$ is zero or one, $g'=0$, both losses are $1/2$, and only the field for $a'$ needs an allowance in the signed sums.
* There are at most $g'$ positive active marks at ratio at most $1/9$, since these marks have length below $p$. The special proper total counts all $d$ positive proper marks with their losses. A second special total weights these by $g'$ as well. On a later switch the possible gap is at least $8/9$ of the current length. Use this latter total with $v=8/9$ for the inherited marks, as in Section 5 with $\omega=1$ but without the rank factor. The total already pays for all choices. After either type of extension these marks are in the ordinary bins for the extension of length at most eight. A subsequent long run only needs the unmarked fields as input.

Here are the two constructions of the output moments.

**Long initial runs.** Use the initial tables at $k=9$, rounding the base length and $p$ down for an upper price. For fresh crossings use the minimum gap and $1+f(9t)$ as in Section 6. The count $g'=h-\lfloor m/p\rfloor$ is computed before any rounding and is unchanged by further copies. If the cost per extra copy is bounded by $e^{-s}$, summing any number of them multiplies the binomial generating polynomial by

$$\sum_{l\ge0}e^{-sl}(1+z)^l=\frac{1+f(s)}{1-f(s)z}.$$

This is a forward recurrence on coefficients. We may replace $f(s)$ by $1/s$.

**Later long runs.** Group consecutive $k$ values from 9 onward. Use the lower end for the price dilation ($1+k$ or $1+k/2$) and the upper end for the height increment, multiplying by the group size. For a fresh run include $1/(kt)$ for the geometric multiplier, and use $g'=h$. For switches use $h-1$ choices and $g'=h-1$. Before shifting the height these require only the unmarked moments multiplied by $1,h,h-1$ or $(h-1)^2$. Once the rounded dilation lands entirely above 2, use the unnormalized composition bound from Section 2 at the first $k$ of that group. Include all further copies by the geometric rule with $s=t(M+1)/2$, since each gap has size at least $(M+1)/2$. No length or height tail is discarded.

## 8. Reading the certificate

The main loop in [Finite.cpp](Finite.cpp) adds the contributions, then includes the lists of length at most $M$ for the reported bounds. For the latter lists, $e^{-tm}$ at the smaller endpoint and an upper bound on $1/R(t)$ suffice. Their second moment with shift 32 also bounds either absolute signed contribution. For the longer lists, expanding $(h+32)^d$ into the binomial basis gives $U_d$ by the height rule of Section 2. Only the sign bounds in the last octave are used. Coarse bounds elsewhere can be very loose.

The calculations of this note and [Tail.md](Tail.md) use directed arithmetic. [Rounding.hpp](Rounding.hpp) sets upward rounding and performs lower operations by negation. All signed terms have upper bounds, with a lower coefficient used for multiplication by a negative upper bound. The grid powers, exponential functions, logarithms and other transcendental bounds use MPFR at 96-bit precision and are rounded outwards again when converted to the working format. For the product defining $R$, once the next argument is at least 64 the remaining product is between 1 and $1+2^{-58}$ by the geometric series bound. Subsequent grid values can also be obtained from the recurrence for $R$.

The implementation assumes the IEEE arithmetic and compiler options in [the reproduction instructions](README.md). Assertions check the rounding mode, prohibit overflow and invalid floating operations, guard array and moment ranges, and test the required inequalities on the internal values. The printed decimal bounds are for orientation. The verification depends on the mathematics in these notes, the code and the arithmetic implementation. It has not been ported to the Lean kernel.
