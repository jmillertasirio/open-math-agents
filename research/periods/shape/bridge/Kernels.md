# Signed sums over one or more borders

Use $K_d=G_{f_d}$, with $f_d(z)=\mathbf1_{z\in d\mathbb Z_{>0}}$, and $U_{w,d}(z)=\sum_{y\ge1}K_d(z-wy)$. A price for a sum is a nonnegative upper bound on its negative part. We can upper-bound the price separately on the two parities of its argument.

We use [the window estimates](../window/Kernels.md) for (i) a short signed sum over one additional excess and (ii) reduction of a single border. This note gives the changes and the simultaneous version. The count $M(a,b,p)$ on **ordered** prefixes, including its forced-only version, is from [the window counts](../window/Counts.md). [Marked.hpp](Marked.hpp) allows the free recursion there to go to larger $a$. The recursion can stop at the raw bound at any point.

## 1. Common calculation

For a kernel $J$ with signed starting pulses repeating at period $d$, [Pulse.hpp](Pulse.hpp) computes the integers $A,B$ of [the short-sum estimate](../window/Kernels.md), so
$$-\sum_{y\ge1}J(z-wy)\le A\mathbf1_{z\ge0}+B\frac{(z)_+}{\operatorname{lcm}(d,w)}.$$
We use it also for $-K_d$. All sums are finite at any fixed argument. With remaining argument $z-am-\sum_i b_i u_i$, $z\le N$ and $u_i$ positive increasing prefixes, this costs
$$A M(a,b,0)+\frac{B}{\operatorname{lcm}(d,w)}M(a,b,1).$$
The peak loss $\pi$ of $J$ itself is read through one full period past its last starting pulse.

Consider the sum over lists $L$ of length $m$ and independent borders $v_i$ of
$$J\left(z-Cm+\sum_{i=1}^s a_i v_i\right),\qquad z\le Cn,\qquad C>r=\sum_i a_i.$$
Use integer $z$, positive weights and even $C$. For $T_s(x)=\sum_{m\le x}H^s$ summed over lists, the raw bound is $\pi T_s(X)$ with $X=\lfloor Cn/(C-r)\rfloor$. In every free extension $m=2l+y$, $y\ge1$, the case of all proper marks gives the same problem at $2C$ with argument $z-Cy$, of unchanged parity. Bound this by $\mathcal U$ of the child bound, as in [the displacement estimate](Shift.md). For an empty list allow $\pi$ unless already counted in a separate full-mark term.

### Exact inputs

When $X$ is within the corresponding base, form the histogram at $Cm-\sum_i a_i v_i$. Accumulate with stride $d$, apply the signed offsets of $J$, and take the largest loss through $Cn$ for each parity. We only need the following tables.

* One border through 4,096 from the [blocked calculation](../../compact/README.md).
* Two through 1,344 and three through 672 from [Histogram.cpp](Histogram.cpp). These are the same conditional counts $C(m,S)$ with a budget of 5,376. The row budget is at most $2^s m$ for $s$ marks. Query each nonincreasing tuple once and add every distinct permutation at the weighted sum of its entries. Repeated and endpoint marks impose their usual redundant conditions.
* For the combined fifth-step estimate below we also need two individual borders through 1,024. Use [Pairs.cpp](Pairs.cpp), the weighted variant with budget 4,096.

Once $C\ge r\,m_{\max}+64$, a larger $C$ in the same residue class modulo $\operatorname{lcm}(d,2)$ gives the same peaks at cutoff $Cn$. In fact the first pulse intervals for successive lengths are separated by a complete period on both parities. Increasing $C$ as specified translates these intervals and inserts complete periods. No interval after the $n$-th can enter, and the cutoff stays in the same position relative to that interval. All last starting offsets plus the two-parity period are below 64. This also applies to an extra kernel of the same period without a mark.

### Positive and negative profiles

[generate.py](generate.py) matches [the independent weights](../spectrum/README.md) to the positive ordered profiles through step 32, including all equalities and repetitions. To go between descriptions put $u_i=m-v_i$, group the equal positive prefixes, sum their coefficients and drop zero prefixes. Equivalently enumerate the ranks starting at zero, requiring all ranks from 1 to the largest to occur. When a designated mark must be proper, its rank must be positive.

For a profile with ordered positive prefix coefficients $b$, start with $(C-r)m+\sum b_i u_i$. At internal step $d'$ expand by the [first free gap](../range/profiles.py). This gives a list of terms $wy+am'+\sum b'_i u'_i$, where $a=C-r+w$ and $y$ is the free excess over the new tail. Price each by the short-sum estimate, counting multiplicities. For variable $C$ the coefficients are affine functions of $C$. The program recovers the slope and intercept of each $b'_i$ by centered division at $C=257$. The correction to $C$ times the length coefficient is due to the selected suffixes. Its absolute value is at most $rd'\le104$ here. The generator also checks the resulting multiset at $C=514$.

## 2. One border and a combination at steps four and five

[Kernels.cpp](Kernels.cpp) and [Single.hpp](Single.hpp) use the six rows indexed 0 to 5 in [the earlier table](../window/Kernels.md), with starting $C$ equal to $12,14,12,12,14,10$ respectively. The only change to the functions is that to the sixth row
$$\sum_{L,v\in B_L}K_5(z-Cm+4v)$$
we add
$$\sum_L U_{5,4}(z-Cm).$$
At $C=10$ the added term is exactly step four with both marks full on free lists. Its offsets are $9,13,17$ positive and their successors negative, of spacing five and peak loss one. The term is inherited together with the proper marks when peeling a free gap. In all six rows the short sum at $w=C-r$ for a free full mark has zero drift, which the program checks.

On forced lists use the raw estimate or expand internal steps two through eight at the first eight depths. For the remaining steps at least nine use the [large-step cumulative counts](Steps.md). A refined price for the marked part, before multiplying by $\pi$, is
$$R_0(X,9)+\int_0^1 R_1\left(\frac{Cn}{C-r+rt},9\right)\,dt.$$
The full mark accounts for the first term. The remaining $h$ positions admit the integral by prefix rank. Use 32 left samples. The unmarked additional kernel in row 5 can always be charged by the forced count through $n$.

### Keeping the step-two terms together in row 5

Inside the forced sum of row 5 the old marks at internal step two have $w=2C$. These are precisely the terms with that $w$ in this expansion. At step two the other marks have a positive coefficient of $y$ in their suffix length. For larger steps $d'$, equality would require $(d'-2)C=4l$ with $0\le l\le d'$. This is impossible for the chosen $C=10\cdot2^p$.

Instead of paying for these old marks and the entire forced unmarked contribution, we can pay together for both at step two, then add $R_0(n,3)$ for the remaining unmarked terms. Define
$$B(a,b;z)=\sum_{L,u}\left(U_{5,4}(z-am+bu)+\sum_v K_5(z-am+bu+4v)\right),$$
where $u,v$ are independent borders, omitting $u$ when $b=0$. Step two has length $4m+2y-u$. Thus we need $B(4C,C;z-2Cy)$ summed over positive $y$. Through $z\le Cn$ use twice the cumulative right sum of the price for $B(4C,C;\cdot)$ through normalized endpoint $\lceil n/4\rceil$. Each unit of the normalized argument accommodates two shifts.

Here are the estimates on $B(a,b;z)$ through $z\le an$.

* Write $e=\mathbf1_{b>0}$. The raw bound is $T_{1+e}(an/(a-b-4))+T_e(an/(a-b))$.
* When $an/(a-b-4)$ is within the base after flooring, use a gain from the signs as described below.
* For $b>0$ take $u=m$ on **all** lists as the single sum $B(a-b,0;z)$ through normalized endpoint $\lceil an/(a-b)\rceil$. On the remaining forced lists $u$ is proper. For the marked kernel use the forced prefix estimate with leading coefficient $a-b-4$ and tuples $(b),(b+4),(4,b),(b,4)$. For the unmarked kernel use leading coefficient $a-b$ and tuple $(b)$. Each has peak loss at most one.
* When $b=0$ allow two for the empty list. On forced lists use the forced counts through $an/(a-4)$ and $n$ for the full and unmarked terms, and the forced prefix estimate with leading coefficient $a-4$ and tuple $(4)$.
* On the remaining free lists use $\mathcal U$ of the bound at $2a,b$ for the unmarked term and proper $v$. For full $v$ the short sum at $w=a-4$ has zero drift. Charge its peak times $T_e(an/(2a-8-b))$.

The pair recursion has up to seven levels and the resulting single recursion up to three. For the finite gain, fix $m$ and (when present) $u$. Write $f[v]$ for the conditional counts with further border $v$, with zero counts outside $[0,m]$. The count for $u$ alone is $f[0]$. In the loss the pulses at $t=5-4v$ and $t+1$ have weights $f[v+3]-f[v]$ and its opposite, respectively, for $v=m,\ldots,0$. At $v=-1,-2,-3$ the weights are $f[v+3]-f[0]$ and its opposite, incorporating the unmarked term. Sum along the five progressions and retain rises of the running peak. Both offsets may be charged at $t$. [Peaks.hpp](Peaks.hpp) bins $u/m$ and $\max(v,0)/m$ upwards to sixteenths, taking zero at $m=0$. For resulting ratios $\alpha,\beta$ a rise can matter only at $an\ge(a-b\alpha-4\beta)m$. Add it at the first covering grid point.

## 3. Several independent borders

[Multiple.cpp](Multiple.cpp) applies Section 1 to the signed expansions at $d=6,7,8,9,10,11,14$. Use $J=K_d$ for positive coefficients and $J=-K_d$ for negative ones, multiplying prices by the absolute multiplicities. At step four for the odd correction use $J(z)=f_4(z)-f_4(z-6)$ and both independent marks with weights $1,2$. In each case start at $C=2d$.

It also bounds two terms at $C=16$. They are $U_{8,2}$ with weights $1,4$ and $U_{8,4}$ with weights $1,2$. In each, take the last mark full on **all** lists by the one-border calculation at $C-a_s$ with weight one and the same kernel. This covers the empty list too. In the rest of this calculation that designated mark must be proper.

* For free lists with some full marks, let $l$ be the sum of their weights. Enumerate each allowed nonempty subset and put $s'$ equal to the number of remaining marks. Use the short sum at $w=C-l$. For the peak multiply by $T_{s'}(Cn/(2C-l-r))$. For the drift the first integral of the count of such assignments suffices. Expand $H^{s'}$ in the binomial basis and apply the raw order-one price with coefficient $2C-l-r$ to each moment. This follows by bounding each old border by its list length.
* For forced lists allow the raw bound, and also the combination of ordered expansions up to an inner step and cumulative counts beyond it. Try stopping after any step through eight, seven or four for one, two or three marks respectively, at the first six recursion depths (five for the designated-mark single). Rounding the normalized endpoint up to the next group of two or eight grid cells for this price is allowed.
* For a further bound on $\sum H^s$ restricted to a cutoff, pick any weight $a_j$. The full choice uses $\sum H^{s-1}$ through $X$. For the other choices use 16 left samples of the integral of $\sum H^s$ through $Cn/(C-r+a_j t)$ for $0\le t\le1$. Indeed the $h$ nonfull choices have complementary prefix rank at least $i/h$ and $hH^{s-1}\le H^s$. Apply this on forced lists or on a large-step remainder. Ignoring a requirement that one border be proper is valid in this unsigned price.

The recursion terminates at depth 16 (12 for the additional single) or earlier with the raw or exact price. Maintain running maxima at each depth. The program also keeps separate upper estimates for the forced part and the free part with at least one full mark at steps seven and eight. They can be used in [the subset estimate](Envelope.md).
