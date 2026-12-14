# Displacing a signed cutoff

Use the notation of [the counting estimates](Counts.md), and put $\epsilon_v=(-1)^v$. We need a bound on a signed sum over a short interval whose width depends on a marked border. For $q=4\cdot2^i$ define
$$E_q(t)=\sum_{L,v\in B_L}\epsilon_v\,\mathbf1_{m-v/q\le t<m},
\qquad
W_q(n)=\sup_{t\le n}|E_q(t)|.$$
Here $m$ is the length of the list $L$. Arguments $t$ are real. We use the result at $q=8$ in the main term and at $q=4$ for a first difference. [Movement.hpp](Movement.hpp) evaluates the following bounds.

Throughout, take an integer endpoint $n$ and write
$$M=\lfloor nq/(q-1)\rfloor,\qquad w=n/(q-1).$$
Every contributing list has $m\le M$ and $m\in(t,t+w]$. Also $v>0$. All restrictions below can be rounded down on integer lengths.

## 1. Two auxiliary moments

In addition to the powers $1,h,h^2$, keep sums of $V=\sum_{v\in B_L}v$ and $hV$ for all and for forced lists. The cumulative $V$ sums through 4,096 are computed directly from [single-mark counts](../../compact/README.md). At length $m$ the free part of the count with a proper border $v$ is the sum of the earlier counts with that border over lengths $b<m/2$. For the full border use the free part of the count at zero border.

For the remaining estimates, a free first gap changes $(h,V)$ to $(h+1,V+m)$. Apply the free extension of [Section 1](Counts.md) with the output length and all input sums evaluated at the right of each cell.

For any nonempty list $V/m\le(h+1)/2$, by the nonincreasing order of the gaps. We have the following additional bounds.

* For a switched front singleton of age $a$ use
  $$V/m\le \sum_{i=0}^{a-1}2/f_i+(h-a+1)/f_a.$$
  Bound the first $a$ suffixes by the singleton inequalities and the rest by the general estimate on the tail.
* After $a$ initial equal gaps the remaining length $b$ satisfies $b\le 2m/(a+2)$ if the run ends there. The leading $a$ suffixes have lengths in arithmetic progression ending one gap before $b$. Summing and adding $(h-a+1)b/2$ gives $V/m\le (a+1)/2+h/(a+2)$. Use this bound when the run size is tabulated individually.

Multiply the linear bounds by 1 or $h$, sum with the appropriate moments and multiply by the endpoint. Take the minimum with the general estimate on all forced lists.

## 2. Exact values and free lists

When $M\le4096$, sweep the scaled variable $qt$. A mark $v$ enters at $qm-v$ and leaves at $qm$, with weight $\epsilon_v$ times its multiplicity. Use the largest absolute value through $qn$. When $q\ge4096$ the groups belonging to distinct lengths do not overlap. Through any integer endpoint in the exact range their peak is then the same as for $q=4096$.

On a free list, the full mark alternates with $m$ on an interval, weighted by the nondecreasing free count. Its absolute contribution is at most $T(\lfloor M/2\rfloor)$. The proper marks come from the tail of length $b$ with $m=2b+y$, $y\ge1$. For each $y$ the sum is exactly $E_{2q}((t-y)/2)$. Hence a price for these terms is
$$\mathcal U W_{2q}(n),\qquad \mathcal U g(n)=\sum_{j=1}^n g(\lfloor j/2\rfloor).$$
The ceiling of $(n-y)/2$ is $\lfloor(n+1-y)/2\rfloor$. As always, if $t-y<0$ there are no terms. The program uses a running upper sum by cells and maintains nondecreasing bounds. It can stop at $i=35$ with the count of all marks through $M$.

## 3. Forced lists of step two

Write $b$ for the original tail length and $u$ for one of its borders. With the first free excess $y\ge1$, the length is
$$m=4b+2y-u.$$
The marks consist of $m$, $2b+y$, and every old border $v$. The following prices concern the whole sum over $b,u,y$.

**The middle mark.** Its sign alternates with $y$ on an interval. The cutoff implies $(3-2/q)b\le n$. Charge the sum of $H=h+1$ on tails through $nq/(3q-2)$.

**The full mark.** Write $S$ for the number of possible proper choices $u<b$. An upper bound is the smaller of the cumulative height at $M/3$ and the sum of the cumulative height at $2M/7$ and the forced height at $M/3$. Indeed for free tails a proper border is at most $b/2$. Allow all choices through these endpoints regardless of $y$.

The count of $y$ with $m\in(t,tq/(q-1)]$ is at most $1+w/2$. Use this for $S$, and also for $u=b$ on forced and empty tails. For $u=b$ on free tails one has $m=3b+2y$. At fixed $y$ sum the alternating signs in $b$ over an interval against the nondecreasing free count. This costs at most the free count at $\lfloor(M-2y)/3\rfloor$ when positive. Each argument occurs at most twice, so the total costs at most $2T(M/3)$.

For a second estimate replace the count of $y$ by half the length of
$$(t,tq/(q-1)]\cap[4b-u,\infty),$$
at cost at most one for each pair, hence at most $T(M/3)+S$. The sign is $\epsilon_u$. At integration coordinate $X$ the resulting signed sum is
$$\sum_{4b-u\le X}\epsilon_u=C_+(X/4)+E_4(X/4),$$
with multiplicities of all tails and marks. The [two cumulative signs](../discrete/README.md) imply $0\le C_+(z)\le T(z)$. Thus the integral costs at most
$$\tfrac{w}{2}\big(T(M/4)+W_4(\lfloor M/4\rfloor+1)\big).$$
The $W_4$ argument is smaller than the current grid point whenever this estimate is used. Take the smaller of the two full-mark prices.

**Old marks.** For fixed $b,u,v$ there are at most $1+v/(2q)$ possible $y$. If $u=b$ use $b\le nq/(3q-1)$ and charge $H+V/(2q)$ per tail. If $u<b$, charge $hH+hV/(2q)$ with the same cutoff. For each of the last two summands also allow the estimate at $2nq/(7q-2)$ on all tails plus the original estimate on forced tails, and use the smaller. This uses $m\ge 7b/2$ when $u$ is proper on a free tail.

## 4. Higher steps

For step three the length is $m=6b+3y-2u$. The marks are $m$, $4b+2y-u$, $2b+y$ and the old borders. Two of the new marks alternate on intervals of $y$. The remaining one is at most $2m/3$ and has at most $1+2w/9\le1+w/4$ possible $y$. Thus charge $3+w/4$ per pair $(L,u)$ with tail length $b\le M/4$. For proper $u$ on a free tail one can restrict to $b\le M/5$. For the old marks repeat the calculation above using $3q$ in place of $2q$ in the cost, with cutoffs $nq/(4q-1)$ and $nq/(5q-1)$.

For all steps $d\ge D$ together, $D=3$ or $4$, use [the large-step estimates](Counts.md). Abbreviate $F_s=R^=(M,D,s)$ and $R_s=R(M,D,s)$. One estimate is $R_0+R_1$, the count of all marks. Another is
$$(1+w/D)(F_0+F_1).$$
Indeed after fixing the tail, instructions and marked position, the free excess moves $m$ by $d$, and $t<m\le t+w$.

For $D=4$ also use
$$F_0+F_1+w\left(F_0+\frac{F_0+F_1}{40}\right).$$
The first two terms pay for one excess per mark. There are at most $d$ new marks, each costing at most $w/d$ extra. On the old tail of length $b$ and height $h$ the extra cost is at most $V/(qd)\le b(h+1)/(2qd)$. Since $b\le M/(d+1)$ and $M/q\le w$, this costs at most $w(h+1)/40$, covered by the displayed price. Here the fixed-equation prices count possible instructions and positions with no multiplicity for the excess, as specified in [Section 2](Counts.md).

Take the smaller of the estimate for $D=3$ and that for step three plus $D=4$. Add step two, and also allow the bound by all forced marks through $M$. Combine with the free and inherited contributions from Section 2.
