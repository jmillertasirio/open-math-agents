# Reducing the large-index threshold

**Proposed result.** For $k\ge 2^{96}$,
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0.$$

Here $A$ counts period sets and the original index is $k-13$. This is a computer-assisted argument. It builds on Sections 4 and 5 of [the simpler bound](Effective.md) and uses the same [cumulative sign estimate](Tail.md). The differences are a more precise estimate for each number of marked positions, a new bound on the moving cutoff, and a finer split of the steps. [prices.py](prices.py) evaluates the bounds below with rational enclosures.

## 1. Common scale

Let $r$ be least with $r2^r\ge k/8$. Put
$$t=r/k,\qquad x=\log_2(1/t),\qquad F=\Phi(k/8),\qquad H=6\sqrt{x+1}.$$
Then $x\ge89$, $r\le x+1$, and $e^rR(8t)\le HF$ by [the cumulative argument](Tail.md). The first bound uses $r\le\log_2 k$, and the second follows from minimality. All costs below are divided by $F$. We use
$$B_j(b)=\frac{e^r R(bt)}{F}g_j,\qquad j=0,\ldots,4.$$
The factors $g_j$ majorize $\sum_L(h+6)^j e^{-u m}/R(u)$ simultaneously on $t\le u\le1$, with $m,h$ the length and height of a list.

* For $x\ge120$ take
  $$g_j=a_j2^{jx/400},\qquad (a_0,\ldots,a_4)=(9,300000,10^{10},4\cdot10^{14},10^{19}).$$
  Use $Z/R\le9$ from [the real bounds](../sign/Tail.md), [the fourth moment](Fourth.md), and Hölder's inequality.
* For $89\le x\le120$ take
  $$g=(9,1650,300000,123000000,5\cdot10^{10}).$$
  Use $Z/R\le9$ again, with the additional second and fourth moment check described in Section 6 below. Cauchy's inequality gives orders one and three.

On $9\le b\le96$, put $v=b/8$, $d=\lfloor\log_2 v\rfloor$. As in (3) of [the fourth moment proof](Fourth.md), interpolation between the powers of two gives
$$B_j(b)\le1.001H g_j 2^{d(d-1)/2}(v/2^d)^d v^{3-x}.\tag{1}$$
The product of the exponential corrections is at most $e^{128t}$. At the scales used here $B_j$ is decreasing in $b$. We use the recurrence of $R$ *before* (1), in particular
$$B_j(2b)\le 1.01bt B_j(b). \tag{2}$$

### Growth beyond a specified scale

For $8\le b\le 2^{0.31x+4}$ and $1\le z\le k$,
$$\frac{e^r}F\sum_L(h+6)^j e^{-bztm}\le B_j(b)z^{-16}.\tag{3}$$
In particular this dominates the cost of all such lists of length through $k/(bz)$, with the indicated power as multiplicity. To prove it, write $w=\log_2(1/(bt))\ge0.69x-4$. The first 55 factors give $\log_2 R(bt)\ge55w-1485$. At the minimum $w$ this exceeds both $16w+4$ and $64+16(x+\log_2(x+1))$ for $x\ge89$, with larger slope than either. For $bzt\le1$ use the chord from $bt$ to 1 in logarithmic coordinates, with $R(1)<10$. Above 1 the raw sum before multiplying by $e^r/F$ is less than $10^{19}$. Indeed count at most $2^m$ compositions, use $2/e<3/4$ and $(m+6)^4\le6^4\cdot24\binom{m+4}4$. Now $R(bt)>10^{19}k^{16}$ suffices.

We sometimes sum over a family with length expression $l$ and use the weight $e^{-tl}$ together with the outside factor $e^r/F$. This gives an upper bound on its normalized count subject to $l\le k$. Any restrictions on length or run sizes needed for (3) can be retained until that inequality is applied.

### Forced lists

For $0\le j\le3$ put
$$U_j(b)=B_j(1.5b)+1.25 B_{j+1}(1.5b).$$
This is an upper bound for the normalized exponential sum of **nonempty forced** lists of length $m\le k$, with multiplicity $(h+1)^j$ and expression $bm$. The uses below have $b\ge6$ and $3b\le2^{0.31x+4}$.

For a fresh run of size $l\ge2$ above a residual list of length $a$ and height $h'$, the new length is $(l+1)a+l y$ with $y\ge1$. Take $z=(l+1)/3$. In (3) use $3b$ as base, include the factor $\sum_{y\ge1}e^{-blty}\le1/(2bt)$, and use $(h'+l+1)^j\le(h'+6)^jz^j$. By (2) the net factor before summing $z^{j-16}$ is at most $1.01\cdot1.5/2$. The sum costs at most $1+3/(15-j)\le1.25$ by integration. This gives the first term. For a switch of size $l\ge1$ take $z=(l+2)/3$ and base $1.5b$, since the gap exceeds $a/2$. There are at most $h'$ choices for it. The same integral gives the second term. The argument also gives
$$U_j(2b)\le1.01\cdot1.5bt U_j(b)$$
at constant scales. For larger bases used in Section 3 only the recurrence at $1.5bt\le2^{-55}$ is needed.

## 2. A fixed-length price

Let $D(c,d,p)$ have the following meaning. Count lists of step at least $d$ with length $m\le k/c$ and $p$ prefix positions of sums $u_i$ (zero and repetitions allowed), satisfying an equation
$$a m+\sum_{i=1}^p b_i u_i=l,\qquad a>0,\quad b_i\ge0.$$
It suffices to bound this number uniformly in the equation, with $p=0,1,2$. One can add unused positions with coefficient zero.

Here is the bound used for $D$. Set $J=5-p$. Sum over $0\le j\le J$ using
$$\lambda_j=(2,3,5,8,13)_j\quad(j<J),\qquad
\lambda_J=4,6.5,10.5\quad(J=3,4,5\text{ respectively}).$$
Each summand is
$$K_j B_{p+\min(j,J-1)}(c\max(\lambda_j,d+1)),\quad
K_j=\max(1,(d+1)/\lambda_j)^8 3^j
 \begin{cases}5/3&j<J,\\1&j=J.\end{cases} \tag{4}$$
For $j=0$ replace $K_0$ by $1+(d+1)/12$. We use only the parameters displayed below. For $D^*$ omit the last term, covering just the cases reaching a fresh run before $J$ switches.

Here are details justifying (4). As in [the fixed-length estimate](Effective.md), remove $j$ switches and then a fresh run, or stop at $J$ switches. For $j>0$ take the same product $z$ of $(l_i+5)/6$ for the switched sizes, with $(l_0+1)/2$ for the fresh size when present. The residual length is at most $k/(c\lambda_j z)$, by the [matrix bound](ProperTail.md). On reaching the fresh run the step formula gives the additional restriction $k/(c(d+1))$. When the fresh run is absent we use (4) only with $\lambda_J\ge d+1$.

In the restoration order record the switch positions, omitting the last when no fresh run is reached. Once these positions and the prescribed $p$ positions are known, the equation determines the fresh excess, or the last switched gap, if it exists. The prefix sums are nondecreasing in that variable and the total is strictly increasing. Each recorded position has at most $(h+6)z$ choices over a residual list of height $h$, by expanding $z$ and using at most five runs. Apply (3) with scale $c\max(\lambda_j,d+1)$ and factor $\max(1,\lambda_j z/\max(\lambda_j,d+1))$. Bounding the decay by exponent eight leaves at most
$$\max(1,(d+1)/\lambda_j)^8 z^{-4}.$$
Sum each switched factor by $1+6/3=3$ and each fresh factor by $1+2/3=5/3$. This proves (4) for $j>0$. For $j=0$ the fresh size $l_0$ equals the step. Take $z=(l_0+1)/(d+1)$ and scale $c(d+1)$. If positions are needed then $d\le3$, so $h+l_0+1\le(h+6)z$. Use the full exponent 16 in (3) and sum for $l_0\ge d$, giving a factor at most $1+(d+1)/(15-p)$.

## 3. The moving cutoff

Use $Q(Y)$ and $C_+$ of [the simpler argument](Effective.md), where $Y=k-6,k-10,k-14$. In their difference a list of length $m$ has a border $v$ with
$$8m-v\le Y<8m,$$
and contributes $(-1)^v$. Thus $v>0$. Remove free first gaps while the residual length exceeds $v$, stopping at a forced list or the marked length, with at most $I=\lfloor0.31x\rfloor$ removals. At depth $i$ write
$$m=2^i b+X,\qquad X=\sum_{j=0}^{i-1}2^j y_j,\qquad y_j\ge1,$$
where $b$ is the residual length. Put $s=8\cdot2^i t$ and $u=s-t$.

First consider stopping at $i<I$. For each choice of excesses, the terminal case $v=b$ gives an alternating sum of $A(b)$ on an interval with upper endpoint at most $(Y-8X)t/u$. On the free part of $A$ use the nondecreasing bound $T$ at half that endpoint. Sum the forced part absolutely, together with the proper marks $v<b$ at a forced stop. This gives at most $h+1$ charges per forced list. Consequently at this depth the total cost is at most
$$\frac{e^r}F\frac{R(8t)}{R(s)}
\left[\sum_L e^{-2u|L|}
  +\sum_{\substack{L\text{ forced}\\1\le |L|\le k}}(h+1)e^{-u|L|}\right].\tag{5}$$
The ratio of $R$'s is the exact sum of $e^{-8t X}$ by its recurrence.

At $i=0$ use $B_0(14)+U_1(7)$. At $i\ge1$, use (3) and the forced estimate, then cancel $R(s)$ in (5) up to the ratio $R(1.5u)/R(s)$. With $\gamma=\log_2(1.5u/s)$ we have $0<\gamma<1$ and the ratio is at most $1.001s^\gamma$ by the single dyadic chord. We have $\gamma\ge0.49$ for $1\le i\le3$ and $\gamma\ge0.56$ thereafter. The sum at all these positive depths below $I$ therefore costs at most
$$1.001 H(g_0+g_1+1.25g_2)
 \left(3\cdot2^{0.49(6-x)}
       +\frac{2^{0.56(3-0.69x)}}{2^{0.56}-1}\right).$$

At depth $I$ use all possible marks with $v\le b$. With the other excesses fixed the interval for $y_0$ has at most $1+b/8$ integers. Bound its exponential by $e^{-8t}$, saving the factor $1-e^{-8t}\le8t$ relative to the geometric sum. Write $s'=(1-1/x)s$. Then $u-s'\ge s/(2x)$ since $8\cdot2^I\ge2x$. In particular
$$1+b/8\le \frac{x}{8s}e^{(u-s')b}.$$
Indeed after multiplying the left side by $8s e^{-(u-s')b}/x$ one gets at most $8s/x+2/e<1$. Convexity on the chord from $s/2$ to $s$ gives
$$R(s')/R(s)\le(2/s)^{-\log_2(1-1/x)}\le(2/s)^{2/x}\le4.$$
Using $h+1$ marks, the bound at $s'$ and $2^{-I}\le2\cdot2^{-0.31x}$ now gives the final cost
$$H(x+1)g_1 2^{-0.31x}.$$
There are three cutoffs, so the total cost is three times the sum of the three depth estimates.

## 4. Terms through step seven

Use the start and difference identities of [Sections 4 and 5](Effective.md). We list all the error terms and their multiplicities. Each price below bounds a count or an absolute error in units of $F$. We use $P$ for the first free gap and $m$ for the length of the list below $P$. The prefix positions of that list have sums $u,v,\ldots$. At a fixed length the positions and the list determine $P$.

**Step one.** When $k$ is odd the error in the lower estimate (9) there is at most
$$B_0(10)+8(B_2(11)+U_2(10))+D(2,5,0).$$
For step four at the smaller length $(k-1)/2-6$ the repeated pattern costs $B_0(10)$. The others have at most two positions and at least one positive prefix. On a free list that prefix exceeds $m/2$, giving scale 11. On a forced list use scale 10. There are at most four coefficient patterns by the [projection bound](Proper.md), so eight suffices. The last term covers step five upwards. For even $k$ there is no step-one cost.

**Step two.** A bound on $|\Delta A(l)|/F$ for $1\le l\le k/3$ is
$$D_0=D(6,1,0)+2\left(B_0(9)+B_1(10.5)+U_1(9)+D(3,3,0)\right).$$
The free difference uses at most one count of length through $k/6$ (the empty count is also covered). The forced part uses at most two evaluations. Its step two has length $2P+m+u$ with $u\ge0$. Use $B_0(9)$ at zero, $B_1(10.5)$ on free lists at a positive prefix, and $U_1(9)$ on forced ones. The remaining steps give the last term. The isolated empty count at $l-1=0$ is covered by either forced allowance.

Thus the four full marks in the twelve-term window cost $2D_0$ after pairing. For the proper marks at forced tails the cost is
$$12\left(2B_1(10)+2B_2(11.5)+2U_2(10)+D(3,3,1)\right).$$
Indeed the equation there is $3a+w=l$ with $a$ the forced length, $w$ a positive prefix and $l\le k$. At step two of this forced list, $a=2P+m+u$ and $w\ge P$. There are at most $h+2\le2(h+1)$ choices for $w$. The scale is 10 when $u=0$, at least $11.5$ on free lists when $u>0$, and at least 10 on forced lists when $u>0$. For step three and higher use the fixed-length estimate with one position.

The free tails with proper marks give the three moving cutoffs of Section 3. After those errors and the step-one error, the main term is $\sum_{i=0}^2 C_\eta(\lfloor(k-6-4i)/8\rfloor)$ with the sign chosen by parity. The cumulative inequality gives at least $3\cdot0.938F$ less a normalized cost of $3B_0(16)$ for the unit shifts. To see this, use $\Phi'(y)=\Phi(y/2)$ and $\Phi(k/16)\le 5 e^r R(16t)$ as in [the simpler proof](Effective.md).

**Steps three, four and six.** At three the cost is
$$3D_0+4(D(5,1,1)+D(4,2,1)).$$
The single pair of starts with zero prefix has arguments differing by at most three. For each of four negative starts with positive prefix use $4m+3+2u$ and split according to the first gap. The cost of four and six together is
$$5\left(D(5,1,0)+16(D(5.5,1,2)+D(5,2,2))\right).$$
There are five negative starts. The all-repeated pattern has no mark, while every other pattern has a positive prefix. Use the same projection and free-list gain as at step one.

**Two auxiliary sums.** Write
$$M=B_0(9)+B_1(9.5)+2U_1(9),\qquad
V=B_0(9)+1.3B_1(12)+U_1(9)+2(B_1(10.5)+U_1(9)).$$

1. On free lists of length $m$ with a positive prefix $u$, the normalized exponential sum with expression $8m+2u$ costs at most $M$. If $u$ is the first gap, use $u>m/2$ with no further choices. For deeper $u$ and a free second gap use $u>3m/4$. When the remaining list of length $b$ after the first gap is forced, write $m=2b+y$, $u=b+y+v$ with $v>0$ a prefix of that list. Drop $2v$ and sum over $y\ge1$ to obtain $U_1(18)/(10t)\le 1.37U_1(9)$ by (2). The same bound $M$ works for expression $16m+4u$ with an additional factor $1/(10t)$ outside. The first two terms cost factors at most $1.01\cdot9/10$ and $1.01\cdot9.5/10$ by (2). The third uses $U_1(36)/(20t\cdot10t)\le 1.37^2 U_1(9)$.
2. On nonempty forced lists the expression $6m$ costs at most $V$. The fresh repeated case costs $B_0(9)$ by the forced estimate. Switches with run size $l\ge2$ give $B_1(12)$ times the sum of $((l+2)/4)^{-16}$, at most $1+4/15<1.3$. For a single switch above a forced list use $U_1(9)$. For one above a free list of length $2b+y$, the switched gap is $b+y+v$ where $v>0$ is a prefix of the list of length $b$. The expression is $18b+12y+6v$. Use $v>b/2$ when the latter list is free and drop $6v$ otherwise. Summing over $y$ costs at most $(B_1(21)+U_1(18))/(12t)$. Apply (2) to get the stated bound.

**Repeated patterns at five and seven.** Use
$$4(3B_0(12)+2V).$$
There are four first differences. For the common interval of each residue difference, the monotone free part costs $B_0(12)$, the empty count at most another $B_0(12)$, and the forced part at most $V$. The possible single extra endpoint costs $B_0(12)+V$ since its length is positive and at most $k/6$.

**Other patterns at seven.** Use
$$2(2U_2(8)+2B_2(11)+3B_1(10)+M).$$
At either negative evaluation the prefix terms after $7P+m$ are $6u$ with $u>0$ or $4u+2v$ with $u\ne v$. For forced lists both patterns cost at most $2U_2(8)$ together. On free lists with two positive positions the scale is 11. With one positive position of coefficient at least four the scale is at least 10. The single positive position of coefficient two is covered by $M$.

**Other patterns at five.** Use
$$2\left(3B_1(11)+3B_2(11)+2(M+U_1(8))+B_0(16)
      +100(x+1)(B_0(16)+U_0(8))\right).$$
Here the expression is at least $6m+4u$ with $u>0$.

* On a forced list with a fresh run of size $l\ge2$ above length $b$, the expression is at least $(6l+10)b+(6l+4)y$ for excess $y\ge1$. Use $z=(6l+10)/22$ and sum over $y$ for a factor at most $1/(16t)$. On a switched run of size $l\ge1$ the expression is at least $(3l+8)b$, giving $z=(3l+8)/11$ and at most $h$ switch choices above height $h$. The prefix $u$ has at most $h+l\le(h+6)z$ choices in either case. The two sums of $z^{-15}$ each cost at most $1+11/42$. Applying (2) to $B_1(22)$ proves the first two allowances.
* On a free list the length equation is $l=15+5a+10y+16b+4v$ with $a,y\ge0$, $v$ a prefix of the remaining list of length $b$. If $v>0$, fix $y$ to determine $a$ and use $\sum_{y\ge0} e^{-t(15+10y)}\le1/(10t)$. The free remaining lists cost $M$ by the doubled expression in item 1. The forced remaining lists cost at most $U_1(16)/(10t)\le2U_1(8)$.
* For $v=0$ use the residue sum in [Section 5 of the simpler proof](Effective.md). The change of multiplier costs at most $B_0(16)$ per first difference. For the difference of residues the common multiplier is nonincreasing with maximum at most $k$. Thus the absolute cost is at most $k(2B_0(32)+U_0(16))$, counting the empty list, the free endpoint and all forced lists. Apply (2) with $kt=r$.

The outer factor of two covers two negative evaluations in the first two cases and two first differences in the third.

## 5. Larger steps

At steps 8 through 11 the profiles are as follows. The columns give counts by number of distinct positive prefix positions.

| Step | 0 | 1 | 2 | 3 | Of the single positions, coefficient one |
|---|---:|---:|---:|---:|---:|
| 8 | 1 | 7 | 12 | 6 | 1 |
| 9 | 1 | 3 | 2 | 0 | 0 |
| 10 | 1 | 9 | 8 | 0 | 1 |
| 11 | 1 | 5 | 4 | 0 | 0 |

Use the [short-profile construction](Proper.md) with a sample of up to three unit gaps. The function `profiles` in [prices.py](prices.py) generates this table, also checking that $s$ distinct positions have total coefficient at least $2^s-1$. Thus at step $d$ charge $B_0(d+1)$ when there are no positions. For each profile with $s>0$ use $U_s(d+1)$ on forced lists. For free lists add $B_s(d+c_s)$ with
$$(c_1,c_2,c_3)=(2,2.5,4.5),$$
using also $B_1(d+1.5)$ once at each even step for the exceptional coefficient one. Indeed each positive prefix on a free list exceeds half its length. These estimates are for one of the two negative evaluations.

At step at least 12, the cases reaching a fresh run after fewer than five switches cost $D^*(1,12,0)$ per evaluation. For the others give the five switched sizes in restoration order and use $z$ of Section 2.

* If $z\ge4/3$, use the bound on residual length $k/(10.5z)$ and apply (3) at 14 with factor $3z/4$. As in (4), record four positions and use exponent eight. The sum costs at most $243(4/3)^8 B_4(14)$.
* If $1<z<4/3$, one run has size two, the other four size one. For residual length $m$ put $a_{-1}=m/2,a_0=m$ and let $a_i$ be the length after restoring the first $i$ runs. Then $a_i\ge a_{i-1}+l_i\max(a_{i-1}/2,a_{i-2})$ by the switch rule. With $l_i=2$ in the first, second, third, fourth or last position this gives respectively a final factor at least $13,14,13.75,13.5,14.5$. Use $5(7/6)^4 B_4(13)$.
* It remains to consider five singletons. The same recurrence gives $a_i/m\ge1.5,2.5,4,6.5,10.5$. The first two restored switch gaps $p_1,p_2$ have at most $h$ choices each, where $h$ is the residual height. The last gap is determined by the length. At the third and fourth restoration distinguish a prefix ending among the previously restored gaps from one reaching a positive prefix of the residual list. The former has at most one choice at the third restoration and two at the fourth, since the first gap cannot be repeated in a switch. The latter has at most $h$ choices at each. If $q$ is the first residual gap, then $p_1+q>m$. Consequently when the third switch reaches the residual list we have $p_3\ge p_2+p_1+q>p_2+m$, hence $a_3\ge4.5m$. If the fourth reaches it, $p_4\ge p_3+p_2+p_1+q>p_3+p_2+m$. As $a_5\ge2a_3+p_4$ and $p_4\ge a_2$, one such reach gives a final factor at least $11.5$, two give at least 13. The total cost is at most
  $$2B_2(10.5)+3B_3(11.5)+B_4(13).$$

Double the costs of this section for the two negative evaluations.

## 6. Verification and conclusion

The additional compact calculation uses the unsigned estimates of [the interval argument](../sign/Finite.md) out to $2^{-124}$, with 128 cells per doubling. For this calculation replace 224 by 128, 77 by 125 and the maximum stored order by 240. The lookups are checked at runtime. In the interpolation estimate for $\log R$ at most 127 terms have $u\le4$, so use 128 in place of 80. The relative width is below $1/160$ and $\exp(128/(8\cdot160^2))<1.001$, keeping the interpolation factor unchanged. The calculation checks normalized moments of $h+32$ of orders two and four against $300000$ and $5\cdot10^{10}$ on the entire range $[2^{-124},1]$. The lower bounds for signed series used elsewhere are still those of the original calculation.

For prices depending on $x$, first apply (1) and then set $x=89$ or $120$ in the respective ranges of Section 1. This bounds the full ranges because each term has dependence on $x$ of the form
$$(x+1)^\alpha 2^{-\beta x},\qquad 0\le\alpha\le1.5,\qquad \beta\ge0.159.$$
Indeed $\log_2(9/8)>0.169$ and the worst exponent from a moment is $0.01$. The depth sums in Section 3 have even stronger decay. Each expression decreases for $x\ge89$. The calculator evaluates (1) by rational powers with integral exponents at these two endpoints. For the square roots and remaining real exponentials it uses the rational enclosures from [constants.py](constants.py).

The total normalized cost including the unit shifts is at most $1.028$ in the compact range and $1.413$ using the uniform bounds. The main lower bound before the costs is $3\cdot0.938=2.814$. This proves the asserted strict positivity, leaving the intermediate indices between the [exact computations](../../compact/README.md) and this range.
