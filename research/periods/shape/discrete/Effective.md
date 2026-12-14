# An explicit range for Rowland's inequality

This is a proposed computer-assisted argument, separate from the [formal proofs](../README.md) of the gap rule, progressions and initial steps. Write $A(n)$ for the count of period sets of binary words, with $A(0)=1$, and put
$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13).$$

**Claim.** $G_A(k)>0$ for every integer $k\ge2^{768}$.

The original index is $n=k-13$. This leaves a large gap after the [direct calculation](../../compact/README.md). The bound here is chosen for ease of checking. The argument replaces the asymptotic estimates in [the earlier treatment of the differences](../Asymptotics.md) by explicit inequalities. In particular it uses the lower bound for *cumulative* signs. A pointwise sign assertion by itself would not settle the moving cutoffs used below.

## 1. Quantitative estimates for lists with marks

The length $m$ of a gap list is its total. Its height $h$ is its number of entries. We allow the empty prefix of sum zero. A mark can specify a prefix sum or, equivalently, the complementary border length. Use $T(x)=\sum_{0\le m\le x} A(m)$ with the convention that bounds in such sums round down. Let $\Phi$ be as in [the cumulative proof](Finite.md), so $\Phi'(x)=\Phi(x/2)$. Use $R$ from [the fourth moment estimate](Fourth.md).

In this section $s\ge 2^{512}$, $1\le r\le\log_2 s$, $t=r/s$, and $1\le b\le48$. Define
$$E(b)=10^{19} t^{-0.01} e^r R(bt).$$
For $1\le w\le s$,
$$\sum_{|L|\le s/(bw)}(h(L)+6)^4\le E(b)w^{-8}.\tag{1}$$

Indeed if $u=bwt\le1$, multiply each term by $e^{r-u|L|}\ge1$ and use the [fourth moment bound](Fourth.md). The logarithm of $R$ is convex in the log of its argument, and $R(bwt)/R(bt)\le w^{-8}$ by the chord up to 1. For example $R(1)<10$ and $R(bt)\ge 2^{-276}(bt)^{-24}$ by the first 24 factors, giving a slope below $-8$. If $u>1$, we have $|L|<r$, so the sum is at most $2^{r+1}(r+6)^4\le 2s^5$ by counting compositions. The same lower bound gives $R(bt)\ge s^{14}$ since $bt\le48(\log_2 s)/s$. This proves (1). The price $E(b)$ is nonincreasing on the stated range of $b$.

We will use a fixed-length estimate that also covers lengths determined by marks. Let $c\ge1$, $D\in\{1,\ldots,8\}$, and $p\in\{0,1,2\}$. Count nonempty lists of length $m\le s/c$, of [step](../README.md) at least $D$, with up to $p$ specified prefix positions of sums $u_i$. More precisely, fix the number of slots, allowing zero sums and repetitions, and impose one equation
$$a m+\sum_i b_i u_i=l,\qquad a>0,\quad b_i\ge0.\tag{2}$$
For $p\ge1$ use only $D\le2$. Provided $c(D+1)\le48$, an upper bound for this count is
$$C_D E(c(D+1)),\qquad
C_D=\begin{cases}500&D\le2,\\10^6&D\ge3.\end{cases}\tag{3}$$

To see this, use the switch argument of [the proper-border estimate](ProperTail.md), this time stopping at $J=5-p$ switches or just after removing a fresh run. Let $j\le J$ count the switches, $k_i$ their sizes in order of restoration. If $j<J$ also restore a fresh run of size $k_0\ge1$ before the switches. For $j<J$ put
$$z=\frac{k_0+1}2\prod_{i=1}^j(1+(k_i-1)/6),\qquad
\lambda_j=2,3,5,8,13\quad(j=0,1,2,3,4\ \text{respectively}).$$
For $j=J$ omit the fresh factor and use $\lambda_J=4,6.5,10.5$ for $J=3,4,5$ respectively. The matrix estimate there gives a residual length at most $s/(c\lambda_j z)$, with $1\le z\le s$. Also the [progression formula](Proper.md) bounds the residual length by $s/(c(D+1))$ when a fresh run has been reached. At $j=J$ the latter bound follows directly from $\lambda_J\ge D+1$.

Let $h$ be the residual height and $K$ the sum of the run sizes. Each switch can be specified by a prefix position. In the fresh case, once those positions and the marked positions for (2) are fixed, the fresh excess is determined if it exists. All prefix sums are nondecreasing in that excess and the total increases strictly. With $J$ switches and no fresh run, omit the last switch position in the order of restoration. That gap is determined for the same reason by (2). The number of position slots is at most $p+J-1=4$. Each has at most $h+K+1\le(h+6)z$ choices by expanding the factors of $z$ and using at most five runs.

Now apply (1) with $b=c(D+1)$ and $w=\max(1,\lambda_j z/(D+1))$. The cost factor summed over all sizes for this $j$, after removing $E(b)$, is bounded by
$$\sum z^4 w^{-8}\le\max(1,(D+1)/\lambda_j)^8\sum z^{-4}.$$
Each switched factor in the last sum costs at most $1+6/3=3$ by integration. The fresh factor, when present, costs at most $1+2/3=5/3$. Summing for $0\le j\le J$ gives less than 500 at $D\le2$ and less than $10^6$ at $D\le8$ with $p=0$. This proves (3). In particular we can bound a sum with a factor $(h+1)^p$ at one fixed length by assigning $p$ positions with zero coefficients in (2).

## 2. Prices at the scale of the question

For the remainder set $k\ge2^{768}$, $L=\log_2 k$ and take $s=k$ except when a different scale is stated explicitly. Let $r$ be the smallest positive integer with $r2^r\ge k/8$, $t=r/k$. Write $E=E(9)$, $F=\Phi(k/8)$. By the proof of (4) of [the cumulative continuation](Tail.md),
$$e^r R(8t)\le6\sqrt r\,F.$$
Use the recurrence $R(2x)=(e^x-1)R(x)$ and log-scale convexity for intermediate arguments. In particular $R(9t)/R(8t)\le1.001(8t)^{0.169}$ since $\log_2(9/8)>0.169$. Consequently
$$E/F\le 2\cdot10^{20}\sqrt L\,(L/k)^{0.159},\qquad
 k E(18)\le18rE,\qquad k^2 E(48)\le648 r^2 E.\tag{4}$$
For the last two comparisons use $e^x-1\le2x$ at $9t,18t$, and $E(48)\le E(36)$.

Here are useful consequences.

* Fixed lengths up to $k/6$ cost at most $500 E(12)\le500 E$ for $A(m)$ by (3) at $D=1$. For the empty list simply use $1\le E$.
* At a positive length through $k/3$ the forced lists, those with step at least two, cost at most $500E$ by (3) at $D=2$. This also works with a factor $(h+1)^2$. Thus $|\Delta A(m)|\le2000E$ for $1\le m\le k/3$. The free part of $A(m)$ is $T((m-1)/2)$, so changes by at most one count at a length through $k/6$. Include a cost of one at length zero.
* The cumulative forced count through $k/c$ with weight $(h+1)^p$ for $p\le2$ is at most $500 k E(3c)$ for $c=6,8,16$. This just sums (3) at each positive length.

For clarity, alternating or other residue differences on an interval can be bounded without monotonicity of $A$. A difference of indicators of two residue classes modulo the same number has sums on *any* integer interval of absolute value at most one. Multiplying by a nonnegative nondecreasing function costs at most its final value by summation by parts. Thus for a sum with $A(m)$ on an interval in $[0,M]$ the bound is
$$1+T(M/2)+\sum_{0<m\le M,\ \text{forced lists}}1.\tag{5}$$
The last sum counts forced lists with lengths in this range. Apply the monotone estimate to the free count, sum the forced counts absolutely and allow the empty list. A further nonnegative nonincreasing multiplier of maximum $W$ costs a factor of at most $W$ in (5) by a second summation by parts.

## 3. The moving signed cutoff

Write $\epsilon_v=(-1)^v$ and let $B_M$ be the set of border lengths of a list $M$, including zero and its full length $m$. Put
$$Q(x)=\sum_M\sum_{v\in B_M}\epsilon_v \mathbf1_{8m-v\le x},\qquad
C_+(y)=\sum_{m\le y}\sum_{|M|=m}\sum_{v\in B_M}\epsilon_v,$$
and $C_-(y)=T(y)-C_+(y)$. We need, for $x=k-6,k-10,k-14$,
$$|Q(x)-C_+(x/8)|\le1000E+10^{28} L^3 k^{-0.22} F.\tag{6}$$
The difference uses only $x/8<m\le x/7$, $v\ge8m-x$. Separate at $Y=k^{3/4}$.

For $v<Y$ there are at most $2Y$ possible lengths, all at most $k/(31/4)$. Apply (3) with $D=1$ and one mark. The result is at most $1000Y E(15.5)\le 1000E$, since $E(15.5)/E\le 10t^{0.78}$ by $\log_2(31/18)>0.78$, and $10Yt^{0.78}<1$.

For the rest we first give two local estimates, with
$$\delta=10^{24}\sqrt L\,(L/Y)^{0.57}.$$
For integers $Y\le u\le k$ we have
$$\sum_{|M|=u,\ M\ \mathrm{forced}}(h(M)+1)\le \delta A(u),\qquad
T(u/2)\le \delta T(u).\tag{7}$$

Indeed the [cumulative bound](Tail.md) gives $T(v)\ge\Phi(v+2)$ for integers $v\ge2^{60}$ by adding the two sides. In particular $A(u)\ge T((u-1)/2)\ge \Phi(u/2)$. Apply (3) with $s=u,c=1,D=2$, and $r$ minimal for $r2^r\ge u/2$. Now $e^r R(2t)\le6\sqrt r\,\Phi(u/2)$ and $R(3t)/R(2t)\le 2t^{0.58}$, with $t=r/u\le L/Y$. This proves the first inequality. For the second take $s=u$, $r$ minimal for $r2^r\ge u$ and use (1) at $b=2,w=1$ with $R(2t)/R(t)\le2t$. It follows also that on any interval $[i,u]$ with $Y\le i\le u\le k$,
$$\left|\sum_{v=i}^u\epsilon_v A(v)\right|\le 2\delta T(u).$$
Apply alternation to the free part and the first inequality of (7) to the forced part.

For a marked list with $v\ge Y$, remove free first gaps down to the marked suffix or the first forced list, whichever comes first.

* If stopped by a forced list of length $u>v$, keep the earlier lengths and $u$ fixed. Sum absolutely over the forced lists and their marks. By (7) this costs at most $\delta A(u)$, so we may count all length-$u$ lists without a mark with the multiplier $\delta$. Every earlier free gap is recovered uniquely.
* If the mark is reached by at least one free removal, fix the earlier lengths through its parent of length $a$. The allowable $v$ form an interval with endpoint $u=\lfloor(a-1)/2\rfloor$, taking account of $Y$ and $8m-x$ as lower limits. The signed sum over the terminal choices costs at most $2\delta T(u)$, counting all terminal lists that could follow this parent. For the full mark $v=m$ use the same interval estimate directly with upper endpoint $\lfloor x/7\rfloor$.

At each depth and for each case the enlarged unmarked family is counted at most once, since the successive suffix lengths are determined by its list of gaps. There are at most $L+1$ depths because the length more than halves. Thus a bound is $8L\delta T(k/7)$. The [earlier estimate](../sign/Tail.md) gives $Z(t)/R(t)\le9$ throughout $0<t\le1$, using the finite bound 8 and the summable errors below $t_*$. Interpolating between $4t$ and $8t$ gives $R(7t)/R(8t)\le (4t)^{-\log_2(8/7)}\le t^{-0.2}$. Hence
$$T(k/7)\le9e^r R(7t)\le54\sqrt L\, k^{0.2}F.$$
Substitution proves (6).

## 4. Two leading steps

Use $T_d(n)$ for the step-$d$ term in $A(n)$, with starts $B_d(n)$ as in [the progression decomposition](../README.md). Thus $T_d(n)-T_d(n-d)=B_d(n)$. A tail of length $m$ above which the first free gap is $P$ contributes at lengths
$$dP+m+\sum c_i u_i,\qquad P=m+1,m+2,\ldots,\tag{8}$$
where the $u_i$ are prefix sums, and $c_i\ge0$ are fixed by the copying instructions. Recall $T_1(n)=T((n-1)/2)$.

For even $k$ the step-one contribution to $G_A(k)$ is zero. For odd $k$ put $a=(k-1)/2$. Then $G_{T_1}(k)=A(a)-A(a-6)$. The step-two and step-three parts in this latter difference are nonnegative by the start formula. All steps at least four at $a-6$ together cost at most $10^6 E(10)$ by (3). The step-one difference is three values of $A$, each bounded below by its free part. With $x_i=k-6-4i$, this gives
$$G_{T_1}(k)\ge\sum_{i=0}^2 T(x_i/8)-10^6 E\quad(k\text{ odd}).\tag{9}$$
Indeed the three arguments of $A$ are $\lfloor(k-3-4i)/4\rfloor$, and $\lfloor(k-7-4i)/8\rfloor=\lfloor x_i/8\rfloor$ for odd $k$.

A step-two start is $4m+2-v$ for a tail of length $m$ with mark $v$. Each start contributes with alternating sign to the first difference. Hence
$$G_{T_2}(k)=\epsilon_k\sum_{M}\sum_{v\in B_M}\epsilon_v
     \mathbf1_{k-11\le4m+2-v\le k}.$$

For $v=m$ four consecutive lengths occur, cancelling in pairs up to $4000E$ by the estimate on $\Delta A$. For $v<m$ and a forced tail, $4m-v=3m+(m-v)$ gives an equation of type (2). Sum (3) for $c=3,D=2,p=1$ at the twelve lengths to get at most $6000E$.

Finally suppose $v<m$ and the tail starts with a free gap, leaving length $b$ with the same border mark. The possible $m$ are $2b+1+y$ with $y\ge0$. The twelve-term window on $8b+6-v+4y$ counts precisely the first three terms of that progression up to $k$, by subtracting the count up to $k-12$. Thus
$$\left|G_{T_2}(k)-\epsilon_k\sum_{i=0}^2 Q(x_i)\right|\le10^4 E.\tag{10}$$

Combining (6), (9) and (10), the main lower bound is $\sum_i C_+(x_i/8)$ for even $k$ and $\sum_i C_-(x_i/8)$ for odd $k$. Either sum is at least $2.5 F$. In detail the [cumulative result](Tail.md) gives a factor of $0.938$ at each $P(\lfloor x_i/8\rfloor)=\Phi(\lfloor x_i/8\rfloor+2)$. These arguments of $\Phi$ are at least $k/8-1$. For the unit shift use $\Phi'(v)=\Phi(v/2)$, giving
$$\Phi(k/8)-\Phi(k/8-1)\le \Phi(k/16)\le E(16)\le E.$$
For the middle inequality use a direct estimate. For $y=k/16$ and $t'=16t$, each summand of $\Phi(y)$ of order $j$ is at most $e^{t'y}(t')^{-j}2^{-j(j-1)/2}$. The product $R(t')$ dominates each such factor after $e^{t'y}$ is removed. The whole series is bounded by five times its largest term, since successive ratios decrease by at least a factor of two. This is within the multiplier in $E(16)$. By (4), $3\cdot0.938(F-E)>2.5F$.

## 5. The other steps

We record explicit error estimates for the remaining contributions to $G_A(k)$.

**Steps dividing twelve.** At $d=3,4,6$ use
$$G_{T_d}(k)=\sum_{i=0}^{12/d-1}(B_d(k-id)-B_d(k-id-1)).$$
At step three the starts have length $4m+3+2u$ for a prefix sum $u$ of the tail. For $u=0$ each of the two sums visits the required residue once. The two arguments of $A$ differ by at most three and are at most $k/4$, costing at most $6000E$. For $u>0$ a free tail has $u>m/2$ and $m\le k/5$. Use (3) with $D=1,c=5$ there and $D=2,c=4$ on forced tails. The four negative starts cost at most $4000 E$.

At steps four and six, each start is (8) at $P=m+1$. The [projection argument](Proper.md) gives at most $2^{d-2}\le16$ patterns of coefficients before $P$ by counting compositions of $d-1$. Each has at most two free positions on the coefficient list. The choices in these positions are specified by at most two prefix sums of the tail, including zero. All other decisions are determined by the coefficients. For a fixed pattern (8) is therefore an equation of type (2), with $c=d+1,D=1$. At these large lengths the empty tail cannot give a start. The five negative terms together cost at most $5\cdot16\cdot500 E$. Altogether the cost for these three steps is at most $50000 E$.

**Repeated free gaps.** At $d=5,7$ separate the lists starting with $d$ equal copies of $P$. They give
$$J_d(l)=\sum_{m\le(l-d)/(d+1),\ m\equiv l\bmod d} A(m).$$
At two adjacent arguments through $k$, the cutoff moves by at most one. Use (5) on the common interval with $M=k/6$ and the fixed-length bound on an extra term. Thus $|\Delta J_d(l)|\le 1+ E(12)+500kE(18)+500E\le10^4 r E$. There are four such differences in the two $G$ terms.

**The remaining step-seven terms.** For reference the possible lengths beyond the repeated case are
$$7P+m+6u\quad(u>0),\qquad 7P+m+4u+2v\quad(u\ne v),$$
where $u,v$ are prefix sums including zero. To see this, start with coefficient one for $P$. From step two the front is $P+u$ over $P$. Repeating it reaches three, and reaching four from three requires one more repeat, since copying two equal gaps is forbidden. The other route to four copies a prefix through $P$ at step two and gives front $2P+u+v$ with $v\ne u$. To reach five one must again repeat a gap of coefficient one, since a step-three list has two equal first gaps and the other step-four pattern has first coefficient two. To reach seven from a smaller step, the last increase can start only at four, five or six. From four the only increase by three is copying the first two gaps of the second pattern. From five an increase by two would be a forbidden multiple. From six an increase by one requires a front of coefficient one, which means there was no switch after step two. This proves the classification and also the step-five formula used below.

For each nonrepeated step-seven pattern the last part after $7P+m$ is at least twice a positive prefix. On free tails this gives $m\le k/9$. At any fixed length each choice of tail and marks determines $P$. Use (1) on the free tails and the cumulative forced count through $k/8$ on the others. Each of the two negative evaluations costs at most $2(E+500kE(24))\le 2\cdot10^4rE$.

**The remaining step-five terms.** Here the length has the form $5P+m+4u$ for a positive prefix $u$. The forced tails cost at most $500k E(18)$ at each evaluation. On a free tail write $m=Q+b$, $u=Q+v$ with $Q=b+1+y$ and $v$ a prefix sum of the list of length $b$. Taking $P=m+1+x$ gives the equation
$$l=15+5x+10y+16b+4v,\qquad x,y\ge0.$$

If $v>0$ and the length-$b$ list starts with a free gap, $b\le k/18$. If that list is forced, $b\le k/16$. At most $2k$ choices of $x,y$ are possible for each list and mark, giving an upper bound
$$2k(E(18)+500kE(48))\le 7\cdot10^5 r^2 E$$
per evaluation. For $v=0$ use
$$\sum_{b\equiv l\bmod 5} A(b)\max(0,1+\lfloor(l-15-16b)/10\rfloor).$$
On differencing, changing the multiplier costs at most $T(k/16)\le E$. Apply (5) to the difference of residues with the common nonincreasing multiplier of maximum at most $2k$. Thus each difference costs at most
$$E+2k(1+E(32)+500k E(48))\le 7\cdot10^5 r^2 E.$$
Here $1+E(32)\le 2E(18)$. The two negative evaluations of each nonnegative family and the two residue differences together cost less than $3\cdot10^6 r^2 E$ including the forced tails.

**All steps at least eight.** Apply (3) with $c=1,D=8,p=0$ at each of the two negative evaluations. This costs at most $2\cdot10^6 E$.

## 6. Conclusion

Adding the displayed upper costs, including those for steps one and two, gives
$$G_A(k)\ge 2.5 F-10^8 r^2 E-3\cdot10^{28}L^3 k^{-0.22}F.$$
By (4) and $r\le L$, the total subtracted divided by $F$ is at most
$$2\cdot10^{28} L^{2.659}2^{-0.159 L}+3\cdot10^{28}L^3 2^{-0.22L}<0.2.$$
Both terms decrease for $L\ge768$ and the comparison at 768 only uses rational powers. This proves the claim in both parity classes.
