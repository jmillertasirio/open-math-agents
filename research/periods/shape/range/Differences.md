# The difference on the intermediate intervals

**Proposed bound.** For $2^{36}\le k\le2^{96}$ one has
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0.$$

We use the [prices](Prices.md) with $K=2^l$, $N=2K$, $K\le k\le N$, $36\le l\le95$. All costs are divided by $F=\Phi(k/8)$. Use $B_0=B$, $M,U,R,R^=$, $V_j$ as defined there. In particular $M(a,b,p)$ is for a tuple $b$ of coefficients of distinct ordered positive prefixes. The $p$ integrations have already been charged except for the product of $2^i/c_i$ from [Section 1](Prices.md). Use $E=B(64,0)$ to bound one isolated choice in units of $F$. In formulas about prefixes write $()$ for an empty tuple and $(c)$ for the one-element tuple. The code implementing these estimates is [prices.py](prices.py).

## 1. The main term

Write $\epsilon_i=(-1)^i$. For a list of length $m$, let $B_L$ include the full and zero borders. Define
$$Q(Y)=\sum_L\sum_{v\in B_L}\epsilon_v\,\mathbf1_{8m-v\le Y},\qquad
 C_+(Y)=\sum_{|L|\le Y}\sum_{v\in B_L}\epsilon_v,\qquad C_-=T-C_+,$$
where $T$ is the cumulative count. The context will distinguish $Q$ from rational numbers. We use
$$C_\eta(z)\ge0.938\Phi(\lfloor z\rfloor+2)$$
at the arguments below. This is the [finite signed bound](../discrete/Finite.md) and [its continuation](../discrete/Tail.md). The lower bounds in the finite table are needed here only for arguments above $2^{32}$.

Recall the [progressions](../README.md), with $T_d(n)$ counting step $d$ at length $n$ and $B_d(n)=T_d(n)-T_d(n-d)$ counting starts. We first describe steps one and two as in [Section 4 of the large-index proof](../discrete/Effective.md).

* For even $k$, $G_{T_1}(k)=0$. For odd $k$ it is $A(a)-A(a-6)$ where $a=(k-1)/2$. Inside this latter difference, steps two and three give nonnegative contributions. Step one gives at least $\sum_{i=0}^2T(Y_i/8)$ with $Y_i=k-6-4i$. Indeed its difference is three values of $A$ at $\lfloor(k-3-4i)/4\rfloor$, each bounded below by its free part. The error to charge is the count of steps four and higher at $a-6$.
* A step-two start over a list of length $m$ with a mark $v\in B_L$ is $4m+2-v$. It contributes to $G_{T_2}(k)$ with sign $\epsilon_k\epsilon_v$ exactly when this start belongs to $[k-11,k]$. For a proper mark on a free list put $m=2b+1+y$, $y\ge0$, and retain the border $v$ on the tail of length $b$. The twelve-term window on $8b+6-v+4y$ counts the first three members of the progression that are at most $k$. Thus this part is exactly $\epsilon_k\sum_{i=0}^2 Q(Y_i)$. The full marks and the proper marks on forced lists remain to be bounded.

Substituting $C_+(Y_i/8)$ for each $Q(Y_i)$ leaves a lower bound of $\sum_i C_\eta(Y_i/8)$ before the errors, with plus for even $k$ and minus for odd $k$. This gives $3\cdot0.938F$ less a normalized shift cost of at most $3B(16,0)$. Indeed $\lfloor Y_i/8\rfloor+2\ge k/8-1$ and $\Phi(k/8)-\Phi(k/8-1)\le\Phi(k/16)$.

## 2. The moving boundary

Here is the cost for replacing $Q(Y)$ by $C_+(Y/8)$, for any of the three $Y$. The difference is over
$$8m-v\le Y<8m$$
so $v>0$. Remove free first gaps until the marked suffix is reached, the first forced list is reached, or 14 gaps have been removed. With $i$ removals, put
$$s=2^i,\quad a=8s-1,\quad
 m=sb+X,\quad X=\sum_{j=0}^{i-1} 2^j y_j,\quad y_j\ge1,$$
where $b$ is the residual length. Two useful observations are
$$ab+8X\le Y,\qquad
 ab+(b-v)+8X\le Y.$$
The second form retains the complementary prefix position.

At $0\le i<14$ the terminal case $v=b$ on free lists gives, at fixed excesses, an alternating sum of free counts over a positive interval of $b$. Since these counts are nondecreasing, this costs at most $T$ at half the upper endpoint, giving $B(2a,i)/8^i$. For forced lists combine the full and proper marks. The immediate bound, by the second observation, is
$$\left(U(a,(),i)+U(a,(1),i)\right)/8^i.\tag{1}$$

### Saving the first free excess

When $i\ge1$, at fixed other excesses, residual list and mark, there are at most $1+v/8$ choices for $y_0$ by the interval condition. Drop its term from the restriction. There are then $p=i-1$ integrations and the outside product is $16^{-p}$. With $v\le b\le N/a$ we get the alternative
$$(1+N/(8a))\left(U(a,(),p)+U(a,(1),p)\right)/16^p.$$

For a further bound the cost of one per mark is at most $R(a,2,1,p)$ before the outside product. Indeed we need $h+1$ times the count under a restriction solely on length. The proof of the run estimate for one position still holds with the zero position allowed. At cumulative depth $j$ the minimum run sizes total at most seven for one prescribed mark, as $J+1\le8$ and $j<J$ in the fresh case. Thus $h_{\rm old}+\sum k_l+1\le(h_{\rm old}+9)z$. The $j=0$ improvement with the zero choice works for $d=2,4$ as well, using $d+1\le9$.

To charge the $v/8$ part use $\sum v=bD(L)$ on the restored list $L$ and $b\le N/a$. For its relative sum $D$ use $R(a,4,1,p)$ on steps at least four. On steps $d=2,3$, expand the unmarked length. A pattern of prefix coefficients $t$ over a tail $L'$ of length $m'$ has
$$D(L)\le d+D(L')/(d+1),$$
since there are at most $d$ new borders and $m'/b\le1/(d+1)$. Set $c=(d+1)a$. The contribution for this pattern to the relative sum is at most
$$\frac{2^p}{da}\left(d M(c,at,p+1)+V_{|t|}(c,p+1)/(d+1)\right).$$
Here $at$ means componentwise multiplication. For the second term we dropped the prefix terms in the size restriction but retained the ordered positions. Thus with $Z$ the sum of these estimates over the patterns plus the price for step at least four, the additional alternative to (1) is
$$\left(R(a,2,1,p)+(N/(8a))Z\right)/16^p.$$

At the final depth $i=14$ cover every remaining list without testing its first gap. Drop $y_0$ in the same way and use all $h+1$ marks and their relative sum. The bound is
$$\left(B(a,p)+B_1(a,p)+(N/(8a))V_0(a,p)\right)/16^p,\qquad p=13.$$

Add the estimates over depths, taking the smallest available forced estimate at each earlier depth. Multiply by three for the three moving boundaries.

## 3. Errors in the first four steps and step six

A repeated use of residue cancellation below rests on a simple fact. The difference of the indicators of two residue classes modulo a fixed integer has sums of absolute value at most one over every integer interval. Consequently a sum against nonnegative nondecreasing weights costs at most their largest value, by summation by parts. In particular, at argument through $M_0$, the free part of $A$ costs at most $T(M_0/2)$. The empty list and the forced part can then be charged absolutely.

### A bound for a first difference

Use $D_c$ for the cost of $|\Delta A(n)|$ uniformly over $1\le n\le k/c$ for $c=3,4$.

1. The free difference costs at most one $A$ at length through $k/(2c)$. At a positive length use the fixed-equation estimate from [Section 2](Prices.md) for $(2c,())$, one equation, expanding steps one and two. An isolated empty term is allowed below.
2. At step two use the first difference of the progression directly. It is the sum with sign $\epsilon_n\epsilon_v$ over $4m+2-v\le n$. For $v=m$ use the alternating sum of $A(m)$ up to $(n-2)/3$. The preceding cancellation gives the bound $2 B(6c,0)+U(3c,(),0)$, allowing the empty list and using expansion through step two for $U$. For $v<m$, count positive prefixes of sum $m-v$ with price $M(3c,(c),0)$.
3. At steps three and higher use two absolute counts. At either length expand each unmarked pattern through step five. A pattern of step $d$ with tuple $t$ costs $M(c(d+1),ct,0)$, since the free excess is determined at a fixed length. Add $R^=(c,6,0)$.

Two more copies of $E$ cover isolated zero-length contributions.

### Applying the bounds

* **Step one.** For the cost at $a-6$ in Section 1, expand steps four and five with scale $c=2$ just as in item 3, then add $R^=(2,6,0)$.
* **Step two.** The full marks give four consecutive values of $m$ with alternating signs. Pair these at cost $2D_3$. The proper marks at forced tails have $3m+u$ in a twelve-term window, $u=m-v>0$. Expand $(3,(1))$ at steps two through four. Each form $(w,c,t)$ costs at most $\lceil12/w\rceil M(c,t,0)$ by the spacing of the excess. Use $12R^=(3,5,1)$ thereafter.
* **Steps three, four and six.** For $d\mid12$,
  $$G_{T_d}(k)=\sum_{j=0}^{12/d-1}\big(B_d(k-jd)-B_d(k-jd-1)\big).$$
  At step three the repeated pattern starts at $4m+3$. Each of the two sums has one such residue. If its positions are $i$ in the first sum and $j$ in the second, then $j-i=1$ or $-3$ and the lengths differ by $(1+3(j-i))/4$. This costs at most $2D_4$. For all other patterns of these steps charge only the $12/d$ negative starts. A start of step $d$ and tuple $t$ has length $(d+1)m+d+\sum t_i u_i$. Use the fixed estimate with $(d+1,t)$, expanding steps one through four of the tail as in [Section 2 of the price proof](Prices.md). The tail cannot be empty at these lengths.

## 4. Steps five and seven through twelve

For a fixed pattern of step $d$ let $a=d+1$ and $b$ be its tuple of prefix coefficients. Its entire progression has the expression
$$d x+a m+\sum b_i u_i,\qquad x\ge1.$$
Here $x$ is the first free excess and the tuple $b$ refers to the old list of length $m$. At a negative evaluation, $x$ is determined if possible. Use $2E$ to allow an empty old list. All old lists of step at least five cost at most $2R(a,5,|b|,0)$ over the two negative evaluations.

### Using two free gaps

Expand $(a,b)$ on steps one through four, with the one exception described below. A form $(w,c,t)$ produces
$$d x+w y+c m'+\sum t_i u'_i,\qquad x,y\ge1.$$
Let $g=\gcd(d,w)$ and $L=\operatorname{lcm}(d,w)$. At fixed residual list and positions write $P(z)$ for the number of positive solutions of $d x+w y=z$. It vanishes unless $g\mid z$. On that residue it differs from $\max(z,0)/L$ by at most one. For $z>0$ count a progression of $y$ of spacing $d/g$ in the open interval $(0,z/w)$.

If $g\mid12$, then $P(z)-P(z-12)$ lies between $-1$ and $\lceil12/L\rceil+1$. For $z>0$ divisible by $g$ the difference of the two linear approximations is strictly positive and at most $12/L$. At a positive right side the deviation above the linear approximation is strictly less than one, giving both integer bounds. Other cases are zero. Thus the cost of $G$ on this form is at most
$$(\lceil12/L\rceil+2)M(c,t,0).$$

If $g\nmid12$, bound the two negative evaluations individually by
$$M(c,t,0)+M(c,t,1)/L.$$
Indeed for the linear term integrate the indicator for the residual expression through $k-y$ over $0\le y\le k$, with unit coefficient. This gives precisely the positive part of $k$ minus that expression. These estimates use all pattern multiplicities.

### The exception at step five

The pattern with $b=(4)$ over a free list needs a longer expansion. The other lists of that pattern have already been covered by the rules above, using old steps two through four and then five or more. We have
$$5x+6m+4u,\qquad u>0.$$
With a free first gap of excess $y_1$ write $m=2m'+y_1$, $u=m'+y_1+v$. Here $v$ is any prefix sum, including zero. Continue as long as the prefix is positive and the remaining list starts free. After $j\ge1$ such removals the expression is
$$5x+\sum_{i=1}^j 10\cdot 2^{i-1}y_i+a_j m'+4v,
 \qquad a_j=10\cdot2^j-4.$$
The outside multiplier for the $j$ integrated variables is $10^{-j}$.

At $v=0$ take first differences at the two arguments $k,k-12$. For fixed $y_i$ the solution $x$ exists on one residue of $m'$ modulo five, since $a_j\equiv1\pmod5$, up to the endpoint where $x\ge1$. In a first difference these endpoints differ by at most one integer. On the common interval use the cancellation from Section 3. For an extra endpoint use its own free, empty or forced bound. The resulting price per first difference, before the outside multiplier, is
$$3B(2a_j,j)+2U(a_j,(),j).$$
Indeed the common interval needs one free and one empty allowance, and the possible extra endpoint costs at most one of these plus a forced allowance.

With positive $v$ at $j<12$ stop on forced lists at cost $U(a_j,(4),j)$ per negative evaluation. At $j=12$ cover all remaining positive prefixes at cost $M(a_j,(4),j)$ per negative evaluation. Use expansion through step three in the $U$ prices of this exception. Add the terms weighted by $10^{-j}$ for $1\le j\le12$ and double for the two arguments.

## 5. All remaining steps and final comparison

For each pattern $b$ of step $13\le d\le31$ use $2M(d+1,b,0)$. The two negative evaluations suffice and the first excess is determined. For all larger steps together use $2R^=(1,32,0)$.

Every price in the calculation is an upper bound on a loss, including in the cases where a signed term could give a gain. The [complete table](costs.tsv) gives an upper cost of $2.018341$ for the first level, and smaller costs in the remaining levels. [prices.py](prices.py) requires the total to be less than $2.8$ at every level. Thus after all costs the lower bound for $G_A(k)/F$ is strictly positive, since $3\cdot0.938=2.814$.
