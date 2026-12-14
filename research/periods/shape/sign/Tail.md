# The remaining real arguments

This is a proof on paper with two finite calculations. It uses the lists in [Section 1 of the growth argument](../Asymptotics.md), the notation in [the transfer argument](../Transfer.md) and the numerical bounds described [here](Finite.md). In particular, lengths below always refer to word lengths. Natural logarithms are used unless a base is displayed.

Put $t_*=2^{-76}$. For $y=A,S,A-S$ put $F_y(t)=Z_y(t)/R(t)$. The goal is to prove

$$|F_y(t)-F_y(2t)|\le 100\,t^{0.58} B(t),\qquad
B(t)=10^8(t_*/t)^{0.32},\qquad 0<t<t_*, \tag{1}$$

for $y=S,A-S$. We will need extra control of lists with many gaps.

## 1. Notation and elementary estimates

Write $m,h$ for length and number of gaps and use $Z(t)=Z_A(t)=\sum_L e^{-tm}$. The empty list has $m=h=0$. Write

$$U_j(t)=\frac1{R(t)}\sum_L(h+32)^j e^{-tm}.$$

The first finite calculation, [Finite.cpp](Finite.cpp), has the following targets.

| Arguments | Upper bounds or lower bounds |
|---|---|
| $t_*\le t\le1$ | $F_A(t)\le8,\ U_2(t)\le10^6$ |
| $t_*\le t\le2^{-70}$ | $U_2(t)\le10^6,\ U_4(t)\le10^{12}$ |
| $t_*\le t\le2t_*$ | $F_S(t)\ge3/10,\ F_{A-S}(t)\ge13/10$ |

Here are some useful facts about $R$. Its logarithm is convex in $t$ and also in $\log t$. For the second assertion use the fact that $z/(e^z-1)$ decreases for $z>0$, differentiating each factor of the product with respect to $\log t$. Thus $R(\lambda t)/R(t)$ increases in $t$ for $\lambda\ge1$. For $0<t\le1/2$, $R$ decreases, as seen from just the terms $t-\log(1-e^{-t})$ in its logarithm. For $x=\log(1/t)\ge0$,

$$\frac{x^2}{2\log2}+\frac x2\le\log R(t)\le\frac{x^2}{2\log2}+\frac x2+5. \tag{2}$$

Indeed, set $n=\lceil x/\log2\rceil$. The product of $1/(2^jt)$ for $0\le j<n$ has logarithm equal to the left side plus a number between 0 and $(\log2)/8$. It gives a lower bound from the product for $R$. For the upper bound use $R(t)=R(2t)/(e^t-1)$ iteratively. The remaining $R(2^nt)$ is at most $e^3$ by bounding $2^nt$ by 2 and the log of the product by $\sum_{i\ge0} e^{-(i+1)}/(1-e^{-1})<1$.

For $0<t\le t_*$, $1\le b\le16$, $bt\le u\le1$, put $d=\lfloor\log_2 b\rfloor$, $r=\log_2 b-d$. Then

$$\frac{R(u)}{R(t)}
 \le \frac{R(bt)}{R(t)}
 \le 1.001\,2^{d(d-1)/2+dr} t^{\log_2 b}. \tag{3}$$

Convexity in $t$ and $R(bt)>R(1)$ give the first inequality. For the second use $d$ iterations of the recurrence and convexity in $\log t$ between $2^dt$ and $2^{d+1}t$, with $e^z-1\le ze^z$.

### Removing a run

For a nonempty list remove the first $k\ge1$ equal gaps $p$ as a whole. Use $m,h$ for the residual list from now on when discussing this operation. The output has length $m+kp$ and height $h+k$. There are two cases.

* For a **fresh** run, $p=m+v$ with $v\ge1$. Summing the prices over $v$ gives $f(kt)e^{-(k+1)tm}$ with $f(z)=1/(e^z-1)$.
* For a **switch**, $p$ is an eligible prefix, $p>m/2$, with at most $h$ choices. In fact $p\ge3$ as the first gap $q$ of the residual list satisfies $q<p$ and $q\nmid p$. The price is at most $e^{-(1+k/2)tm}$.

For the switches we will sometimes use the more precise rank bound

$$\frac{p_j}{m}\ge\frac1{2-j/(h-1)}\qquad(1\le j\le\#\{\text{switches}\}). \tag{4}$$

For $h\le1$ there are no switches. Otherwise $p_j$, in increasing order, includes $q$ and at least the next $j$ gaps. The gaps are nonincreasing. Thus $p_j\ge q+j(m-q)/(h-1)$, and $p_j>m-q$ by Section 1 of the growth argument. Minimizing the maximum gives (4). For a nonnegative decreasing function of $p/m$ the sum is at most $h-1$ times its integral with argument $1/(2-y)$ for $0\le y\le1$, by the right endpoint sum. A left endpoint sum for the integral is an upper bound. We may replace the outside factor by $h$.

## 2. A finite estimate for very tall lists

Set $D=48$, $H=600$, $w(z)=\exp((5/2)\log^2(\max(1,z)))$ and $W_t(h)=w(h\sqrt t/D)$. Define

$$X(t)=\frac1{R(t)}\sum_L(h+32)^2 W_t(h)e^{-tm},\qquad
Y(t)=\frac1{R(t)}\sum_{L:\,h\sqrt t>H} h^2 W_t(h)e^{-tm}.$$

These converge, for example by (7) and (9) from the growth argument and $h\le m$. We need the following two finite bounds, calculated by [Tall.cpp](Tall.cpp).

$$Y(t)\le10^{19}\quad(t_*\le t\le1),\qquad
Y(t)\le1\quad(t_*\le t\le2^{-70}). \tag{5}$$

The numerical induction for (5) is described below. First, for $u\ge1$,

$$R(u)Y(u)\le5000\exp(-72-u/20),\qquad
 R(u) X_+(u)\le10^8 e^{-u/32},\qquad Z(u)\le3. \tag{6}$$

Here $X_+$ omits only the empty list. Indeed there are at most $2^{m-1}$ compositions at positive length $m$. Also $\log w(z)\le (10/e^2)z$ by maximization, so $W_u(h)\le e^{0.03um}$. For the first bound use $um>600$ on this tail and sum $\sum_{m\ge1}m^2 e^{-m/10}<5000$, since $0.97-\log2>0.12+0.05+0.1$. For the second one can sum $(m+32)^2e^{-m/5}$. The ordinary geometric series gives the last bound.

### Ratios used in the calculation

Let $\eta=0$ for fresh runs and $\eta=1$ for switches. Put $\lambda=1+k$ for fresh runs and $\lambda=1+k/(2-y)$ for switches, using $y=0$ unless (4) is applied. Write $\tau=\lambda t$. On $t_*\le t\le1$ we seek bounds on

$$h^\eta\frac{(h+k)^2 W_t(h+k)}{h^2 W_\tau(h)}$$

when $(h+k)\sqrt t>H$ and the input is also tall. The price factor $f(kt)$ for fresh runs is applied separately.

For $k\le24$ we have $h\sqrt t>H-k\sqrt t$ and $h\sqrt\tau>H$. Write $a=H/(H-k\sqrt t)$, $z=(H-k\sqrt t)/D>1$. An upper bound is

$$a^2 (D/\sqrt t)^\eta
 \exp\!\left(\frac{5k\sqrt t}{eD}-\frac58\log^2\lambda\right)
 z^{\eta-(5/2)\log\lambda}. \tag{7}$$

Indeed the derivative of $\log w$ is at most $5/e$, handling the shift by $k$. At $u=h\sqrt t/D>z$, division of $w(u)$ by $w(u\sqrt\lambda)$ gives the remaining exponential and power, with $\eta-(5/2)\log\lambda<0$.

For $k\ge25$, $h>k/2$, we have $h+k\le3h$, $\lambda\ge13.5$, $h\sqrt\tau>H$. Use (7) with $a=3$, multiplier $(D/(3\sqrt t))^\eta$, $\lambda$ replaced by $\lambda/9$, $z=H/D$ and the shift term $5k\sqrt t/(eD)$ removed. This compares $w(3h\sqrt t/D)$ to $W_\tau(h)$ directly.

For $k\ge25$, $h\le k/2$, only $1.5 k\sqrt t>H$ can contribute. We use the bound

$$\frac{(1.5 k)^2 W_t(1.5 k)e^{-kt}}{R(t)}
 \left[(1+1/(kt)) Z((1+k)t)+\frac6{ekt}Z((1+k/6)t)\right]. \tag{8}$$

For switches, $p\ge1+m/3$ by combining $p\ge3$ and $p>m/2$. Absorb the factor $h\le m$ with $m e^{-ktm/6}\le6/(ekt)$. For fresh runs use $f(v)\le(1+1/v)e^{-v}$.

### Checking the finite induction

The cells are $[2^{-i/4},2^{(1-i)/4}]$, $1\le i\le304$, in that order. For (7) and its variant multiply by an upper bound on $Y(\tau)R(\tau)/R(t)$. Only earlier cells are needed as $\lambda\ge1.5$. When $\tau\le1$, use the largest earlier bound among all cells meeting the allowed range, with endpoints shared by cells covered from either side. Bound $R(\lambda t)/R(t)$ at the largest $t$ and both extreme values of $\lambda$, by monotonicity and convexity. If $\tau\ge1$ use (6) instead. In (8) use $Z(u)\le16R(u)$ for $t_*\le u\le1$ and (6) above 1. On any interval of arguments, the numerator $e^u$ in $R$ may be bounded at the right endpoint and all reciprocal factors at the left endpoint.

Use 96 equal intervals for $y$ in (4) at $k=1$. For the other $k$ a single interval suffices. Sum $k=1,\ldots,63$ individually. Starting with $k=64$, use 64 equal groups per doubling, taking the upper bound over each group times its size. For $k$ or $t$ in an interval the factors are bounded separately, for example using the smaller argument for the decreasing $f$.

The omitted groups, starting with the first one at $kt\ge65536$, cost at most $2^{-1024}$ in total. Here the test uses the smallest $t$ of the cell. For (7)'s variant, drop the nonpositive exponent and the power of $z$, bound the other factors including $f(kt)$ if applicable by $500/\sqrt t$, and use (6) with $\tau\ge kt/2$. For (8), at $u=kt\ge65536$, $\log W_t(1.5k)\le 2.5(\log u+23)^2\le u/4$ and $u^2\le e^{u/4}$. The sum is bounded by

$$5\cdot10^6 t^{-1/2}(1+40/t)e^{-65536/40}
 +100t^{-2}(1+2/t)e^{-65536/2},$$

which suffices even at $t=t_*$. This is the allowance included by the program. The rounding convention is the same as in [the finite calculation](Finite.md).

Combining (5) with the first finite calculation gives

$$X(t)\le10^{20}\quad(t_*\le t\le1),\qquad
X(t)\le2\cdot10^6\quad(t_*\le t\le2^{-70}). \tag{9}$$

Indeed $w(H/D)<10^7$. For the first bound use $10^7 U_2+2Y$. For the second use $U_2+10^7tU_4/D^2+2Y$, splitting at $h\sqrt t=D,H$.

## 3. From the last cell down to zero

We claim $X(t)\le B(t)$ for $0<t<t_*$. Use induction on intervals of ratio $3/2$ going down from $t_*$. Every residual argument is at least $1.5t$. We may therefore use, for $1.5t\le u\le1$,

$$Z(u)\le B(t) R(u),\qquad
X(u)\le 10^{25} B(t),\qquad
X(u)\le B(t)\ \text{if } u\le2^{-70}. \tag{10}$$

For $u\ge t_*$ these follow from the finite estimates and (9). We will also give the estimates needed for (1) in the same induction step. As above let $x=\log(1/t)>52.67$.

### Runs of at most 24 copies

For $k\le24$, the quadratic height factor grows by at most $(1+k/32)^2$, and $W_t(h+k)\le1.001W_t(h)$ by the derivative bound. Also

$$h W_t(h)\le(D/\sqrt t) W_{\lambda t}(h)\qquad(\lambda\ge1.5)$$

by the comparison in (7) when $h\sqrt t\ge D$, and directly otherwise.

The fresh run with $k=1$ contributes at most

$$1.001(33/32)^2 2^{-0.32} B(t)<0.86 B(t),$$

using $f(t)R(2t)=R(t)$ and $X(2t)\le 2^{-0.32}B(t)$. This last inequality follows by induction if $2t<t_*$ and from (9) if $2t\ge t_*$.

For the single switch use (4) and (3). The derivative of $\log(1+1/(2-y))$ is at least $1/6$. Thus

$$\int_0^1\frac{R((1+1/(2-y))t)}{R(t)}\,dy
 \le 1.001\, t^{\log_2(3/2)}\frac{6\log2}{x}.$$

The ratio of this contribution to $B(t)$ is at most

$$1.001^2(33/32)^2 D\, t^{\log_2(3/2)-1/2}\frac6{76}<0.05.$$

For $2\le k\le24$, fresh runs cost $f(kt)\le1/t$ and the ratio in (3) with $b=3$ is at most $2t^{1.58}$. Switches cost $D/\sqrt t$ and the ratio is at most $2t$ by (3) at $b=2$. Even summing $23$ times each and multiplying by $1.001(1+24/32)^2$, the ratio to $B(t)$ is less than $0.001$.

### Longer runs with $h>k/2$

Here $\lambda\ge13.5$ and $h+k\le3h$. The height ratio including the factor for the choices is at most 9 for a fresh run, $9D/\sqrt t$ for switches, by the same comparison with $\lambda/9$. In the signed estimate the absolute value on a list is at most $h+k+1$. Even multiplying by $h$ in the switch case, this is bounded by $9(h+32)^2$.

For $\tau=\lambda t\le1$, take one interval in (4). Bound the multipliers including any $f(kt)$ by $9D/t$. At $25\le k<128$ use (3) with $b=13$ for a bound $40t^{3.7}$ on the normalizer ratio. For $k\ge128$ use $b=16$ for $65t^4$. In all there are at most $2/t$ values of $k$ per type. By (10) an upper bound, divided by $B(t)$, is

$$\frac{18D}{t}\cdot10^{25}\left(103\cdot40t^{3.7}+\frac2t\cdot65t^4\right)
 < t^{0.58}.$$

Above 1 use $X_+$ from (6), as $h>0$. Summing over all $k$ gives the additional bound $18D\cdot10^8(1+64/t)/(t R(t))<t^{0.58}$ by (2).

### Longer runs with $h\le k/2$

Use (8) without the high output restriction, replacing $(1.5k)^2$ by $9k^2$ since $h+k+32\le3k$. For the signed estimate $3k$ suffices instead of $9k^2$.

* For $25\le k<100$, the smallest dilation in (8) exceeds 5. By (3) and (10), the sum divided by $B(t)$ is at most $75\cdot9\cdot100^2\cdot(5/t)\cdot4t^{2.32}<t^{0.58}$. Here $W_t(1.5k)=1$.
* For $100\le k\le1/\sqrt t$, use $b=16$, again with weight 1. The bound is $t^{-1/2}(9/t)(5/t)65t^4<t^{0.58}$.
* For $\sqrt t\le u=kt\le1$ the logarithm of $W_t(1.5k)$ plus the log of either $Z$ term divided by $B(t)$ is at most
  $$2.5\left(\max(0,x/2+\log(u/32))\right)^2
     +0.722\log^2(6/u)+\tfrac12\log(6/u)+5.$$
  Use (2), (6), (10) and the fact that the two arguments of $Z$ are at least $u/6$. This expression is convex in $\log u$, so use the two endpoints. Even after adding $\log(45)+4x$ for the factors and number of terms and subtracting $0.721x^2+x/2$ for $R(t)$, both resulting quadratics are below $-0.58x$ for $x\ge52.67$.
* For $u=kt\ge1$ the $Z$ terms are at most $e^9 B(t)$. Write $\ell=\log(3x/32)$. The log of the weight is the concave function $g(u)=2.5(x/2+\log(u/32))^2$ on $u\ge1$. Its tangent at $3x$ has slope $(2.5x+5\ell)/(3x)<0.89$. Thus
  $$g(u)\le 2.5(x/2+\ell)^2-2.5x-5\ell+0.89u.$$
  The sum $\sum_{k\ge1} k^2 e^{-0.11kt}$ is below $3000t^{-3}$ by the geometric series formula. After division by $B(t)$, an upper bound for this range is
  $$45\cdot3000 e^9\exp\!\left(-0.096x^2+2.5x\ell+2.5\ell^2-5\ell\right)<10^{-12}.$$
  The exponent is below $-57$ at $52.67$ and decreasing thereafter, as seen by differentiation. For the signed estimate there is an additional factor at most $1/k\le t$.

Finally, the empty list contributes $32^2/R(t)<t^{0.58}$. These bounds prove the induction.

## 4. The two signs

For a list $L$ let $\sigma(L)$ be the sum of the signs of *all* its borders. The two transforms in (1) use $\sigma$ and $1-\sigma$. In the single fresh run the added border has sign $(-1)^v$. Under the geometric weights $e^{-tv}$ for $v\ge1$ its mean is $-\tanh(t/2)$. Thus the contribution other than $F_y(2t)$ has magnitude at most $(t/2)B(t)$.

For $k\le24$ the cost in absolute signs, including choices for a switch, is at most $(h+32)^2$ per residual list before the exponential price. The 23 other fresh runs cost at most $23\cdot2t^{0.58}B(t)$ by (3). All 24 switches together cost at most $24\cdot1.001t^{0.58}B(t)$. Adding the bounds for the longer runs and empty list from Section 3 proves (1).

For any $t_*\le t\le2t_*$, the total change down its dyadic sequence is below

$$\sum_{j=1}^{\infty}100(2^{-j}t)^{0.58} B(2^{-j}t)
 \le\frac{100\cdot10^8\,2^{0.26}\,t_*^{0.58}}{2^{0.26}-1}<0.004.$$

At $t=2t_*$ start instead at $t_*$ for the same limiting value. By the finite bounds, the limits $s(x)$ and $a(x)-s(x)$ in [the transfer argument](../Transfer.md) are therefore at least $0.296$ and $1.296$ respectively for every phase $x$. Also $a(x)\le 8.008$ by addition and the upper bound on $F_A$. In particular (24) holds. By (23) and the difference formula there,

$$\liminf_{k\to\infty}\frac{G_A(k)}{b(\lfloor k/4\rfloor)}\ \ge\ 6(0.296)=1.776.$$

In particular the proposed argument gives the eventual inequality. For odd indices the same lower bound improves to $6(1.296)=7.776$. A proof of the full conjecture also needs to exclude exceptions between the finite checks and the asymptotic range.
