# A fourth moment at all positive scales up to one

This estimate supplies a quantitative input for [the explicit cutoff](Effective.md). We keep the notation from the [real-variable argument](../sign/Tail.md). In particular, $R(t)=e^t\prod_{i\ge0}(1-e^{-2^it})^{-1}$, $t_*=2^{-76}$, $Z(t)=\sum_L e^{-t |L|}$ and $w(y)=\exp(2.5\log^2(\max(1,y)))$. The length $m$ and height $h$ of a gap list mean its total and its number of gaps respectively. Logarithms are natural except where indicated. The claim is

$$\sum_L(h+6)^4 e^{-tm}\le10^{19}t^{-0.01}R(t)\qquad(0<t\le1).\tag{1}$$

The older weight on the second moment alone would lose a factor of order $1/t$ in this estimate. Here we propagate a fourth moment directly. The auxiliary step uses
$$W_t(h)=w(h\sqrt t/128),\qquad
V(t)=\frac1{R(t)}\sum_L (h+1024)^4 W_t(h)e^{-tm}.$$

Convergence follows, for example, from the [elementary growth bounds](../Asymptotics.md) and $h\le m$.

## 1. Starting values

In the range $t_*\le t\le1$, [Finite.cpp](../sign/Finite.cpp) checks $Z/R\le8$ and $U_4\le10^{12}$ with $U_4$ the normalized fourth moment of $h+32$ without an extra weight. This already gives (1) there. [Tall.cpp](../sign/Tall.cpp) checks

$$Y(t)=\frac1{R(t)}\sum_{h\sqrt t>600} h^2 w(h\sqrt t/48)e^{-tm}
 \ \le\ \begin{cases}
   10^{-8} & t_*\le t\le2^{-70},\\
   10^{19} & t_*\le t\le1.
 \end{cases}$$

We use the stronger internal tests here. Details of the calculations are in [the finite proof](../sign/Finite.md) and [the height proof](../sign/Tail.md). We obtain

$$V(t)\le 10^{46}\quad (t_*\le t\le1),\qquad
  V(t)\le 6\cdot10^{16}\quad (t_*\le t\le 2^{-70}).\tag{2}$$

At $h\sqrt t\le600$ use $w(600/128)<400$ and $(h+1024)^4\le8(h^4+1024^4)$, for a bound of $400\cdot8(10^{12}+8\cdot1024^4)$. Else set $y=h\sqrt t/48>12.5$ and $d=\log(128/48)$. We have

$$h^2 W_t(h)/w(y)=(48^2/t)e^{2.5d^2} y^{2-5d}\le 17/t.$$

Use $(1+1024/h)^4\le54$ over the whole range and at most two when $t\le2^{-70}$. Multiplying by the bounds on $Y$ gives (2).

## 2. The induction

For $t<t_*$ put $x=\log(1/t)>52.67$ and set

$$B(t)=10^{17}(t_*/t)^{0.01}\exp(300(t_*^{0.08}-t^{0.08})).$$

We show $V(t)\le B(t)$ by induction on intervals of ratio $3/2$ towards zero. Since $\exp(300t_*^{0.08})<85$, this implies (1). At any induction step for $1.5t\le u\le1$, we may use
$$Z(u)/R(u)\le B(t),\quad V(u)\le10^{29}B(t),\quad
V(u)\le B(t)\ \text{if }u\le2^{-70}.$$
This follows from (2) and the induction hypothesis. Also $V(2t)\le B(2t)$ using the same formula for $B$ through $2t_*$, since $B(2t_*)>7\cdot10^{16}$.

We refer to (2)–(4) and (8) of [the earlier tail estimate](../sign/Tail.md) by their numbers with prefix S. In particular, for $b t\le u\le1$, $1\le b\le32$,

$$R(u)/R(t)\le 1.001\cdot 2^{d(d-1)/2+dr}t^{\log_2 b},\quad
d=\lfloor\log_2 b\rfloor,\quad r=\log_2 b-d.\tag{3}$$

This is S3, allowing five iterations of the recurrence in place of four, with exponential error at most $e^{31t}$. For the ordinary growth estimates of S2 we use $0.721<1/(2\log2)<0.722$.

Remove the leading run of size $k$. In the following, $h,m$ refer to the residual list. For a fresh run use $\lambda=1+k$ and the excess factor $f(kt)=1/(e^{kt}-1)$. For a switch use $\lambda=1+k/2$ and at most $h$ choices, or the improved rank integral S4. The residual exponential is $e^{-\lambda tm}$. All contributions below are divided by $B(t)R(t)$.

### Runs of at most 24 copies

For $k\le24$ we have $W_t(h+k)\le1.0001W_t(h)$ by the derivative bound $|(\log w)'|\le5/e$. For $\lambda\ge1.5$ also
$$h W_t(h)\le (128/\sqrt t) W_{\lambda t}(h).$$
Indeed with $v=h\sqrt t/128\ge1$ the weight ratio is at least $v^{2.5\log(1.5)}\ge v$, and below 1 the claim is immediate.

For a fresh singleton $f(t)R(2t)=R(t)$. Put $y=t^{0.08}<0.015$. Its cost is at most

$$1.0001(1025/1024)^4\,2^{-0.01}\exp(-300(2^{0.08}-1)y)
 \le 0.9971 e^{-17y}.$$

For a switched singleton the [rank estimate](../sign/Tail.md) averages (3) with $b=1+1/(2-v)$ for $0\le v\le1$. The derivative of $\log b$ is at least $1/6$, giving a ratio integral at most $1.001\cdot t^{\log_2(1.5)}6\log 2/x$. Hence the switch costs at most
$$1.0001(1025/1024)^4\cdot 1.001\cdot 128
 t^{\log_2(1.5)-1/2}\cdot 6/76\ \le\ 10.2 y.$$

The sum of these two upper bounds is at most $0.9971$, by convexity in $y$ and evaluation at zero and $0.015$. For $2\le k\le24$, the bounds in (3) at $b=3,2$ give a total cost below

$$23\cdot1.0001(1048/1024)^4(2t^{0.58}+256\sqrt t)<10^{-6}.$$

### Longer runs with $h>k/2$

Now $h+k<3h$ and $\lambda/9\ge1.5$. Use the weight comparison above with $3h$ and $\lambda/9$. Including the choices and any excess factor we can use a ratio of $81\cdot128/t$ multiplying the old weighted fourth moment. For $\lambda t\le1$ use $V(\lambda t)\le10^{29}B(t)$, with (3) at $b=13$ for $25\le k<128$, and $b=32$ above that. The sum is at most

$$\frac{2\cdot81\cdot128}{t}\cdot10^{29}
 \left(103\cdot40t^{3.7}+\frac2t\cdot1026t^5\right)<10^{-6}.$$

For $u=\lambda t>1$ use $\sum_{L\ne\varnothing}(h+1024)^4W_u(h)e^{-um}\le10^{19}e^{-u/32}$. Indeed $W_u(h)\le e^{0.03um}$ by $\log w(z)\le(10/e^2)z$ and $h\le m$. Count at most $2^{m-1}$ compositions and sum $(m+1024)^4 e^{-m/5}$ by the geometric series. Thus the additional cost is bounded by
$$\frac{2\cdot81\cdot128\cdot10^{19}}{t R(t)}(1+64/t)<10^{-6},$$
using $R(t)\ge 2^{-190}t^{-20}$.

### Longer runs with $h\le k/2$

The ordinary bound S8 here has the form
$$\frac{(1.5k+1024)^4 W_t(1.5k)e^{-kt}}{R(t)B(t)}
 \left[(1+1/(kt))Z((1+k)t)+\frac6{ekt}Z((1+k/6)t)\right].\tag{4}$$

In particular the switch estimate follows from $p\ge1+m/6$ with a further $m/6$ to absorb the $h$ choices at cost $6/(ekt)$. To check it, $m\ge2$ and an integral switch gap $p>m/2$ is at least $1+m/3$ for $m\ge3$, with the length-two case immediate. For a fresh run use $f(kt)\le (1+1/(kt))e^{-kt}$.

* For $25\le k<100$ the weight equals one and both dilations exceed five. The bound from (3) is $75\cdot1174^4\cdot(5/t)\cdot4t^{2.32}<10^{-6}$.
* For $100\le k\le1/\sqrt t$ the weight is still one. Use $1.5k+1024\le 2/\sqrt t$ and $b=16$ for a bound of $t^{-1/2}(16/t^2)(5/t)65t^4<10^{-6}$.
* For $\sqrt t\le u=kt\le1$ use $1.5k+1024\le 2k$. Either $Z$ divided by $B(t)$ is at most $\exp(0.722\log^2(6/u)+\tfrac12\log(6/u)+5)$ by S2, since its argument is at least $u/6$. For an argument above 1 one can use $Z\le3$. Including all the factors and the number of terms, the log of the total cost is bounded by the maximum over the interval of
  $$2.5\max(0,x/2+\log(u/80))^2+0.722\log^2(6/u)+\tfrac12\log(6/u)+5
    +\log(80)+6x-0.721x^2-x/2.$$
  This is convex in $\log u$. At the two endpoints the expressions are decreasing quadratics below $-490$ for $x\ge52.67$.
* For $u=kt\ge1$, use $Z/B(t)\le e^9$ from S2 and the composition bound at arguments above 1. In the bound on the log of the weight, $g(u)=2.5(x/2+\log(u/80))^2$ is concave on $[1,\infty)$. With $\ell=\log(3x/80)$ the tangent at $3x$ has slope $(2.5x+5\ell)/(3x)<0.89$, so
  $$g(u)\le 2.5(x/2+\ell)^2-2.5x-5\ell+0.89u.$$
  Use $\sum_{k\ge1} k^4 e^{-0.11kt}\le 3\cdot10^6 t^{-5}$ by integration, bounding each summand from above on the unit interval starting at $k$ with an extra factor $e^{0.11}$. Hence the log of the total is at most
  $$\log(80\cdot3\cdot10^6)+9-0.096x^2+2x+2.5x\ell+2.5\ell^2-5\ell<-45.$$
  The expression decreases for $x\ge52.67$ as is seen by differentiating twice.

The empty list adds at most $1024^4/R(t)<10^{-6}$. Adding these estimates to the short-run terms proves the induction, and hence (1).
