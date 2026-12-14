# Extending the discrete bound to infinity

We use the notation of the [finite estimate](Finite.md). This part uses the earlier [estimates on the positive real axis](../sign/Tail.md), including their two finite checks. The only height estimate needed from that argument is an upper bound on the **second** moment.

## 1. A bound for every nonleading term

Write $Z(t)=\sum_L e^{-t|L|}$, summing over legal gap lists and using $|L|$ for total length. Put

$$R(t)=e^t\prod_{i\ge0}(1-e^{-2^it})^{-1},\qquad
B(t)=\begin{cases}10^6& t\ge2^{-76},\\
10^8(2^{-76}/t)^{0.32}&0<t<2^{-76}.\end{cases}$$

By the [finite verification](../sign/Finite.md) and the estimate for $X(t)$ in [Section 3 of the tail argument](../sign/Tail.md), for $0<t\le u\le1$,

$$\sum_L (h(L)+32)^2 e^{-u|L|} \le B(t)R(u). \tag{1}$$

Indeed the extra weight in $X$ is at least one. We will use the bound with $t<2^{-53}$. In this range for $1\le b\le16$, $bt\le u\le1$, we have

$$R(u)/R(t)\le1.001\,2^{d(d-1)/2+dr}t^{\log_2 b},
\qquad d=\lfloor\log_2 b\rfloor,\quad r=\log_2 b-d. \tag{2}$$

For clarity, the earlier estimate with the smaller upper endpoint $2^{-76}$ uses the same proof here. By convexity in the ordinary variable, $R(u)\le\max(R(bt),R(1))=R(bt)$ since $R(bt)\ge1/(bt)$ and $R(1)<10$. Apply $R(2x)=(e^x-1)R(x)$ at most four times and interpolate the two neighboring powers of two by convexity of $\log R$ in $\log x$. The exponential error from $e^x-1\le xe^x$ is at most $e^{15t}<1.001$.

Call the empty list and the lists whose first gap is forced the family $\mathcal D$. We claim

$$Z(2t)+\sum_{L\in\mathcal D}(h(L)+1)e^{-t|L|}
        \le 1.1\,B(t)\,t^{0.58}R(t) \qquad (0<t<2^{-53}).\tag{3}$$

Remove the first run, of $k$ equal gaps, leaving length $m$ and height $h$. For a switch we pay at most $h$ choices and $\lambda=1+k/2$. For a fresh run, $\lambda=k+1$ and the price of the excesses is $1/(e^{kt}-1)$. The residual exponential is $e^{-\lambda t m}$ in either upper bound. A fresh run in this family has $k\ge2$.

First suppose $\lambda t\le1$. Divide all costs by $B(t)R(t)$.

* For a switch at $k=1$ use $h(h+2)\le(h+32)^2$. The cost is at most $1.001t^{0.58}$ from (2) at $b=1.5$.
* For a fresh run at $k=2$ use $h+3\le(h+32)^2/100$, an excess factor at most $1/(2t)$ and (2) at $b=3$, giving at most $0.01t^{0.58}$.
* For the remaining $k<128$, replace the height and choice factors by $(1+k)(h+32)^2$. For a switch use (2) at $b=2$ giving at most $2t$, and for a fresh run at $b=4$ giving at most $3t^2$, with excess factor at most $1/t$. The total is less than $42000t$.
* For $k\ge128$ use at most $2/t$ terms per type, $1+k\le3/t$, and (2) at $b=16$ giving at most $65t^4$. Allow $1/t$ for both excess factors. The total is at most $780t$.
* The $Z(2t)$ term costs at most $2t$.

For $\lambda t>1$ use the elementary bound (6) of the [earlier argument](../sign/Tail.md). The unnormalized sum of $(h+32)^2$ over nonempty residuals at argument $\lambda t$ is at most $10^8 e^{-\lambda t/32}$. A switch only uses these. In the fresh case allow the empty residual too and use $1/(e^{kt}-1)\le3 e^{-kt}$ because $kt>1-t$. Both costs, summed over $k$, plus the empty output are at most $10^{14}/t^2$ before normalization. This follows by summing $(1+k)e^{-kt/64}$ by the geometric series. We have $R(t)\ge2^{-190}t^{-20}$ by keeping the first twenty factors. Thus these terms cost less than $t$ after normalization. Adding all the bounds proves (3), since $43000t^{0.42}<0.01$.

## 2. Returning to integer lengths

Set $P(N)=\Phi(N+2)$ as in [the finite estimate](Finite.md). For $N>2^{60}$ choose the smallest positive integer $r$ such that $r2^r\ge N$, and take $t=r/N$ and $y=2^r t$. Then $r\ge55$, $1\le y<2r/(r-1)<2.04$ and $t<2^{-53}$. We will use

$$\frac{e^{tN}R(t)}{P(N)}\le6\sqrt r. \tag{4}$$

To prove this, apply the recurrence for $R$ backwards $r$ times with $e^x-1\ge xe^{x/2}$. This gives

$$R(t)\le t^{-r}2^{-r(r-1)/2}\,e^{-(y-t)/2}R(y).$$

On $1\le y\le2.04$ the last two factors together are at most $4.5$. Indeed $\log R(y)-y/2$ is convex. At either endpoint it is at most $y/2+e^{-y}/(1-e^{-y})^2$, using $2^j\ge j+1$ in the product. The larger endpoint bound is less than $1.43$. In $\Phi(N)$ take the term of order $r$ and its two neighbors. The ratios of the neighbors to this term are $y/2$ and $r/((r+1)y)$. Their sum is at least $\sqrt{2r/(r+1)}>1.39$. Finally $r!\le e\sqrt r(r/e)^r$ by the trapezoid lower sum for the integral of $\log x$ on $[1,r]$. Combining these gives (4).

For either sign, the fresh single-gap contribution to $C_\eta(N)$ differs from $(F C_\eta)(N)$ by at most the number of lists of length at most $N/2$. This is the alternating sum over the excess of that gap. For all the other lists use $|P_\eta(L)|\le h(L)+1$. Thus (3) and (4) give

$$C_\eta(N)\ \ge\ (F C_\eta)(N)-6.6\sqrt r\,B(t)t^{0.58}P(N).\tag{5}$$

For $2^j<N\le2^{j+1}$, $j\ge60$, take $r\le j+1$ and $t\le(j+1)2^{-j}$. Also $t\ge2^{-76}$ if $j<81$, since $r\ge55$. With $x_j=(j+1)2^{-j}$ the error coefficient is at most

$$e_j=6.6\sqrt{j+1}\left(10^6 x_j^{0.58}
 +\mathbf1_{j\ge81}10^8\,2^{-24.32}x_j^{0.26}\right).$$

The first summand, including the outside factor, starts below $0.0188$ and has ratios below $0.682$. The second starts below $0.00042$ with ratios below $0.844$. Both ratio bounds follow at their first index, since the ratios decrease. These decimal comparisons can also be made by raising positive quantities to the 50th power. Hence

$$\sum_{j\ge60}e_j\le\frac{0.0188}{1-0.682}+
 \frac{0.00042}{1-0.844}<0.062.$$

Suppose $C_\eta(N)/P(N)$ on $[2^{59},2^{60}]$ and $(F C_\eta)(2^{60})/P(2^{60})$ are at least $c_\eta>0.062$. By the interpolation inequality in the [finite argument](Finite.md), a lower bound $d$ for both of these at an octave gives the same lower bound for $(F C_\eta)/P$ throughout the next octave. Equation (5) reduces the bound for $C_\eta/P$ there by at most $e_j$. Induction costs less than $0.062$ in total. This is a uniform estimate over every integer beyond the finite range.
