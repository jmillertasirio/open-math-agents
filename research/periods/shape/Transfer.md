# The sign statistic as a function of scale

This note continues [Binary period sets and a parity statistic](Asymptotics.md), including its notation and equation numbers. These are mathematical arguments on paper. No new numerical hypothesis is used in the transfer argument.

Write $Z_y(t)=\sum_{n\ge0}y(n)e^{-tn}$ for $t>0$. Set

$$R(t)=e^t\prod_{i\ge0}(1-e^{-2^it})^{-1}
       =2Z_b(t)+e^t-1,\qquad R(t)=\frac{R(2t)}{e^t-1}.$$

The first identity uses the binary partition formula in Section 2. Define the functions

$$a(x)=\lim_{j\to\infty}\frac{Z_A(2^{-x-j})}{R(2^{-x-j})},
\qquad s(x)=\lim_{j\to\infty}\frac{Z_S(2^{-x-j})}{R(2^{-x-j})}.$$

**Claim.** Both limits exist, with continuous 1-periodic values, and $a\ge1/2$. Put $\theta_n=\log_2(n/\log_2 n)$ for $n>1$. Then

$$\frac{A(n)}{b(n)}=2a(\theta_n)+o(1),\qquad
  \frac{H(n)}{b(n)}=2s(\theta_n)+o(1). \tag{23}$$

The coefficient $H(n)$ involves **proper** borders whereas $Z_S$ uses **all** borders. In particular (4) is equivalent to

$$0<s(x)<a(x)\quad(0\le x\le1). \tag{24}$$

This gives a way of certifying a uniform margin by inequalities at positive real arguments. For example, it suffices to show that $Z_S(t)/R(t)$ and $(Z_A(t)-Z_S(t))/R(t)$ are bounded below by some positive constant for all sufficiently small $t$.

## 1. The limits

Let

$$(Fy)(n)=\sum_{0\le m<n/2}y(m).$$

Thus $Fy(0)=0$, $Z_{Fy}(t)=Z_y(2t)/(e^t-1)$, and $F b\le b$. By (1), (14) and (15),

$$A-FA,\quad H-FH,\quad H-FS,\quad F(S-H)
   \quad\text{are all}\quad\preceq b(2n/3). \tag{25}$$

In particular each is $O((n+1)^{-1/2}b(n))$ by (6). Their transforms divided by $R(t)$ are $O(t^{1/4})$ as $t\downarrow0$. Indeed the terms with $n\ge t^{-1/2}$ already give this bound. The rest cost $O(D(t^{-1/2}))$, negligible compared to $R(t)\ge 2e^{-1}D(1/t)$ by (7).

It follows for $y=A,H$ that $Z_y(t)/R(t)-Z_y(2t)/R(2t)=O(t^{1/4})$. The estimate for $F(S-H)$ gives $(Z_S(2t)-Z_H(2t))/R(2t)=O(t^{1/4})$. These errors sum uniformly on any bounded interval of starting phases $x$, proving existence and continuity. Periodicity follows by shifting the index, and $A\ge b$ gives $a\ge1/2$.

## 2. Iterating the free sum

Let $L=\lfloor\log_2 n-(\log n)^{1/5}\rfloor$ and take $n$ large. From (25),

$$A(n)=(F^L A)(n)+o(b(n)),\qquad
H(n)=(F^L S)(n)+o(b(n)),\qquad
b(n)=(F^L b)(n)+o(b(n)). \tag{26}$$

To justify this, expand by telescoping. For the second formula use $H-FH$ for the first $L-1$ errors and $H-FS$ for the last one. For the third the only error before iteration is at zero. Each error $e$ has $|e(m)|\le C(m+1)^{-1/2}b(m)$. Its part at $m>(\log n)^8$ costs at most $C(\log n)^{-4}b(n)$ after any number of iterations, by positivity. This is sufficient even after summing $L$ times.

For the rest, the term without iteration vanishes. For $1\le l\le L$, the coefficient of $y(m)$ in $(F^l y)(n)$ counts solutions of

$$n=2^l m+x_0+2x_1+\cdots+2^{l-1}x_{l-1},\qquad x_i\ge1.$$

The same unit-box argument as in (6) bounds this above by

$$V_{l-1}(n)=\frac{n^{l-1}}{(l-1)!\,2^{(l-1)l/2}}.$$

This is at most $b(n)\exp(-c(\log n)^{2/5})$ for an absolute $c>0$. In fact $l-1$ is at least $\tfrac12(\log n)^{1/5}$ positions below the maximum in (6) for large $n$, and the successive ratios decrease at least by a factor of two. The remaining factor $O(L D((\log n)^8))$ is $\exp(O((\log\log n)^2))$ by (7), proving (26).

## 3. From the simplex to an exponential

Set $d=L-1$ and $t=d\,2^L/n$. Then $t\to0$, and $\log(1/t)=O((\log n)^{1/5})$. For $y=A,S,b$ we have

$$(F^L y)(n)=V_d(n)\big(Z_y(t)+o(R(t))\big). \tag{27}$$

Indeed the coefficient just counted, divided by $V_d(n)$, lies between

$$\left(1-\frac{2^L m+2^L-1}{n}\right)_+^d
   \quad\text{and}\quad
\left(1-\frac{2^L m}{n}\right)_+^d\le e^{-tm}.$$

For the lower bound eliminate $x_0$, translate the other $x_i$ by one and use the simplex contained in the union of boxes. For the upper bound the union is contained in the larger simplex. The absolute difference from $e^{-tm}$ is

$$O\!\left(e^{-tm}\left(t+\frac{(1+tm)^2}{d}\right)\right).$$

For $(tm+t)/d\le 1/2$, use $\log(1-u)\ge-u-u^2$ for $0\le u\le1/2$ in the lower bound and $1-e^{-v}\le v$ for $v\ge0$. Otherwise the estimate is immediate.

We need a bound for the absolute weights. By (9) with $j=1$ and summation by parts,

$$Z_{|y|}(t)\ll(1+\log(1/t))R(t)\qquad(0<t<1/2).$$

In detail, the cumulative sums of $|y|$ are at most $C(1+\log(N+1))D(N)$. In the transform of these sums, the range $N\le t^{-2}$ gives the stated bound after multiplication by $1-e^{-t}$. For $N>t^{-2}$ use (7) and $tN>\sqrt N$ to bound the tail by a summable exponential in $\sqrt N$.

On $tm\le 6\log(1/t)$, the total error after dividing by $V_d(n)R(t)$ is therefore at most

$$O\!\left(t\log(1/t)+\frac{(1+\log(1/t))^3}{d}\right)=o(1).$$

The complementary range costs at most $t^3 Z_{|y|}(t/2)/R(t)=o(1)$ since $R(t/2)/R(t)=1/(e^{t/2}-1)$. This proves (27).

## 4. The phase

Apply (26) and (27) first to $b$, for which $Z_b(t)/R(t)\to1/2$. Hence $V_d(n)R(t)\sim2b(n)$. Applying the same formulas to $A$ and $H$ gives (23), since

$$\log_2(1/t)=\log_2(n/d)-L=\theta_n-L+o(1)$$

and the convergence to the two periodic functions is uniform in the phase. For the equivalence with (4), continuity and compactness give one direction. For the other, $\theta_n$ increases to infinity with increments tending to zero, so every phase is approached along some subsequence. The same remains true if one restricts $n$ to either parity.

Consequently (2) also gives

$$\frac{G_A(k)}{6b(\lfloor k/4\rfloor)}=
\begin{cases}
s(\theta_k)+o(1),&k\text{ even},\\
a(\theta_k)-s(\theta_k)+o(1),&k\text{ odd}.
\end{cases}$$

Here we used $\theta_{\lfloor k/4\rfloor}=\theta_k-2+o(1)$. See [the next part](sign/README.md) for a proposed proof of the signs using interval arithmetic and a separate tail estimate.
