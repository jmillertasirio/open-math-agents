# Four switches suffice at larger lengths

Continue the [proper-border argument](Proper.md). In this part the cumulative upper moments from [the finite induction](Finite.md) are used only up to $2^{60}$. Beyond there use the earlier [real-variable bounds](../sign/Tail.md).

## 1. A common estimate

Fix a length $n$. We bound the cost from lists whose first gap is forced. Starting at the front, stop when a fresh run has been removed or when four switched runs have been removed. Thus the number $j$ of switched runs is between zero and four. Write $k_1,\ldots,k_j$ for their sizes, in the order in which they would be restored to the residual list. For $j<4$ also restore a fresh run of size $k_0$ first. If $j=0$ then $k_0\ge2$. In all other cases sizes are at least one.

Put $p=\min(j,3)$, $K=\sum k_i$ and

$$z=\prod_{i=1}^j\left(1+\frac{k_i-1}{6}\right)
  \begin{cases}
     (k_0+1)/3& j=0,\\
     (k_0+1)/2& 1\le j\le3,\\
     1&j=4.
  \end{cases}$$

For the residual list $L$ of length $m$ and height $h$ we have

$$m\le \frac n{\lambda_j z},\qquad 1\le z\le n,\qquad K\le6z,\qquad
(\lambda_0,\ldots,\lambda_4)=(3,3,5,8,13/2).\tag{1}$$

Here is a proof of the first bound. At a switch of size $k$ above length $x$, the new length is greater than
$$x+y+(k-1)x/2,$$
where $y$ is the length preceding the previous switched run, or $x/2$ for the first switch. Indeed the new gap exceeds $x/2$ and also exceeds $x-q$ where $q$ is the previous first gap. When there is a previous switched run, $x-q\ge y$. Thus for the pair $(x,y)$ we may iterate the nonnegative matrices

$$M(k)=\begin{pmatrix}1+(k-1)/2&1\\1&0\end{pmatrix}.$$

In the first coordinate of the product, changing any $M(1)$ to $M(k)$ multiplies the result by at least $1+(k-1)/6$. The row on the left and column on the right have first entry at least the second, since the initial row is $(1,0)$, the initial column is proportional to $(1,1/2)^T$ and the matrices preserve that order. For a row $(a,b)$ and column $(c,d)^T$ of this kind, $ac+ad+bc\le3ac$. With all $k=1$ the growth factors for zero through four switches are $1,3/2,5/2,4,13/2$. For $j<4$ start them at $(k_0+1)m+k_0 x_0$ with integer excess $x_0\ge1$. This proves the length bound, and even for $m=0$ gives $n\ge z$, since the starting size is at least $k_0$. For $j=4$ the residual is nonempty. Finally $z\ge 1+\sum(k_i-k_i^{\min})/6$ by expanding the product, and the sum of the minimum sizes is at most four.

The number of possible extensions of $L$ for fixed sizes is at most $(h+K)^p$. For $j<4$ record a prefix position at every switch. With these positions fixed, the output length increases strictly in the fresh excess. For $j=4$ record positions at the first three switches in the restoration order. The last gap is then determined by the output length and its multiplicity. All positions use at most $h+K$ choices. The new proper sign differs from the full sign of $L$ by $K-1$ signed terms. Thus the total cost for fixed sizes is bounded by

$$z^{p+1}\sum_{|L|\le n/(\lambda_j z)}
     (h+6)^p(L_\eta(L)+6).\tag{2}$$

This argument uses a fixed length even when the right side is evaluated at a common upper endpoint.

## 2. Finite range

[LargeSteps.hpp](LargeSteps.hpp) uses (2) for $2^{30}<n\le 2^{60}$. For $z<4$ enumerate the integer numerators of the products with denominators $3,12,72,432,1296$ respectively. For $Z\le z<2Z$, $Z=4,8,16,\ldots$ through $n$, the number of tuples is at most $b(2Z)^{p+1}$ with $b$ the corresponding denominator. Indeed each individual factor is below $2Z$, giving at most its own denominator times $2Z$ choices. Use $2Z$ for the multiplier and $Z$ for the length restriction. Evaluate the moments in the binomial basis by $p$ multiplications by $h+6$. The [comparison with the free term](Proper.md) finishes this range.

## 3. Infinite range

Let $n>2^{60}$. Choose $r$ minimal with $r2^r\ge n/2$ and put $t=r/n$. Thus $r\ge54$, $t<2^{-54}$ and $r<\log_2(1/t)+1$, using
$2^{-r-1}\le t<2^{-r}r/(r-1)$. For $r=54$ the bound on $t$ also uses $n>2^{60}$.

Recall $P(x)=\Phi(x+2)$, and write $R$ as in the [cumulative continuation](Tail.md). By the proof of its inequality (4) applied at $n/2$, using the terms of orders $r-1,r,r+1$ in $\Phi(n/2)$,

$$\frac{e^{tn}R(2t)}{\Phi(n/2)}\le 6\sqrt r,\qquad R(2t)=(e^t-1)R(t)\ge t R(t).$$

In (2) use $(h+6)^p(L_\eta+6)\le(h+32)^a$ where $a=p+1$. Put $u=\lambda_j zt$. First take $u\le1$ and use $e^{tn-um}\ge1$ on the range in (2). Divide by $\Phi(n/2)$. For each tuple we get at most

$$6\sqrt r\, z^a U_a(u)\frac{R(u)}{t R(t)},\qquad
U_a(u)=\frac{1}{R(u)}\sum_L(h+32)^a e^{-u|L|}.\tag{3}$$

For $v=\lambda_j t$ and $v\le u\le1$, convexity of $\log R$ in $\log u$ gives

$$\frac{R(u)}{R(t)}\le z^{-24}\frac{R(v)}{R(t)}
 \le z^{-24}c_j t^{\beta_j},$$
$$(c_0,\ldots,c_4)=(2,2,5,9,7),\qquad
(\beta_0,\ldots,\beta_4)=(1.58,1.58,2.32,3,2.70).$$

For the first inequality the slope of the chord from $v$ to 1 in logarithmic coordinates is at most $-24$. Use $v\le2^{-51}$, $R(1)<10$ and $R(v)\ge2^{-780}v^{-40}$ from the first forty factors. The second inequality follows by (2) of [the cumulative continuation](Tail.md) at each of the five scale factors. In summing (3) the factor $z^{a-24}$ costs at most

$$\left(1+\frac3{19}\right)\left(1+\frac6{19}\right)^j
\le D_j,\qquad D_0=D_1=1.6,\quad D_2=D_3=D_4=3.6.$$

Indeed the exponent is at most $-20$ and each sum over a single factor is bounded by its first term plus an integral.

Put $t_*=2^{-76}$. For $t_*\le u\le1$ the [finite check](../sign/Finite.cpp) gives $U_2\le10^6$ and $U_4\le10^{12}$ throughout. For $t<t_*$ and $t\le u\le1$ we have, writing $q=\max(0,a-2)$,

$$U_a(u)\le10^8(t_*/t)^{0.32}\left(\frac{90}{\sqrt{u}}\right)^q e^{q^2/10}.\tag{4}$$

For $u<t_*$ use the bound on $X$ from Section 3 of [the real-variable proof](../sign/Tail.md). Its extra weight is $\exp((5/2)\log^2 y)$ with $y=\max(1,h\sqrt u/48)$. Now $h+32\le 80y/\sqrt u$, and $y^q\exp(-(5/2)\log^2 y)\le \exp(q^2/10)$. For $u\ge t_*$ use the finite bounds above and $U_3\le\sqrt{U_2 U_4}$. The constants in (4) cover these bounds even at $u=1$.

For reference, here are upper bounds on the sum in (3) over all tuples with a given $j$ and $u\le1$.

| $j$ | $t\ge t_*$ | $t<t_*$ |
|---|---:|---:|
| 0 | 0.054 | 0.001 |
| 1 | 0.054 | 0.001 |
| 2 | 0.000001 | 0.000001 |
| 3 | 0.000001 | 0.000001 |
| 4 | 0.000001 | 0.025 |

To reproduce the first column put $x=54$ and $V=10^6$ for $a\le2$, $10^{12}$ otherwise. For the second put $x=76$ and
$V=10^8(90\cdot 2^{x/2}/\sqrt{\lambda_j})^q e^{q^2/10}$.
In both columns bound the sum by

$$6\sqrt{x+1}\,c_jD_j V\,2^{-x(\beta_j-1)}.$$

These endpoint substitutions hold because after including the powers in (4) the exponent of $t$ is at least $0.26$ in the second column and $0.58$ in the first. Multiplying by $\sqrt{\log_2(1/t)+1}$ still gives an increasing function of $t$ in these ranges. The displayed comparisons can use $e^{1/10}<1.106$ and $e^{4/10}<1.492$, then only rational powers of positive rational numbers.

For $u>1$ the length bound is $m<nt=r$. Including the empty list there are at most $2^r$ such lists by counting compositions. Each $k_i$ is at most $n$, so there are at most $5n^4$ tuples. Use $z\le n$ in (2). The cost before normalization is at most $5n^8 2^r(r+32)^4\le5n^{13}$, since $r\le\log_2 n$. The term of order 24 gives $\Phi(n/2)\ge n^{24}/(24!\,2^{300})$, so the normalized cost here is below $10^{-6}$.

Thus the total cost is smaller than $0.11\Phi(n/2)$. The [cumulative bound](Tail.md) gives $C_\eta(\lfloor(n-1)/2\rfloor)\ge0.938P(\lfloor(n-1)/2\rfloor)$ using a floor of one in the last finite octave and at the final free sum. This also applies when the argument is still in that last octave. Since $P(\lfloor(n-1)/2\rfloor)\ge\Phi(n/2)$, the proper sum on each side is strictly positive. This proves the infinite part of (1).
