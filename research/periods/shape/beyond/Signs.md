# Continuing the two sign estimates and bounding the moving cutoff

We use the [fifth moment estimate](Height.md). As there, write $m,h$ for the total and number of gaps in a list $L$, let
$$
\Phi(y)=\sum_{j\ge0}\frac{y^j}{j!\,2^{\binom j2}},
\quad g(y)=\max(1,(y/2^{96})^{1/8}),
\quad M_j(y)=2^{7+8j}g(y).
$$
Thus the sum of $(h+9)^j$ over lists of total at most $y$ is at most $M_j(y)\Phi(y)$ for $j\le5$.

## 1. Forced lists

A nonempty list is forced if its leading gap is at most the sum of all subsequent gaps. At every real $y\ge0$,
$$
U(y)=\sum_{\substack{L\ {\rm forced}\\ m\le y}} (h+1)
 \ \le\ 4 M_2(y)\Phi(2y/3). \tag{1}
$$
Through $2^{16}$ use the bound with $M_1(y)\Phi(y)$. The ratio $\Phi(y)/\Phi(2y/3)$ is nondecreasing by logarithmic convexity in logarithmic coordinates and is below 160 at $2^{16}$.

For greater $y$ use [the run estimates](Height.md#1-scale-and-run-estimates). Remove a run of size $l$, now using $h$ for the old height. A switch has at most $h$ choices and gives
$$
h(h+l+1)\le z(h+9)^2,\qquad z=(l+2)/3,\quad l\ge1.
$$
The length cutoff is $(2y/3)/z$. For a fresh run here $l\ge2$. Use $h+l+1\le z(h+9)$ with $z=(l+1)/3$ and integrate the fresh excess. This costs at most $z M_1(y)\Phi((2y/3)/z)$, since $(l+1)/(2l)\le1$. Both sums use $z=1,4/3,5/3,\ldots$ up to $l\le y$. The chord with $q=4$ gives decay $z^{-4}$ in $\Phi$. Thus the two sums together have multiplier at most $(1+3/2)(M_2+M_1)\le4M_2$, as claimed.

## 2. Cumulative signs at all large lengths

For the set $B_L$ of all borders, including zero and the total, put
$$
\sigma(L)=\sum_{v\in B_L}(-1)^v,\quad
C_+(n)=\sum_{m\le n}\sigma(L),\qquad
C_-(n)=\sum_{m\le n}(1-\sigma(L)).
$$
The sums are over all legal lists, including the empty list. The [finite calculation](../discrete/Finite.md) gives $C_\pm\ge0$ through $2^{60}$, and [the table](../discrete/bounds.tsv) gives
$$
 C_\pm(n)\ge 1.1\Phi(n+2)\quad(2^{32}\le n\le 2^{60},\ n\text{ integral}).
$$
We show that the same bound with constant **one** holds at all integers $n\ge2^{32}$.

Write $P(n)=\Phi(n+2)$, $T(n)$ for the cumulative number of lists, and $Ff(n)=\sum_{i=0}^{n-1} f(\lfloor i/2\rfloor)$. At a free extension, $\sigma$ changes by the sign of the new length. For fixed old list of length $m$ these signs alternate over $2m+1,\ldots,n$. For the empty list and forced lists a negative contribution costs at most one and $U(n)$, respectively. Hence
$$
C_\pm(n)\ge FC_\pm(n)-1-T(n/2)-U(n).
$$
Suppose the lower multiplier on $P$ from $2^{32}$ through $2^j$ is $c\in[1,1.1]$, with $j\ge60$. At $2^j<n\le2^{j+1}$, discard the terms of $F$ with $i<2^{33}$, which are nonnegative. Using $P'(z)\le P(\lfloor i/2\rfloor)$ for $i\le z\le i+1$ gives
$$
 FC_\pm(n)\ge c\left(P(n)-P(2^{33})\right).
$$

Put $x=\log_2 n$, $A=x-\log_2(x+2)$. Divide the errors by $P(n)$. The initial term $1+cP(2^{33})$ is at most $3\Phi(n/2)$ before division. The two chords in [the height estimate](Height.md) and (1) show that the total normalized error is at most
$$
(3+2^7 g(n))2^{-A} + 2^{25}g(n)(3/2)^{-A}
 \ \le\ 0.013\,2^{-0.4(x-60)}.
$$
For the last inequality use $A(60)>54$, $A'(x)>0.97$, $g(n)\le 2^{(x-60)/8}$ and $\log_2(3/2)>0.58$. At $x=60$ use $2^{25-54\cdot0.58}<0.0126$. The sum of the bounds $0.013\,2^{-0.4(j-60)}$ over $j\ge60$ is below $0.06$. This proves the claim by induction and in particular supplies the constant $0.938$ used in [the comparison through $2^{96}$](../range/Differences.md).

## 3. Cost of changing a cutoff

For $k\ge2^{96}$, let $x=\log_2 k$, $A=x-3-\log_2 x$, $I=\lfloor x/3\rfloor$. The main term of [the difference argument](../range/Differences.md#1-the-main-term) uses
$$
Q(Y)=\sum_L\sum_{v\in B_L}(-1)^v{\bf1}_{8m-v\le Y},\qquad
Y=k-6,\ k-10,\ k-14.
$$
We bound $|Q(Y)-C_+(Y/8)|$ in units of $\Phi(k/8)$. The only terms have $8m-v\le Y<8m$, so $v>0$. As in [the finite calculation](../range/Differences.md#2-the-moving-boundary), remove free first gaps while the marked border is proper, stopping no later than $I$ removals. At depth $i$,
$$
m=2^i b+\sum_{j=0}^{i-1}2^j y_j,\quad y_j\ge1,\qquad
a_i b+\sum_{j=0}^{i-1}8\cdot2^j y_j\le Y,\qquad a_i=8\cdot2^i-1.
$$
Here $b$ is the residual length and $v\le b$. Any choices of positive excesses give free gaps, so holding the excesses fixed puts no further condition on the residual list. For $8\le\beta\le16$ we have
$$
\Phi(k/\beta)/\Phi(k/8)\le(\beta/8)^{-A}.
$$
Use the chord to $k/16$ and $d(k/8)\le x-1$. In all the following bounds use the moment multipliers at $k$.

For each $i<I$ there are two ways to stop.

* On a free list with $v=b$, at fixed excesses the eligible values of $b>0$ form an interval. The free counts at these lengths are nondecreasing. The alternating sum is bounded by $T$ at half the upper endpoint. The [integration rule](../range/Prices.md#1-a-normalized-bound-for-each-dilation) with initial coefficient $2a_i$ gives effective scale $\beta=2a_i/2^i\in[14,16]$ and multiplier $(\beta/8)^i$. Summing this part over all $i<I$ costs at most $2^7 g(k)2^{x/3-0.8A}$.
* On forced lists, count all marks with (1). Apply the integration rule with initial coefficient $3a_i/2$, effective scale $\beta=12-3/2^{i+1}$ and multiplier $(\beta/8)^i$. The cost at this depth is at most $2^{25}g(k)(3/2)^i(\beta/8)^{-A}$. For $i=0$, $1\le i\le3$ and $4\le i<I$ use $\log_2(\beta/8)$ at least $0.39,0.49,0.57$, respectively. Summing the geometric factors gives at most
  $$
  2^{25}g(k)\left(2^{-0.39A}+9\cdot 2^{-0.49A}
      +2\cdot 2^{0.586 x/3-0.57A}\right).
  $$

At $i=I$, use every mark of every residual list. Holding the mark, list and other excesses fixed, there are at most $1+v/8\le1+k/(8a_I)$ possibilities for $y_0$ by the interval condition. Drop its term from the length restriction. There are $I-1$ integrations, with outside factor $16^{-(I-1)}$ and effective scale $\beta=a_I/2^{I-1}=16-2^{1-I}$. Since $I\ge32$, $\log_2(\beta/8)>0.99$. The remaining term costs at most
$$
2^{15}g(k)(1+2^{2x/3}/28)\,2^{-0.99A}.
$$
Here $a_I\ge7\cdot2^I$ and $2^I\ge2^{x/3}/2$.

The three bounds decrease with $x$ since $A'>0.98$. At $x=96$ we can replace $A$ by 86. The sum is below $0.07$ for one cutoff and hence below $0.21$ for all three. [The verification script](verify.py) checks the numerical inequalities using rational upper bounds.
