# An explicit cutoff for A373421

Let $P(k)=k(3k-1)/2$. Every integer greater than

$$
P\left(665\cdot 2^{1255}\cdot3^{10348}\right)
$$

is a practical number plus an ordinary pentagonal number. In particular this holds for every $n\ge10^{10636}$. See [the formal theorem](Explicit.lean). This makes the argument effective. The bound leaves an enormous finite interval above the conjectured maximum of 2671.

Use sections 1 to 5 of the [finiteness proof](Proof.md). Suppose a positive integer $n$ has no representation. Let $K$ be the first index with $P(K)\ge n$. Assume $K\ge 2^{200}3^{67}$. Take $B$ maximal with $2^{200}3^B\le K$. For each offset $X,Y$ let $d,e$ be the stable remainders from those sections.

The first improvement is to prove $K\le665\max(d,e)$. This is much stronger than the elementary lower bound $\max(d,e)\ge 3^B$. The second is a quantitative estimate on the gaps between smooth numbers.

## 1. Controlling the last 126 steps

Write $w=3^B$, $Q=2^{200}$. We have $Q\le K/w<3Q$. Take the interval $L\le K/w<H$ with

$$
L=kQ/8,\quad H=(k+1)Q/8,\qquad 8\le k\le23.
$$

Normalize the offsets to $Z=\lfloor X/w\rfloor$ and $Z'=\lfloor Y/w\rfloor$. Since $X$ and $Y$ agree modulo $w3^{126}$, the quotients agree modulo $3^{126}$. They have opposite parity because the discarded remainders are equal and the original offsets have opposite parity.

Suppose $665d<K$ and $665e<K$. Set $p_0$ to the largest power of two at most $L$. We have $d,wH/665<wp_0$ and likewise for $e$. The period at $B$ from section 5 of the finiteness proof is at least $K$, so $wp_0$ divides it. Thus both $Z$ and $Z'$ have remainder at most $\lfloor H/665\rfloor$ modulo $p_0$.

For $1\le i\le126$ choose the smallest $a\ge2$ for which

$$
p_i=2^a3^i,\qquad H^2\le c(a)p_i^2,\qquad
c(a)=\frac{121(2^a-1)}{243\cdot 2^a}.
$$

Here $wp_i=2m$ with $m=2^{a-1}3^{B+i}$. We have $\sigma(m)\ge6c(a)m$ by using the exact divisor sum of $2^{a-1}$ and scaling the divisors of $3^4$. This remains valid for $a=2$. As $n\le3K^2/2\le m\sigma(m)$, the argument of section 4 of the finiteness proof gives

$$
Z\bmod p_i\le p_i-L.
$$

For $1\le j\le\min(4,a-2)$, use $t=p_i/2^j$ and

$$
D=\min\left(L,\left\lfloor\frac{c(a-j)t^2}{2H}\right\rfloor\right).
$$

At modulus $m'=wt/2$ the divisor sum bound gives $3KwD\le m'\sigma(m')$. As in the earlier proof this forces $Z\bmod t\le t-D$. The same inequalities hold for $Z'$.

Propagate sets of possible remainders forward as in the [99-period calculation](Proof.md#3-a-finite-calculation-with-99-periods). For every step $g=p_i/3$ divides $p_{i-1}$ and $p_i$ and both are at most $4g$. These are checked integer inequalities for all 16 choices of $k$.

At $i=126$ the period is an even multiple of $T=3^{126}$ and is at most $8T$. The two remainders must therefore differ in absolute value by $T,3T,5T$ or $7T$. For each of the 16 intervals the final set is disjoint from all four translates.

* [TerminalGrid.lean](TerminalGrid.lean) checks the finite facts on blocks of width $2^{187}$, rounded outwards. [TerminalResidues.lean](TerminalResidues.lean) verifies the propagation and excludes the four distances.
* [TerminalCap.lean](TerminalCap.lean) proves the divisor sum estimates. [TerminalBridge.lean](TerminalBridge.lean) verifies that a failed representation forces the calculated inequalities.
* [terminal.py](terminal.py) independently checks the 64 disjointness tests using exact closed intervals. The smallest distance between a set and one of its translates exceeds $0.000274Q$.

This proves the stronger separation. Choose the larger stable remainder and denote it by $d$. Then $2d<K\le665d$.

## 2. A smooth number immediately above the remainder

Put $D_0=2^{1255}3^{10348}$. For any $d\ge D_0$ choose the largest number

$$
u=2^{a+1}3^b\le d,\qquad a\ge200,\quad b\ge67.
$$

If $a\ge1254$, replace a factor $2^{1054}$ by $3^{665}$. If $b\ge10348$, we can instead replace a factor $3^{10281}$ by $2^{16295}$. Each replacement preserves the lower bounds on both exponents. Direct integer comparisons give

$$
1<\frac{3^{665}}{2^{1054}}\le\frac{2721}{2720},
\qquad
1<\frac{2^{16295}}{3^{10281}}\le\frac{2721}{2720}.
$$

If neither replacement were available then $2u\le D_0\le d$, contradicting maximality. Thus some replacement is available. Its result $2m$ satisfies

$$
d<2m,\qquad 2720(2m-d)\le d.
$$

The argument uses only integer powers. See [Spacing.lean](Spacing.lean).

## 3. Closing the argument

For $n>P(665D_0)$ we have $K>665D_0$ and hence $d>D_0$. We now have $2m\le 2d<K$. The exponent bounds ensure that the stable remainder descends to the period $2m$, exactly as in section 6 of the [finiteness proof](Proof.md#6-a-final-period). Since

$$
50K(2m-d)\le\frac{50\cdot665}{2720}d^2
<\frac{50\cdot665\cdot4}{2720}m^2\le49m^2,
$$

the index $K-(2m-d)$ gives a representation. This contradicts the assumption of failure. [Explicit.lean](Explicit.lean) combines the lemmas and checks the comparison with the stated power of ten.
