# Practical numbers and quadratic sequences

We use the [local theorem for three primes](Rigidity.md) to give a sufficient condition for a quadratic sequence added to the practical numbers to cover an entire tail of the positive integers.

## 1. The criterion

Let $A>B\ge0$ be integers and $f(u)=u(Au-B)$ for $u\ge0$. Let $p,q,r$ be three distinct primes, $R=pqr$, and $w$ a fixed positive integer. Assume for every $a\ge0$ that

* $wp^a$ is practical,
* $f$ takes every residue class modulo $wp^a$.

**Theorem.** There exists $T$ such that every integer $n\ge T$ satisfying
$$
\text{for every }a\ge0\text{ there is an }X\ge0\text{ with } f(X)\equiv n\pmod{wR^a}
$$
can be written $n=y+f(k)$ with $y$ practical and $k\ge0$.

The threshold is uniform over inputs satisfying the congruences, even when other inputs have no roots. The Lean theorem [quadratic_tail](Results.lean) combines the [arithmetic reduction](Finiteness.lean) with the [local theorem](Amplification.lean).

We use the elementary multiplication rule that if $m$ is practical and $1\le t\le \sigma(m)+1$, then $mt$ is practical, where $\sigma$ is the sum of the positive divisors. This is Margenstern's lemma, given as Lemma 4 in [Somu and Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) and proved in the [upstream reduction](../../reductions/oeis-a373634.R2.lean) used here.

## 2. A missing representation excludes an interval

Suppose the assertion fails for a large $n$ satisfying the congruences. Let $K$ be the least index with $f(K)\ge n$. The function $f$ increases strictly. Take a root $X$ modulo a sufficiently large $wR^a$. Only finitely many divisors of this modulus will be used for a given $K$, and we specify the exponent below.

For any practical divisor $m$ of that modulus we must have $\mathcal M(2A,K,X,m)$ as defined in [Rigidity.md](Rigidity.md#1-statement). Indeed if $0<h\le K$, $2AKh\le m^2$ and $X+h\equiv K\bmod m$, then $k=K-h$ has
$$
0<n-f(k)\le f(K)-f(k)\le 2AKh\le m^2,\qquad m\mid n-f(k).
$$
Thus $n-f(k)$ is practical by the multiplication rule, a contradiction. See [Quadratic.lean](Quadratic.lean).

## 3. Find a common integer for the full band

Apply the local theorem with $C=2A$ and take the resulting $D,N$. Put
$$
H=wR^R R^N,\qquad a=R+2N+2K .
$$
Take the root $X$ at this exponent $a$. Consider all $m=Ht$ with $t\mid R^{2K}$ and
$$
m\le K<Rm .
$$
For $0\le i\le N$ and $b\mid R^N$, the modulus $(m/b)R^i$ divides $wR^a$ and is a multiple of $wR^R$. It is practical. Start at $wp^R$, which is practical and at least $R$. All remaining prime factors are at most $R$, so they can be appended one by one. [Smooth.lean](Smooth.lean) therefore supplies the local theorem's hypotheses. For every such $m$ take $Y_m$ with
$$
Y_m\equiv DX\pmod m,\qquad |Y_m-DK|<K/(2R^2).
$$
If two of these moduli have a common divisor greater than $K/R^2$, the two corresponding integers agree. Their difference is divisible by that common divisor and smaller in magnitude.

We only need three particular moduli. Suppose $K\ge H$. For each $v\in\{p,q,r\}$ put
$$
P_v=v^{\lfloor\log_v(K/H)\rfloor}.
$$
Connect $HP_p$ to $HP_q$ using the following sequence. At $i=0,\ldots,\lfloor\log_q(K/H)\rfloor$ take $Hq^ip^{j_i}$ with $j_i$ maximal subject to the modulus being at most $K$. Each modulus is greater than $K/p$, and the exponents $j_i$ are nonincreasing. The common divisor $Hq^ip^{j_{i+1}}$ of two neighbors is the second modulus divided by $q$, hence greater than $K/(pq)$. The last modulus is a multiple of $HP_q$. All the exponents used are at most $K$. The same argument connects $HP_p$ to $HP_r$.

Thus a single $Y$ works for the three chosen moduli, giving
$$
Y\equiv DX\pmod M,\qquad M=P_pP_qP_r\mid R^K .
$$
Moreover $Y\le (D+1)K$ and $M>(K/(RH))^3$. The last bound is why three primes suffice for a quadratic. This is the content of [Linkage.lean](Linkage.lean) and [Anchor.lean](Anchor.lean).

## 4. The congruence becomes an equality

It follows that
$$
A Y^2\equiv nD^2+BDY\pmod M.
$$
Both sides are nonnegative and at most $C_1 K^2$ where
$$
C_1=A(D+1)^2+BD(D+1)+AD^2.
$$
Since $K$ tends to infinity with $n$, for $K>C_1(RH)^3$ both sides are smaller than $M$. Therefore
$$
A Y^2=nD^2+BDY.
$$

This gives a rational preimage $Y/D$ of $n$ with bounded denominator. It does not by itself give a positive practical summand. The next step is needed even when $Y/D$ is integral.

## 5. A fixed modulus with many divisors

Choose a finite set $S$ of primes larger than $D+w+p$ with $\sum_{\ell\in S}1/\ell\ge p^2 A$. This uses the divergence of the sum of prime reciprocals. Set $J=\prod_{\ell\in S}\ell$. The distinct divisors $J/\ell$ give
$$
\sigma(J)\ge p^2 A J.
$$
The equality from Section 4 supplies a root of $f(u)\equiv n\bmod J$ by taking $u\equiv Y/D\bmod J$.

Take $b$ maximal with $A(wp^bJ)^2\le n$ and put $m=wp^bJ$. For all sufficiently large $n$, $wp^b\ge J$. The multiplication rule makes $m$ practical, and the divisors $wp^b d$ with $d\mid J$ give $\sigma(m)\ge p^2 A m$. The Chinese remainder theorem and our surjectivity hypothesis give $0\le k<m$ with $f(k)\equiv n\bmod m$. Hence
$$
f(k)<A m^2\le n<p^2 A m^2,\qquad
1\le(n-f(k))/m\le\sigma(m).
$$
This gives the required positive practical summand and contradicts failure. The formal argument in [Finiteness.lean](Finiteness.lean) reuses the large prime block and abundant progression lemmas of [@jh005479-sudo's reduction](https://github.com/lefttosolve2/open-math-agents/pull/143629).

**Computable threshold.** A successful $D,N$ can be found by the [finite interval test](Rigidity.md#6-an-effective-version). After finding them we can enumerate primes to form $J$. A sufficient threshold is
$$
Z=H+C_1(RH)^3,\qquad
T=\max\{f(Z)+1,\ A(wJ)^2(p^2)^J\}.
$$
The first term forces $K>Z$. The second makes $b=J$ feasible in the maximization above, so $wp^b\ge p^J\ge J$. This explains how to compute a bound in principle. The size of the prime block alone makes this a poor way to search for the exact last exception.

## 6. Polygonal numbers

The ordinary $s$-gonal numbers are
$$
P_s(k)=k((s-2)k-(s-4))/2,\qquad k\ge0 .
$$
At a prime $\ell\mid A$ with $\ell\nmid B$, $f$ permutes the residue classes modulo every power of $\ell$. Indeed
$$
f(x)-f(y)=(x-y)(A(x+y)-B)
$$
and the second factor is a unit. The same proof works for any product of those prime powers. See [Roots.lean](Roots.lean) and [Polygonal.lean](Polygonal.lean).

**Odd $s$.** Suppose $s-2$ has distinct prime factors $q,r$. Take $p=2$, $w=1$ and $f(u)=P_s(2u)$, so $A=2(s-2)$, $B=s-4$. Then $R\mid A$ and $\gcd(B,R)=1$. The theorem applies to every large $n$ and even gives an even polygonal index.

**$s\equiv2\bmod4$.** Suppose $s-2$ has distinct odd prime factors $q,r$. Take $p=2$, $w=1$, $A=(s-2)/2$, $B=A-1$. Again $R\mid A$ and $\gcd(B,R)=1$. Now $f=P_s$.

**$s\equiv8\bmod12$.** Suppose $A=(s-2)/2$ has at least two distinct prime factors $q,r$ other than 3. It is odd and divisible by 3. Take $p=3$, $w=2$, $B=A-1$. Every $2\cdot3^a$ is practical by starting with 2 and appending factors of 3. We have the required permutation at all three odd primes, and $f(0)=0$, $f(1)=1$ cover the classes modulo 2. Combine by the Chinese remainder theorem.

Each of these cases gives finitely many exceptions. The argument does not identify the last exception.

## 7. Almost every candidate side count

Call $s$ a candidate if $s>3$ and $s$ is neither 0 nor 4 modulo 12. This is exactly the domain in [Somu and Tran's Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). If $s-2$ has two distinct prime factors at least 5, then every candidate falls under Section 6. Indeed a candidate divisible by 4 is necessarily 8 modulo 12, making 3 a third prime factor.

**Corollary.** For a proportion tending to one of the candidates $s<X$ as $X\to\infty$, there are only finitely many positive integers $n$ that fail to be a practical number plus an ordinary $s$-gonal number.

Here is the counting argument. Fix any positive integer $k$. Choose two disjoint finite blocks of primes, each prime at least 5, with reciprocal sum at least $4k$ in each block. This is possible by divergence of the prime reciprocal sum. For either block of product $P$ we have
$$
\frac{P}{\varphi(P)}
=\prod_{p\mid P}\left(1+\frac{1}{p-1}\right)
\ge 1+\sum_{p\mid P}\frac{1}{p}
\ge 4k.
$$
Among $3<s<X$, the number with $s-2$ coprime to $P$ is at most $(\lfloor X/P\rfloor+1)\varphi(P)$, which is at most $X/(2k)$ once $X\ge P$. For $X$ at least both block products, at most $X/k$ side counts miss one block or the other. All remaining side counts have the two prime factors. Since at least $X/4$ side counts below $X$ are candidates for $X\ge12$ (count odd integers starting at 5), replacing $k$ by $4k$ gives the relative bound $1/k$.

[Sieve.lean](Sieve.lean) and [Density.lean](Density.lean) prove the counting estimate unconditionally. [Results.lean](Results.lean) supplies the proved local theorem and [Statement.lean](Statement.lean) expresses the conclusion as finiteness of the actual exception set. The order of quantifiers matters. We count side counts $s$, and for each one covered, the threshold for $n$ can depend on $s$. No uniform bound in $s$ is claimed.

## 8. A restriction for 11-gonal numbers

For $s=11$ put $f(u)=P_{11}(2u)=18u^2-7u$. Primes 2 and 3 are available unconditionally. Fix any prime $\ell\ge5$. When $72n+49$ is a nonzero square modulo $\ell$, a square root lifts to every power $\ell^a$. For example, given $z^2\equiv d\bmod\ell^a$ with $\ell\nmid 2z$, solve $2zy\equiv z^2+d\bmod\ell^{a+1}$. The identity $(z^2+d)^2-4z^2d=(z^2-d)^2$ gives $y^2\equiv d\bmod\ell^{a+1}$ for $a\ge1$.

More generally write $72n+49=\ell^v d$ with $\ell\nmid d$. When $v$ is even and $d$ is a square modulo $\ell$, multiply the lifted roots of $d$ by $\ell^{v/2}$. This yields roots of $72n+49$ to every precision, with no bound on $v$ needed.

Since $72f(u)+49=(36u-7)^2$, the lifted root gives a preimage modulo $\ell^a$. This supplies the third prime. Consequently for **each fixed** $\ell\ge5$ all sufficiently large exceptions have $72n+49$ with either **odd** valuation $v$ or **nonsquare** unit part $d$ modulo $\ell$. In particular it cannot be a nonzero square modulo $\ell$. The threshold depends on the prime. This does not rule out a sequence of exceptions whose first suitable prime tends to infinity. See [SplitRoot.lean](SplitRoot.lean), [Eleven.lean](Eleven.lean) and the unconditional theorem [eleven_tail](Results.lean).

## 9. The exact proportion among all side counts

For $s>3$, let $E_s$ be the set of positive integers that cannot be written as a practical number plus $P_s(k)$ with $k\ge0$. Put
$$
G(X)=\#\{s:3<s<X,\ E_s\text{ finite}\}.
$$
Then
$$
\lim_{X\to\infty}\frac{G(X)}{X}=\frac56 .
$$

The upper bound uses Proposition 12(a) of [Somu and Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The [upstream formalization](../../reductions/oeis-a373634.R2.lean) gives at least $t^2-8t$ failed representations among the inputs from zero through $12t^2-1$ whenever $s$ is 0 or 4 modulo 12. These classes cannot have finite exception sets.

For the lower bound, let $A(X)$ count all integers from zero through $X-1$ outside those two residue classes. Each complete block of 12 contributes 10, so $|6A(X)-5X|\le60$. Requiring $s>3$ removes at most four values. For each positive $k$, Section 7 bounds the remaining losses by $X/k$ for all sufficiently large $X$. In particular, once $X\ge84k$ and the Section 7 bound holds,
$$
k\,|6G(X)-5X|\le7X.
$$
This proves the limit. The result does not identify which individual candidates, if any, fail the conjecture.

[Statement.lean](Statement.lean) checks the exact polygonal identity used in the definition of $E_s$. [Proportion.lean](Proportion.lean) proves equivalence with the eventual representation property, the two-sided estimate and the limit.
