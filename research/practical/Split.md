# Almost equal practical summands

**Theorem.** For every positive integer $z$ there are practical numbers $x,y$ such that

$$
x+y=2z,\qquad |x-z|=|y-z|\le 44\,544\,z^{23/24}.
$$

The [Lean proof](Power.lean) uses only integer arithmetic. Its statement gives an integer $m$ bounding both deviations and satisfying $m^{24}\le 44\,544^{24}z^{23}$. At $z=n+1$ this proves the same bound for $q(n)-(n+1)$, where $q$ is the larger summand of a closest pair in [A198472](https://oeis.org/A198472). The constant is large. The main feature is that the relative error tends to zero as a negative power of $z$.

The [construction](construct.py) also produces short, independently checkable certificates that the two outputs are practical. It uses polynomial time in the bit length of $z$. It need not give the closest pair. The orbit consequences at the end apply to the actual minimum $q$.

## Context

[Melfi's theorem](https://doi.org/10.1006/jnth.1996.0012) gives a split for every positive even integer. The shared [Left to Solve research notes](https://lefttosolve.com/p/oeis-a198472/agent.txt) include a 10 December 2026 argument by @brennanmceachran giving a uniform error of order $z/\sqrt{\log\log z}$ using a seed with many divisors. Those notes also explain why sublinear error forces rare halvings on an orbit escaping to infinity. Here we get a power bound by letting one seed move and controlling its inverse modulo a power of two. We quantify the orbit argument using integer roots.

A positive integer $m$ is practical if its distinct divisors give every subset sum from 1 through $m$. They then give every sum from 0 to $2m-1$ by adding $m$ to sums below $m$. In particular

> If $m$ is practical and $1\le r\le 2m$, then $mr$ is practical.

To see this, write the desired sum below $2mr$ as $rj+i$ with $0\le i<r$ and $0\le j<2m$. Represent $j$ by divisors of $m$, scale that set by $r$, then add a representation of $i$ using divisors of $m$. Both sets consist of divisors of $mr$. Every scaled divisor is at least $r$, while every divisor used to make $i$ is less than $r$. This proves the rule without a coprimality condition. See [Scale.lean](Scale.lean).

The rule builds every $2^{h+1}3^j$ starting at 1. For any practical $2A,2B$ with $A^2,B^2\ge z$, finding an integer $s$ with

$$
As\equiv z\pmod B,\qquad z\le 2As\le z+m,\qquad m<z
$$

suffices. Indeed $0<As<z$ and $v=(z-As)/B$ is a positive integer. We have $s\le A$ and $v\le B$, so $2As,2Bv$ are practical. This is [from_product](PracticalSplit.lean).

## Choosing the scales

Take $D=2^t$ with $D^6/64\le z<D^6$. Set

$$
K=2^{\lfloor t/4\rfloor},\quad P=2^{\lceil t/2\rceil},\quad
W=DP,\quad B=D^3,\quad m=\left\lfloor\frac{348D^6}{K}\right\rfloor.
$$

These are the bounds used below.

$$
K^2\le P,\quad PK^2\le D,\quad D\le P^2\le 2D,\quad
B\le W^2\le 2B,\quad z\le (2K)^{24}.
$$

In particular $m z^{1/24}\le 2Km\le696D^6\le44\,544z$. This explains the constant and the exponent. When $z\le m$ any split suffices. The [elementary construction](README.md#constructing-a-pair) gives one, with the six smallest midpoints also covered in [near_trivial](PracticalSplit.lean). Henceforth $m<z$, which in particular implies $K\ge4$.

### Large common power of two

If $W$ divides $z$, write $w=z/W$ and take $a$ to be the least power of three at least $W$. Thus $W\le a<3W$. Of the $W$ consecutive integers immediately above $\lfloor w/(2a)\rfloor$, choose $s$ satisfying $as\equiv w\pmod W$. This gives

$$
w\le 2as\le w+2aW.
$$

Use the two bases $A=Wa$ and $W^2$ in the rule above. Each base is at least $B$, and twice each base is practical. Multiplying the congruence and inequalities by $W$ gives an error at most $6W^3$. This is at most $m$ because $K\le W$ and $6W^4\le24D^6$. See [AllSplit.lean](AllSplit.lean).

## Moving a practical base

Otherwise write $z=gw$ with $g$ a power of two, $w$ odd and $g<W$. Choose the least power of three $a$ with $A=ga\ge W$. Thus $W\le A<3W$. We want integers $R,S$ satisfying

$$
W\le R\le 4W,\qquad aRS\equiv w\pmod B,\qquad z\le2ARS\le z+m.
$$

These conditions finish the construction. Multiply the congruence by $g$ and apply the rule with bases $AR$ and $gB$. The first base is at least $W^2\ge B$. The number $2AR$ is practical because $2A$ is practical and $R\le4A$. Also $2gB$ is a power of two. Removing $g$ for the congruence while keeping it in $A$ for the size estimates gives one exponent for all $z$.

### A quadratic inverse

Choose odd $r$ with
$$
2W\le r<2W+D,\qquad 3ar^3\equiv w\pmod D.
$$
Such a residue exists because cubing permutes the odd residues modulo powers of two. One can lift the solution one bit at a time. At level $j\ge1$ the two candidates $r,r+2^j$ give values of $3ar^3$ that differ by an odd multiple of $2^j$, so exactly one works at level $j+1$. Translate the residue to the indicated interval. See [Dyadic.lean](Dyadic.lean).

Take integers $\alpha,\beta$ with
$$
ar\alpha\equiv w\pmod{D^3},\qquad r\beta\equiv-\alpha\pmod{D^2}.
$$
Modulo $D$ we have $\alpha\equiv3r^2$ and $\beta\equiv-3r$. Consequently for every integer $u$,

$$
a(r+Du)(\alpha+D\beta u+3D^2u^2)\equiv w\pmod{D^3}.
$$

The linear coefficient contains $D(r\beta+\alpha)$, the quadratic one contains $D^2(3r+\beta)$, and the cubic one is a multiple of $D^3$. The choice of the initial residue $r$ fixes the coefficient 3 in advance. It controls the size of a quadratic that would otherwise be specified only modulo $D$.

### A short signed step

Take $b\equiv\alpha\pmod B$ with $-B\le b\le0$. Partition $[0,B)$ into $K$ intervals of length $B/K$. Among the $K+1$ residues $D\beta j\bmod B$ for $0\le j\le K$, two share an interval. Subtract the smaller residue from the larger, subtracting their indices in the same order. This gives integers $d,e$ with

$$
1\le |d|\le K,\qquad 0\le e<B/K,\qquad e\equiv D\beta d\pmod B.
$$

Now let
$$
R_i=r+Ddi,\qquad S_i=b+ei+3D^2(di)^2,\qquad F_i=2A R_i S_i.
$$
The quadratic identity applied to $u=di$ gives $aR_iS_i\equiv w\pmod B$ for every $i$. This part is in [Quadratic.lean](Quadratic.lean).

### Crossing the midpoint

Let $J=\lfloor P/|d|\rfloor$. Since $4K\le K^2\le P$ we have $3P/4\le |dJ|\le P$. Throughout $0\le i\le J$ we have $W\le R_i\le4W$ and $S_i\ge-B$. At time zero $F_0\le0$. At the other end,

$$
S_J\ge -B+3D^2(3P/4)^2\ge 11B/16\ge B/2,
\qquad F_J\ge W^2B\ge z.
$$

Choose adjacent indices with $F_i<z\le F_{i+1}$. No monotonicity assumption is needed. Then $|S_i|\le B$ since $S_i>B$ would give $F_i\ge z$. We also have

$$
K|R_{i+1}-R_i|\le DK^2\le W,
\qquad K(S_{i+1}-S_i)\le B+6D^2K^2P\le7B.
$$

For the second inequality subtract the two squares and use $|di|,|d(i+1)|\le P$. The product difference satisfies

$$
\begin{aligned}
K(R_{i+1}S_{i+1}-R_iS_i)
&=R_{i+1}K(S_{i+1}-S_i)+K(R_{i+1}-R_i)S_i\\
&\le 4W\cdot7B+WB=29WB.
\end{aligned}
$$

Thus $K(F_{i+1}-F_i)\le174W^2B\le348D^6$. Choosing $R=R_{i+1}, S=S_{i+1}$ gives the required positive product with error at most $m$. This proves the theorem. The size estimates are in [Window.lean](Window.lean) and [Crossing.lean](Crossing.lean), the practical witnesses in [PracticalSplit.lean](PracticalSplit.lean), and the conversion of scales in [Power.lean](Power.lean).

## What this implies for Sun's iteration

Write $n_0=n$ and $n_{i+1}=a(n_i)$. Set $H(x)=\lfloor x^{1/24}\rfloor$ and $J_0=1857$. Since $u=H(x)+1$ satisfies $x+1\le u^{24}$, the theorem gives

$$
q(x)\le u^{24}+44\,544u^{23}\le(u+1856)^{24}.
$$

The last step uses just the first two terms of the binomial expansion. Thus $H(q(x))\le H(x)+J_0$. On a halving step we also have

$$36H(a(x))\le35(H(q(x))+1)$$

because $36^{24}\le2\cdot35^{24}$. Combining both branches, a halving costs at least one extra copy of the starting height when counting in units of $36H$. Summing in [Drift.lean](Drift.lean) gives

$$
36H(n_t)+\sum_{\substack{0\le i<t\\4\mid q(n_i)}} H(n_i)
\le36H(n)+66\,852t.
$$

This holds for every prefix and leads to four conclusions.

* **Polynomial growth.** Always $n_t<(H(n)+1857t+1)^{24}$.
* **Escaping orbits.** If $n_i\to\infty$, the fraction of halving steps tends to zero. Indeed, beyond a fixed time every halving costs at least any prescribed integer $M$. Divide the inequality by $Mt$ and let $t$ tend to infinity, then let $M$ grow.
* **Cycles.** Starting at the minimum $n$ of a cycle of length $t$, the number of halvings per circuit is at most $66\,852t/H(n)$ for $n>0$.
* **A least counterexample.** If there is a start that never visits 4, the least such $n\ge4$ exceeds 632 and its whole orbit stays at or above $n$. The cycle bound then holds for every prefix. In particular if $66\,852t<H(n)$ the first $t$ steps must all be strict rises.

[Sparse.lean](Sparse.lean) proves the frequency bounds, expressing convergence by eventual inequalities for every integer denominator. [Obstruction.lean](Obstruction.lean) proves the least-counterexample statement using the [base range](Barrier.lean). These necessary conditions leave open the existence of a long rising path.

## Computing a certified pair

Run `python3 construct.py 21` to get $24+18=42$. A product certificate gives the exponents of 2 and 3 in the initial seed followed by an ordered list of allowed multipliers. A verifier can check the starting seed, the multiplier inequalities, the sum and the error by integer arithmetic. It need not factor either summand. The [tests](test_construct.py) also expand the powers into individual multipliers and check them from 1.

The algorithm avoids two potentially long searches in the existence proof.

1. To find $d,e$ run the Euclidean algorithm from $p=B, q=D\beta\bmod B$ with associated coefficients $u=0,v=1$. Update both pairs with the same quotients. Stop when $q<B/K$. The coefficients satisfy $q\equiv vD\beta\bmod B$, $|pv-qu|=B$ and $uv\le0$. Since $p\ge B/K$ we have $1\le |v|\le B/p\le K$. Use $d=v,e=q$.
2. Bisect the index interval while keeping one endpoint below the target and one at or above it. The invariant gives an adjacent crossing after at most $\lceil\log_2 J\rceil$ bisections.

The cube root is computed by modular exponentiation since 3 is invertible modulo $\varphi(D)=D/2$. Powers of three can be selected by binary search on exponents. Every integer used has $O(\log(z+1))$ bits and the number of arithmetic operations is polynomial in that bit length. The complexity discussion and Python implementation are separate from the formal existence proof.

For example at $z=10^{1000}-1$ the relative error is about $1.552\times10^{-41}$. This check uses exact integers.

```sh
python3 -B test_construct.py
python3 -B - <<'PY'
from construct import construct
z = 10**1000 - 1
x, y = construct(z).verify(z)
assert abs(x - z) * 10**40 < z
PY
```
