# A practical split within $144 z^{17/18}$

For every positive integer $z$ there are practical numbers $x,y$ with
$$
x+y=2z,\qquad |x-z|=|y-z|\le 144\,z^{17/18}.
$$
[Sharp.lean](Sharp.lean) proves this using integer arithmetic. In particular the larger summand $q(n)$ of a closest split at $z=n+1$ in [Sun's iteration](README.md) satisfies
$$
(q(n)-(n+1))^{18}\le 144^{18}(n+1)^{17}.
$$
This gives a degree 18 bound on orbit growth. Whether every start at least 4 reaches 4 remains open here.

The [first argument](Split.md) gives exponent $23/24$. Both arguments solve a congruence exactly while adjusting one factor to bring the product close to the target. Here we approximate the slope of the **difference** between a modular inverse and the desired value of that factor. This lets us use a longer step. Choosing its starting residue carefully bounds how far we need to travel before crossing the target.

## Setting the scale

We use one elementary fact throughout. For practical $v$ and any integer $1\le r\le 2v$, the number $vr$ is practical. The [proof](README.md#constructing-a-pair) uses distinct divisors and allows common prime factors.

A split with no error estimate is enough if $z\le144^{18}$ since the error is at most $z$. For larger $z$ take the unique power of two $B=2^b$ with
$$
2B^2\le z<8B^2 .
$$
Write $D=2^t$ where $t=\lceil b/3\rceil$, and $E=2^e$ where $e=b-2t$. Then $B=D^2E$, with $E\mid D$ and $D\le4E$. In particular $B\mid D^3$. This uses all powers of two as possible moduli $B$.

Put
$$
P=2^{\lceil e/2\rceil},\quad W=DP,\quad
Q=2^{\lfloor(e-3)/3\rfloor},\quad
M=\left\lfloor\frac{64B^2}{Q}\right\rfloor .
$$
The rounding inequalities in [Alignment.lean](Alignment.lean) give
$$
\begin{aligned}
E&\le P^2\le2E,& B&\le W^2\le2B,\\
8Q^3&\le E\le32Q^3,& 32&\le Q,\qquad 16Q\le P,\qquad 1024Q\le W .
\end{aligned}
$$
Consequently $B\le16E^3\le 2^{19}Q^9$. It suffices to give a split within $M$ since
$$
M^{18}\le 64^{18}\frac{B^2}{Q^{18}}(B^2)^{17}
\le64^{18}2^{38}(z/2)^{17}\le144^{18}z^{17}.
$$
Assume $M<z$ from now on.

## Turning a congruence into two practical numbers

For bases $H,J$ with $2H,2J$ practical, seek an integer $S$ with
$$
HS\equiv z\pmod J,\qquad z\le2HS\le z+M.
$$
Then $v=(z-HS)/J$ is a positive integer. If $z+M\le8H^2$ and $z\le8J^2$, then $S\le4H$ and $v\le4J$. The multiplication rule makes $2HS$ and $2Jv$ practical. They add to $2z$ and are within $M$ of $z$. This is [from_product](PracticalSplit.lean).

Write $z=gw$ with $g$ a power of two and $w$ odd. First suppose $1024g\le W$. Choose odd $a$ with
$$
2a\ \text{practical},\qquad W\le A=ga\le 16W/15 .
$$
Indeed, choose $3^l$ maximal with $30g3^l\le W$. We have $3^l\ge27$. Multiply it by the least positive odd $r_0$ making $g3^lr_0\ge W$. The overshoot is less than $2g3^l\le W/15$ and $r_0<92\le4\cdot3^l$. Thus $2a=2\cdot3^lr_0$ is practical, as is $2A$.

We will construct $R,S$ with
$$
9W/8\le R\le4W,\quad aRS\equiv w\pmod B,\quad z\le2ARS\le z+M .
$$
Take $H=AR$ and $J=gB$. The congruence follows on multiplying by $g$. Both doubled bases are practical since $R\le4A$ and $J$ is a power of two. Also $H\ge9B/8$, and $M\le2B^2$ gives $z+M\le10B^2\le8H^2$. This is the main case of [Transfer.lean](Transfer.lean).

### When $1024g>W$

This case uses just one residue class. Let $d=W/1024$ and $b_0=1024W$. Then $d\mid z$, $Q\le d$ and $db_0=W^2$. Choose $a$ a power of three in $[2b_0,6b_0)$. Take the unique integer $S$ among the $b_0$ consecutive integers immediately above $\lfloor z/(2da)\rfloor$ with $aS\equiv z/d\pmod {b_0}$. Then
$$
z\le2daS\le z+12db_0^2,\qquad
12db_0^2 Q\le12(db_0)^2\le48B^2.
$$
Use $H=da\ge2B$ and $J=db_0\ge B$. Both doubled bases are practical. This finishes the large common factor case in [AllSplit.lean](AllSplit.lean).

## A rational approximation to the slope

Return to $1024g\le W$. Choose an odd $r$ with
$$
2W\le r<2W+D,\qquad 5ar^3\equiv w\pmod D .
$$
Cubing permutes the odd residues modulo a power of two. Take
$$
ar\alpha\equiv w\pmod B,\qquad r\beta\equiv-\alpha\pmod {D^2}.
$$
As in [Quadratic.lean](Quadratic.lean), $\alpha\equiv5r^2$ and $\beta\equiv-5r$ modulo $D$. Expanding gives, for every integer $v$,
$$
a(r+Dv)(\alpha+D\beta v+5D^2v^2)\equiv w\pmod B .
$$
Lean chooses $\alpha$ modulo $D^3$ and reduces the result modulo $B$. Choosing it directly modulo $B$ also suffices since $D\mid B$ and $B\mid D^3$.

Write
$$
m=2Ar^2,\quad L=mB,\quad c=mD\beta+zD,\quad c_0=m\alpha-zr.
$$
The term $+zD$ in the slope is important. The factor we want is $z/(2A(r+Dv))$, whose linear approximation after multiplication by $m$ is $zr-zDv$.

Choose integers $s\in\{-1,1\},q,p,\epsilon$ with
$$
1\le q\le Q,\quad \gcd(p,q)=1,\quad
s q c= Lp+\epsilon,\quad 0\le Q\epsilon<L .
$$
Here $q$ denotes a denominator, distinct from Sun's function $q(n)$. Partition $[0,L)$ into $Q$ intervals of equal length. Two of the $Q+1$ residues $0,c,\ldots,Qc$ fall in one interval. Subtract in the order giving a nonnegative error. Reducing the fraction divides the error by the same common factor. See [Slope.lean](Slope.lean).

Choose $C$ in $[-3L,-2L)$ with $C\equiv q c_0\pmod L$. Put $n_0=(q c_0-C)/L$ and choose $0\le u<q$ with $pu\equiv-n_0\pmod q$. For $j=u+qi$ define
$$
\begin{aligned}
k&=(n_0+pj)/q,\\
R(j)&=r+Dsj,\\
S(j)&=\alpha+D\beta sj+5D^2j^2-Bk .
\end{aligned}
$$
The choice of $u$ makes $k$ integral. The congruence $aR(j)S(j)\equiv w\pmod B$ holds throughout the progression, and
$$
U(j)=q(mS(j)-zr+zDsj)=C+\epsilon j+5qmD^2j^2 .
$$
Multiplying by $R(j)$ cancels the linear terms in the target. [Phase.lean](Phase.lean) proves the exact identity
$$
F(j)=R(j)U(j)-qzD^2j^2=qr^2(2AR(j)S(j)-z).
$$

## Finding a crossing and bounding the error

Stay in $0\le j\le P$. Then $W\le R(j)\le4W$ and $mR(j)\ge8W^4\ge z$. Hence
$$
R(j)(C+\epsilon j+4qmD^2j^2)\le F(j)\le R(j)U(j).
$$
At $j=u$, we have $\epsilon u<L$ and $5qu^2\le5Q^3\le E$, so $U(u)<0$. At the last point $j_1=u+q\lfloor(P-u)/q\rfloor$ we have $j_1\ge7P/8$, so $4qj_1^2\ge3E$ and $F(j_1)\ge0$. Thus there are consecutive points with
$$
F(j)<0\le F(j+q).
$$
These sign tests are in [Range.lean](Range.lean). Bisection works by retaining endpoints with opposite signs, even when the sequence is not monotone.

The lower estimate at $j$ gives $4qj^2\le3E$ and $-3L\le U(j)\le L$. In fact $U(j)<qmD^2j^2$ for the upper bound. There is room to spare at the next point.

* For $q=1$, $j\le13P/15$ and $P\ge512$, so $j+1\le7P/8$.
* For $q\ge2$, $j\le5P/8$ and $q\le P/16$.

Thus $R(j+q)\ge9W/8$. For the error estimate note
$$
(16Qqj)^2=256Q^2q(qj^2)\le192Q^3 E\le24E^2.
$$
It follows that $16Qqj\le5E$. Together with $8Qq^2\le E$, this gives
$$
4Q((j+q)^2-j^2)\le3E,\qquad
4Q(U(j+q)-U(j))\le19qL .
$$
The second inequality uses $Q\epsilon<L$. Now $R(j+q)\le3W+D\le193W/64$. The subtracted square in $F$ only decreases its increment. Therefore
$$
\begin{aligned}
QF(j+q)
&\le Q(F(j+q)-F(j))\\
&\le R(j+q)Q(U(j+q)-U(j))+QDsq\,U(j)\\
&\le \left(\frac{193}{64}\cdot\frac{19}{4}+\frac{3}{16}\right)WqL
\le15WqL .
\end{aligned}
$$
See [Increment.lean](Increment.lean). Taking $R=R(j+q)$ and $S=S(j+q)$ in the exact identity yields
$$
0\le Q(2ARS-z)\le30AWB\le32W^2B\le64B^2 .
$$
In particular $S$ is positive. [Approximation.lean](Approximation.lean) gives the result in both integer and natural number form. This completes the construction.

## What the estimate says about the orbit

Write $n_0=n$, $n_{i+1}=a(n_i)$ and $H(x)=\lfloor x^{1/18}\rfloor$. For $u=H(x)+1$ the power estimate and the binomial theorem give
$$
q(x)\le u^{18}+144u^{17}<(u+8)^{18}=(H(x)+9)^{18}.
$$
The strict inequality implies $H(q(x))\le H(x)+8$. On a halving one gets the stronger $27H(a(x))\le26(H(x)+8)$. Here it matters that we round down. In fact
$$
75(u^{18}+144u^{17})\le76(u+7)^{18}.
$$
To see this, keep $u^{18}+126u^{17}+7000u^{16}$ from the binomial expansion on the right before multiplying by 76. The remaining comparison follows from $1224u\le u^2+532000$ by completing the square. Since $76\cdot27^{18}\le150\cdot26^{18}$ and $2H(a(x))^{18}\le q(x)$ on a halving, taking 18th roots gives the claim. Summing the two cases in [Drift.lean](Drift.lean) gives
$$
27H(n_t)+\sum_{\substack{0\le i<t\\4\mid q(n_i)}}H(n_i)
\le 27H(n)+216t.
$$
This has several consequences.

* At every time $t$, $n_t<(H(n)+8t+1)^{18}$.
* If the orbit tends to infinity, the fraction of halvings tends to zero. After a fixed time each halving costs at least any prescribed height. [Sparse.lean](Sparse.lean) states the limiting assertion as eventual inequalities for each integer denominator.
* If every value through time $t$ is at least $n>0$, the number of halvings is at most $216t/H(n)$. This applies to any cycle starting at its minimum.
* The least counterexample would exceed 632 by [the base case](Barrier.lean). All its values would stay at or above its start $n$. If $216t<H(n)$ its first $t$ steps would all be strict rises. [Obstruction.lean](Obstruction.lean) proves this condition. The [block estimate](Gaps.md#counting-unavoidable-long-rises) also forces many individually long rises.

## Reproducing a pair

[construct.py](construct.py) returns two products. For each product start with the indicated powers of two and three, then multiply by the remaining factors in order. Each must lie between 1 and twice the current value. This certificate avoids factoring the two answers. The verifier also checks the midpoint and the 18th-power inequality.

The slope is found by [the Euclidean algorithm](Split.md#computing-a-certified-pair) applied to $c$ modulo $L$ with denominator limit $Q$. The modular cube root is one modular exponentiation. All integers have $O(\log(z+1))$ bits. The Euclidean algorithm and the bisection each use $O(\log(z+1))$ steps, so this construction takes polynomial time in the bit length of the input. The complexity statement and Python code are separate from the Lean proof of existence.

For $z=10^{1000}-1$ the new relative error is approximately $2.9303\cdot10^{-57}$. The earlier construction gives $1.5518\cdot10^{-41}$. Either can produce the closer pair on particular inputs, so `construct` compares them.

```sh
python3 -B -m unittest test_construct test_gaps
python3 -B - <<'PY'
from construct import construct, original, refined
z = 10**1000 - 1
x, y = refined(z).verify(z)
assert x + y == 2*z and abs(x-z)*10**56 < z
u, _ = original(z).values(z)
a, _ = construct(z).verify(z)
assert abs(a-z) == min(abs(x-z), abs(u-z))
PY
```
