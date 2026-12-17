# Two ends of the smooth periods determine the maximum

Let $P(k)=k(3k-1)/2$ for integers $k\ge0$. A practical number is a positive integer $m$ for which every integer from 1 to $m$ is a sum of distinct positive divisors of $m$.

**Result.** The only positive integers that are not a practical number plus a pentagonal number are

$$
10,\ 15,\ 22,\ 27,\ 103,\ 114,\ 186,\ 244,\ 494,\ 619,\ 1154,\ 1854,\ 2671.
$$

This is a computer-assisted argument for [A373421](https://oeis.org/A373421). It gives a second route to the result verified in [Complete.lean](Complete.lean). The argument below uses external integer enumeration. The Lean proof of the exact list in that file uses the other route, with the final step by [@damred](https://github.com/lefttosolve2/open-math-agents/pull/304418). See the [verification instructions](README.md) for the scope of each check.

The idea is to lift two pentagonal indices at once. If a representation fails, the first indices have a prescribed **sum** modulo a power of two and the last ones have a prescribed **difference** modulo a power of three. In a finite interval that determines a short list of possible targets. For an unbounded interval we divide out large powers of two and three. The same sum and difference then constrain a small list of *coefficients* independent of the size of the target.

## 1. Setup and the first 2671 inputs

[Table.lean](../Table.lean) proves the list through 2671 directly. For each listed $n$ and each $P(k)<n$, let $p=n-P(k)$. The [data](../TableData.lean) specify a positive $g\le p$ with

$$
\sum_{d\mid p,\ d\le g} d<g.
$$

The sum $g$ is impossible using distinct divisors. Conversely, a bit at position $p$ marks an available practical number. OR together shifts by $P(k)$ for $0\le k<43$. The proof verifies enough marked positions to cover every unlisted positive target through 2671. The independent check in [audit.py](audit.py) uses subset sums of *all* divisors for each $p$.

Fix $n>2671$ and let $K$ be the least index with $P(K)\ge n$. Thus $K\ge43$. Assume for contradiction there is no representation. Write $\sigma(m)$ for the divisor sum. As in [the finiteness proof](../Proof.md), an integer $m=2^a3^b$ with $a\ge1$, $b\ge0$ is practical. By Margenstern's multiplication lemma any positive multiple of $m$ up to

$$
C(m)=m(\sigma(m)+1),\qquad \sigma(m)=(2^{a+1}-1)(3^{b+1}-1)/2
$$

is practical. The [upstream reduction](../../../reductions/oeis-a373421.R1.H2.R2.lean) proves the lemma.

Take $M=2^{4K}3^{4K}$. There exist nonnegative offsets $X,Y$ with

$$
P(K+X)\equiv P(K+Y)\equiv n\pmod M,\qquad
X\equiv Y\pmod{3^{4K}},\qquad 3(2K+X+Y)\equiv1\pmod{2^{4K+1}}.
$$

Indeed $P(2u)=u(6u-1)$ permutes the residues modulo $M$ by factoring differences. Given the first root, solve the last two linear congruences for the second by CRT. The identity

$$
2(P(y)-P(x))=(y-x)(3(y+x)-1)
$$

proves that it is also a root. Add multiples of $2M$ to make the offsets nonnegative. They have opposite parity. Every individual smooth period $p=2m$ used below is at most $16K$ and $m\mid M$, since $16K<2^{4K}$ for $K\ge43$. The simultaneous congruence modulo $M$ also covers products of the two endpoint powers used below.

For either offset $Z$, write $r_p=Z\bmod p$ with $0\le r_p<p$. The index $k=K+r_p-p$ is less than $K$. If $k\ge0$, then $n-P(k)>0$ is divisible by $m$. This yields two tests.

* If $C(m)\ge P(K)$, then $K+r_p<p$.
* If $0\le D\le K$ and $P(K)-P(K-D)\le C(m)$, then $r_p+D<p$.

Otherwise $k$ would yield a representation. For adjacent periods $p,q$ we also have $r_p\equiv r_q\pmod{\gcd(p,q)}$.

## 2. The finite part, $43\le K<2^{800}$

Use the closed intervals

$$
L=i2^{z-5},\qquad H=(i+1)2^{z-5}-1,\qquad 5\le z\le799,\quad 32\le i\le63.
$$

For $b=0,1,\ldots$ choose the least $a\ge1$ with $C(2^a3^b)\ge P(H)$. Take $m_b=2^a3^b$ and $p_b=2m_b$. Stop at the first $b=B$ with $a=1$, so $p_B=4T$ with $T=3^B$. Existence follows from $C(m)\ge m^2$. The computation checks $L<p_b\le16L$.

Start with the constraint $0\le r_{p_b}<p_b-L$. At up to four successive halvings $q=p_b/2^j$ with $a-j\ge1$, choose the largest $D\in[0,L]$ with $P(H)-P(H-D)\le C(q/2)$. Enforce $(r_{p_b}\bmod q)+D<q$. For fixed $D$ the difference $P(K)-P(K-D)$ increases with $K$, justifying this use of $H$.

Keep the possible values at each level as unions of integer intervals. One step from $p$ to $q$ intersects the new set with the union of translates of the old set by multiples of $\gcd(p,q)$. The actual remainder survives every such step, in either direction.

At the first level let $m=m_0$ and $R$ be the least positive inverse of 3 modulo $2m$. The two absolute indices $K+r_{p_0}$ lie below $2m$, and their sum is $S\in\{R,R+2m\}$. Thus a first-level remainder must have a partner in the first set with sum $S-2K$. At the last level order the offsets so the second remainder is larger. The difference $z'$ is $T$ or $3T$ by the parity and ternary congruences. These necessary conditions allow extra pruning in either order.

Track a path by a triple $(a,b,d)$ meaning the last remainder lies in $[a,b]$ and the first equals the last minus $d$. Start with displacement zero, then accumulate the translations and intersect at every step. This allows spurious paths but retains every genuine one. Match a pair $(a,b,d),(c,f,e)$ having last remainders $r,r+z'$. With $x=K+r$ the first indices are $x-d,x+z'-e$, so

$$
x=(S-z'+d+e)/2,\quad
u=\max(a,c-z'),\quad v=\min(b,f-z'),\quad
K\in[L,H]\cap[x-v,x-u].
$$

Discard empty intervals, $x+z'\ge4T$ or a first index at least $2m$. The numerator for $x$ is even since $S,z'$ are odd and all displacements are even.

For a surviving interval $[l,h]$ enumerate every $n>2671$ with

$$
P(l-1)<n\le P(h),\qquad n\equiv P(x-d)\pmod m,\qquad n\equiv P(x)\pmod T.
$$

There is one congruence class modulo $mT$. The methods in [finite.py](finite.py) and [crosscheck.cpp](crosscheck.cpp) reproduce the same **62,247** distinct candidates. The latter uses half-open intervals, prunes in the opposite order and joins two paths in the middle.

For each candidate, [witness.py](witness.py) gives integers $(a,b,c,r,k)$ with $a,c,r\ge1$, $b,k\ge0$ and

$$
m=2^a3^b,\qquad c\le\sigma(m)+1,\qquad r\le c\,\sigma(m)+1,\qquad n=mcr+P(k).
$$

Twice applying the multiplication lemma proves practicality, since $\sigma(mc)\ge c\sigma(m)$ by scaling the divisors of $m$. No primality or coprimality test is needed. [Product.lean](../Product.lean) proves this implication and handles the output in batches. Thus no candidate is an exception.

## 3. The large part, $K\ge2^{800}$

Put $C=3^{67}$, $Q=2^{200}$ and choose the powers $U=2^A$, $T=3^B$ so that

$$
UC\le K<2UC,\qquad QT\le K<3QT.
$$

We have $A\ge690$ and $B\ge370$. By [stability of the middle remainders](../Proof.md#5-joining-the-scales), each offset $Z$ has an integer $d_Z$ satisfying $2d_Z<K$ such that for every $67\le b\le B$ there is a period $2^a3^b\ge K$ with remainder $d_Z$. Hence $Z\equiv d_Z$ modulo $UC$ and modulo $QT$. At the second endpoint this remains true modulo $2QT$ if $2QT\le K$.

**Sharper bound.** In fact $78d_Z<K$. Otherwise write $d=d_Z$. The bound $78\cdot2^{285}3^{320}\le2^{800}$ gives $d\ge2^{285}3^{320}$. Take the largest $u=2^{a+1}3^b\le d$ with $a\ge200$, $b\ge67$. Either $a\ge284$ or $b\ge320$, since otherwise $2u\le2^{285}3^{320}\le d$. The comparisons

$$
2^{84}<3^{53}\le(321/320)2^{84},\qquad
3^{253}<2^{401}\le(321/320)3^{253}
$$

allow replacing a factor by the next one in the appropriate comparison. The result is another eligible period $2m$ with $d<2m\le(321/320)d$. It is less than $K$. Its ternary exponent is therefore at most $B$. At that exponent it divides the period given by stability, so $Z\bmod 2m=d$.

Set $D=2m-d$. Then $320D\le d$, hence

$$
50KD\le(50\cdot78/320)d^2\le49m^2.
$$

As in [section 1 of the finiteness proof](../Proof.md#1-a-criterion-for-success), $\sigma(m)\ge147m/50$ and $P(K)-P(K-D)\le3KD\le m\sigma(m)$. This contradicts the second test.

Order the offsets so $d=d_X<e=d_Y$, using their opposite parities. Write $x=K+d$, $y=K+e$. The dyadic sum, ternary difference and simultaneous root give integers $F,V,R$ with

$$
3(x+y)-1=FU,\qquad y-x=VT,\qquad 2(P(x)-n)=UTR.
$$

In the last equality $X\equiv d\pmod{UT}$ implies $P(x)\equiv n\pmod{(U/2)T}$. We have $F>0$, $V>0$ odd, $R\ge0$ and

$$
6x-1=FU-3VT.
$$

We will constrain the triple $(F,V,R)$ without fixing $K$.

## 4. Normalize the two ends separately

Use unit $W=U$ at the dyadic end and $W=T$ at the ternary end. Cover $K/W$ by intervals $[L,H]$ with

$$
L=\lfloor iM_0/32\rfloor,\qquad H=\lceil(i+1)M_0/32\rceil.
$$

At the dyadic end take $M_0=C$, $32\le i<64$. At the ternary end take $M_0=Q$, $32\le i<96$. The initial normalized period is $C$ at the first end and the largest power of two at most $L$ at the other end. The latter is $Q$ or $2Q$. By section 3 the initial remainder of $\lfloor Z/W\rfloor$ is $\lfloor d_Z/W\rfloor\in[0,\lfloor H/78\rfloor]$.

At the dyadic end run through $b=66,65,\ldots,0$ and at the ternary end through $b=1,2,\ldots,126$. At each step take $p=2^a3^b$, with $a\ge0$ in the first case and $a\ge2$ in the second. The physical period is $Wp=2m$. Set

$$
G(a,b)=\left\lfloor\frac{p^2}{2}(1-1/s)(1-1/t)\right\rfloor
$$

using $(s,t)=(2^{32},3^{b+1})$ for $W=U$ and $(s,t)=(2^a,2^{32})$ for $W=T$. From the exact formula for $\sigma$ and the bounds on $A,B$,

$$
(3/2)W^2G(a,b)\le m\sigma(m).
$$

Choose the least admissible $a$ with $G(a,b)\ge H^2$. The calculations check $H<p\le8L$, hence $Wp\le8K$. At the primary period $C(m)\ge P(K)$, so the normalized remainder is at most $p-L$. For the four successive halvings $q=p/2^j$ with admissible exponent, take the largest $D\in[0,L]$ with

$$
D(2H-D)\le G(a-j,b).
$$

Then $WD\le K$ and

$$
P(K)-P(K-WD)\le (3/2)W^2 D(2H-D)\le (Wq/2)\sigma(Wq/2).
$$

The second test of section 1 therefore bounds the normalized remainder modulo $q$ by $q-D$. We keep equality in both normalized tests to allow outward rounding. All are constraints on the *same* integer $\lfloor Z/W\rfloor$, since division with remainder gives

$$
Z\bmod Wq=W\big(\lfloor Z/W\rfloor\bmod q\big)+(Z\bmod W).
$$

As in section 2, propagate intervals by every possible multiple of the gcd of adjacent normalized periods. Keep triples $(a,b,t)$ for which the **initial** normalized remainder belongs to $[a,b]$ and the **final** normalized remainder is obtained by adding $t$. In ordinary units the latter remainder of $Z$ is exactly $d_Z+Wt$ because the low part $Z\bmod W=d_Z\bmod W$ is fixed.

## 5. Enumerate and eliminate the triples

For $W=U$ the last normalized period $p$ is a power of two. The two final absolute indices $x+tU$ and $y+rU$ are positive and below $pU$ by the first test. Their sum, times three minus one, is a positive multiple of $pU$ less than $6pU$ and coprime to three. Consequently

$$
F=jp-3(t+r),\qquad j\in\{1,2,4,5\},\qquad
6L\le F\le6(79/78)H.
$$

The bounds follow from $0\le d<e<K/78$ and $LU\le K\le HU$. Try all pairs of shifts at this scale and keep $(F,t,p)$. The calculation yields **15,189** different records.

For $W=T$ put $J=3^{126}$ and let $q$ be the final normalized period, a multiple of $4J$. Suppose the two paths are $(a,b,t')$ and $(c,f,r')$. Now $y+r'T-(x+t'T)$ is an odd multiple of $JT$ of absolute value below $qT$, by the opposite parities, the common ternary congruence and the first test. Also $\lfloor e/T\rfloor-\lfloor d/T\rfloor=V$. Thus

$$
V=t'-r'+j'J,\qquad j'\text{ odd},\quad |j'|<q/J,\qquad c-b\le V\le f-a.
$$

Require $V$ positive and odd. Keep $(V,t')$ with the largest possible $h=\lfloor H/78\rfloor-V+1$ for that pair. This gives **11** records. In particular $\lfloor d/T\rfloor+1\le h$ for the actual record.

The dyadic period satisfies $p\mid U$, checked via $p\le 2^{690}$. Since $P(x+tU)\equiv n\pmod{pU/2}$, we have

$$
0\equiv TR+t(6x-1)+3Ut^2\equiv T(R-3Vt)\pmod p.
$$

Likewise, since $J\mid T$ and $P(x+t'T)\equiv n\pmod{JT}$,

$$
0\equiv UR+t'(6x-1)+3T(t')^2\equiv U(R+Ft')\pmod J.
$$

Here the terms with negative shifts are ordinary integer identities after expanding the polynomial. Finally $n>P(K-1)$ implies

$$
UTR<2(P(x)-P(K-1))\le(6x-1)(d+1)<FU(d+1)\le FUTh.
$$

Combine **all** pairs of dyadic and ternary records by CRT, enumerating

$$
R\equiv3Vt\pmod p,\qquad R\equiv-Ft'\pmod J,\qquad 0\le R<Fh.
$$

[large.py](large.py) and the reverse computation in [large_audit.py](large_audit.py) give the same [64 distinct triples](triples.tsv). Each row supplies a prime $\ell\in\{23,139,193\}$ such that

$$
\ell\mid R,\qquad \ell\mid V,\qquad \ell\nmid F.
$$

Consequently $P(x)\equiv n\pmod\ell$ and $6x-1\equiv FU\not\equiv0\pmod\ell$. The [two-root theorem](../Uniform.md#4-two-distinct-roots) applies because $K\ge2^{800}\ge2^{202}\ell^2$. It supplies a representation with a practical summand divisible by $\ell$, contradicting the assumed failure. This finishes the large part and the argument.
