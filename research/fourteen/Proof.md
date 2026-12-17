# Practical numbers plus ordinary 14-gonal numbers

Let $U(k)=k(6k-5)$ for $k\ge0$. A positive integer $p$ is practical if each integer from $1$ through $p$ is a sum of distinct positive divisors of $p$.

**Theorem.** There are only finitely many positive integers $n$ for which $n=p+U(k)$ has no solution with $p$ practical and $k\ge0$. An explicit upper bound for all such $n$ is

$$
U(M),\qquad M=2^{189}\cdot 2^{80+u}3^{65+s},
$$

where $u,s$ are in Section 6. The bound is enormous. It removes the infinite tail but does not establish that 106878 is the final exception.

This is the $s=14$ instance of [Somu and Tran, Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The exact maximum in [A373617](https://oeis.org/A373617) is a separate assertion. The full proof of finiteness and a reduction of that sharper problem appear in [Reduction.lean](Reduction.lean). All logarithms in the Lean proof are integer operations.

## 1. Finding a useful practical divisor

Write $\sigma(m)$ for the sum of the positive divisors of $m$. If $m$ is practical and $1\le t\le \sigma(m)+1$, then $mt$ is practical. The [parent reduction](../../reductions/oeis-a373617.R1.H2.R1.lean) proves this lemma, the practicality of $2^a3^b$ for $a\ge1$, and the permutation property used below.

Fix $n>0$ and let $K$ be least with $U(K)\ge n$. Then $K\ge1$ and

$$
U(K-1)<n\le U(K)\le 6K^2.
$$

The factorization $U(x)-U(y)=(x-y)(6(x+y)-5)$ shows that $U$ permutes the residues modulo each product of powers of two and three. The second factor is a unit. Put $N=2^{4K+1}3^{4K}$. Take an offset $X\ge0$ with $U(K+X)\equiv n\bmod N$.

For now take $c=1$. We also allow $c>0$ coprime to six when there is a root $r$ of $U(r)\equiv n\bmod c$. In that case take $Y\equiv X\bmod N$ with $K+Y\equiv r\bmod c$, by the Chinese remainder theorem. Write $Y=X$ in the original case.

Take

$$
z=2^a3^b,\qquad a\ge6,\quad b\ge4,\qquad c\le z,\qquad m=cz\le4K.
$$

Since $5184=2^6 3^4$ divides $z$, scaling all divisors of $5184$ gives

$$
\frac{\sigma(z)}{z}\ge \frac{15367}{5184}\ge\frac{147}{50}.
$$

We have $2c\le \sigma(z)+1$, so $2m$ is practical. Scaling again yields $\sigma(2m)\ge (147/50)2m$. Also $2z\mid N$, since $z\le4K$ bounds both exponents by $4K$. Hence $U(K+Y)\equiv n\bmod 2m$.

If $0\le k<K$ and $k\equiv K+Y\bmod 2m$, then $n-U(k)$ is a positive multiple of $2m$. It is practical as soon as

$$
50(n-U(k))\le 588m^2.
$$

The quotient is then at most $\sigma(2m)$. Let $R=Y\bmod 2m$. The last candidate below $K$ is $k=K+R-2m$, provided this is nonnegative. Failure of representation implies both of the following restrictions.

* If $5K\le 7m$, then $K+R<2m$. Indeed $50n\le300K^2\le588m^2$.
* If $0\le D\le K$ and $50KD\le49m^2$, then $R+D<2m$. Otherwise $0\le k<K$ and $K-k\le D$. The inequality $n-U(k)\le U(K)-U(k)\le12K(K-k)$ would suffice.

## 2. A calculation with 94 periods

Let $Q=109\cdot 2^{146}$. For $0\le i\le93$, take $p_i=2^{e_i}3^i$ with $Q\le p_i<2Q$. In particular $e_i\ge6$.

**Finite lemma.** Suppose $Z\ge0$ has the following bounds at every $i$.

$$
Z\bmod p_i\le p_i-\lfloor 13Q/20\rfloor,
$$

$$
Z\bmod t\le t-\lfloor7t^2/(20Q)\rfloor,\qquad t=p_i/2^j,\quad 1\le j\le5.
$$

Then $Z\bmod p_i$ is constant for $50\le i\le62$, with value less than $Q/20$.

Here is how to check the lemma. For each $p_i$ start with the closed integer interval in the first bound. Intersect it with all five sets from the second bound. For each $j$, the set is a union of intervals $[ht,(h+1)t-\lfloor7t^2/(20Q)\rfloor]$, $0\le h<2^j$.

Next pass through the periods first from the left, then separately from the right. Adjacent remainders at $p_i,p_{i+1}$ agree modulo $g=p_{i+1}/3$. Both periods are at most $4g$. Thus on moving to the next position take the allowed intervals there and intersect them with the union of translates of the previous surviving set by $jg$ for $-3\le j\le3$. This keeps every genuine remainder. Intersect both passes at each middle position.

[intervals.py](intervals.py) carries out this calculation with closed intervals. The largest surviving upper endpoint in the middle is at most $0.034021640Q$. The Lean lemma **central_grid** rounds intervals outwards to blocks of size $Q/8192$. Each translation includes both possible block shifts. In every middle position all surviving bits are below position 400. Either bound implies that successive remainders, already congruent modulo $g\ge Q/3$, are equal as integers.

## 3. Scaling the calculation

Suppose $K\ge 2^{153}c^2$. For an integer $b\ge65$ with $2^{79}c3^b\le K$ we want periods with exponents $b$ and $b+1$ of three. Define

$$
F=Qc\,2^{22}3^{b-61}.
$$

Then $F\le K$ since $Q2^{22}\le 2^{79}3^{61}$. Take $j$ maximal with $2^jF\le K$, and let $D=2^j Qc\,2^6 3^{b-61}$. We have $2^{16}D\le K<2^{17}D$.

The following 13 values $x=2^z3^v$ have overlapping intervals $[13x/20,14x/20]$ covering $[2^{16},2^{17}]$. The repeated exponent of three at the two ends just doubles the scale.

$$
(z,v)\in\{(15,1),(4,8),(12,3),(1,10),(9,5),(17,0),(6,7),
(14,2),(3,9),(11,4),(0,11),(8,6),(16,1)\}.
$$

Choose one with $13xD\le20K\le14xD$. Set

$$
i=61-v,\qquad w=c\,2^{j+6+z}3^{b-i}.
$$

Then $50\le i<62$, $Qw=xD$ and $13Qw\le20K\le14Qw$. Since $K\ge2^{153}c^2$ and $Q\le2^{153}$, we have $c\le w/c$. Also $b-i\ge4$.

Every $w p_h/2^l$, for $0\le h\le93$ and $0\le l\le5$, is an admissible period $2m$ in Section 1. In fact $p_h/2^{l+1}$ is an integer and the powers already present in $w/c$ supply the required minima. We have $m<Qw\le20K/13$.

Suppose representation fails. For $l=0$ the period is at least $Qw\ge10K/7$, so the first test applies. For $l\ge1$ put $t=p_h/2^l\le Q$ and $D'=w\lfloor7t^2/(20Q)\rfloor$. We have $D'\le7Qw/20\le K$ and

$$
50KD'\le 50\cdot(7Qw/10)\cdot 7wt^2/(20Q)=49m^2.
$$

By the second test the corresponding remainder plus $D'$ is less than the period. Using

$$
Y\bmod (wt)=w(\lfloor Y/w\rfloor\bmod t)+Y\bmod w
$$

shows that $Z=\lfloor Y/w\rfloor$ satisfies the finite lemma. At positions $i,i+1$ this gives equal remainders of $Y$ at $wp_i,wp_{i+1}$, both below $w(Q/20+1)<K/2$. Their periods are at least $K$, of the form $c2^a3^b$ and $c2^{a'}3^{b+1}$.

For a given $b$, two periods of that form are nested under divisibility. Remainders below $K/2$ at periods at least $K$ must agree. It follows by induction that a single $d_c<K/2$ works for every $b$ in the entire range

$$
65\le b,\qquad 2^{79}c3^b\le K.
$$

At each of these layers some $a$ has $c2^a3^b\ge K$ and $Y\bmod(c2^a3^b)=d_c$.

## 4. A quantitative lower bound on the common remainder

Take $K\ge2^{194}$ and write $d=d_1$. First exclude equality $n=U(K)$.

* If $5\nmid K$, then $U(K)\equiv K^2\bmod 5$ is in class 1 or 4. The parent lemmas **cover_1** and **cover_4** apply, since $U(K)>13100000000$ here.
* If $5\mid K$, choose $t=5\cdot2^a$ with $t\le K<2t$. We have $a\ge6$. Thus $5t=25\cdot 2^a$ is practical. The positive integer $(12K-6t-5)/5$ is smaller than $5t$, so
  $U(K)-U(K-t)=5t\cdot(12K-6t-5)/5$ is practical.

Let $A,B$ be maximal with $2^A3^{65}\le K$ and $2^{79}3^B\le K$, respectively. Both exist and $B\ge65$. At the first layer the period is a multiple of $2^A$, and at the last it is a multiple of $3^B$. Thus $X\equiv d\bmod 2^A3^B$. These powers also divide $N$, so

$$
0<E=U(K+d)-n,\qquad 2^A3^B\mid E.
$$

We have $E<U(K+d)-U(K-1)=(d+1)(12K+6d-11)\le18K(d+1)$. With $G=(2\cdot 3^{65})(3\cdot2^{79})$, maximality gives

$$
K^2\le G\,2^A3^B\le18GK(d+1).
$$

Now $33\cdot18G\le32\cdot2^{189}$ and $32\cdot2^{189}=2^{194}\le K$. Multiplying $K\le18G(d+1)$ by 33 and subtracting $K$ gives

$$
K\le2^{189}d.
$$

This uses the size of a strictly positive polynomial difference. Only one root at the smooth moduli is needed.

## 5. Two more restrictions on a possible exception

**A root at a small modulus is forced.** Let $c>0$ be coprime to six, with $2^{185}c^2\le K$, and let $U(r)\equiv n\bmod c$. Apply Section 3 with this $c$ and the corresponding $Y$. Take $A',B'$ maximal with $c2^{A'}3^{65}\le K$ and $c2^{79}3^{B'}\le K$. The hypotheses guarantee $B'\ge65$. The same two layers as above yield

$$
d_c\equiv Y\equiv X\equiv d\pmod{2^{A'}3^{B'}}.
$$

The middle congruence uses the lift modulo $N$, and the last one uses $A'\le A$ and $B'\le B$. Since $K^2\le Gc^2 2^{A'}3^{B'}$ and $G\le 2^{185}$, the modulus is at least $K$. Consequently $d_c=d$, so $K+d\equiv r\bmod c$. In particular **two distinct roots modulo any such $c$ guarantee a representation**.

**A period just above $d$ is forbidden.** Take $m=2^a3^b$ with $a\ge79$, $b\ge65$ and $d<2m\le K$. Then $b\le B$. The period at layer $b$ from Section 3 is at least $K$ and therefore divisible by $2m$. Hence $X\bmod 2m=d$. With $D=2m-d$, the second test in Section 1 forces

$$
49m^2<50K(2m-d).
$$

## 6. Explicit exchanges of powers of two and three

Set $C=8\cdot2^{189}$. The following two pairs of exponents give

$$
1<3^v/2^u\le 1+1/C,\qquad 1<2^r/3^s\le 1+1/C.
$$

| Exponent | Exact value |
| --- | ---: |
| $u$ | 23864578683863467689547734808655862053169190848916649282711 |
| $v$ | 15056872748096633727230456159746698216471932090342979493702 |
| $r$ | 2819180860846108229854450582673138992888561374536133751101 |
| $s$ | 1778705085807004305932491328424254468073112831016824627291 |

For the kernel verification put $S=2^{448}$. To bound $S3^b/2^a$, read the two exponents in parallel from their most significant bits, padding to 208 places. Start with lower and upper bounds both equal to $S$. For bits $\alpha,\beta$ of $a,b$, replace the lower bound $l$ by

$$
\left\lfloor\frac{l^2 3^\beta}{S2^\alpha}\right\rfloor
$$

and replace the upper bound by the same expression using its own previous value, plus one. The stated enclosure follows by induction. The two final comparisons are checked by **certified_exchanges**. The independent check in [intervals.py](intervals.py) uses rational series for logarithms instead. It bounds the two positive log differences above by $1/(C+1)\le\log(1+1/C)$.

Suppose $K\ge M$. The lower bound on $d$ now gives $d\ge 2^{80+u}3^{65+s}$. Choose a largest period $q=2^{a+1}3^b\le d$ with $a\ge79$ and $b\ge65$. Such a period exists. If $a\ge79+u$ we can replace a factor $2^u$ by $3^v$. If $b\ge65+s$ we can replace $3^s$ by $2^r$. At least one replacement is possible, since otherwise $2q\le2^{80+u}3^{65+s}\le d$, contradicting maximality.

Either available replacement gives a new period $2m$ in the same family with

$$
d<2m\le (1+1/C)d\le2d<K.
$$

We have $C(2m-d)\le d$ and $K\le 2^{189}d$, so

$$
50K(2m-d)\le (50/8)d^2\le25m^2\le49m^2.
$$

This contradicts Section 5. Thus every $n>U(M)$ is represented. The number of decimal digits of $U(M)$, computed with rational enclosures, is $16065224040085280941524075380858189992638411903237604607431$.

## 7. What the two finite questions ask

The [original problem](../../statements/oeis-a373617.lean) asks for the largest exception. The [first reduction](../../reductions/oeis-a373617.R1.lean) proves that 106878 fails. Earlier steps handle larger inputs through $10^8$ and the two classes 1 and 4 modulo five. For $n>10^8$ in the three remaining classes the new reduction has two hypotheses.

1. Prove representability through $U(2^{194})$.
2. Above this index, prove representability for the candidates with $n\le U(M)$, strict inequalities $U(K-1)<n<U(K)$, the layer bounds, the joint congruence and both restrictions in Section 5.

In the second question the root test only has to consider representatives $0\le r<c$. The period test has $2^{a+1}3^b\le K$. Every search is mathematically bounded. Exhaustively iterating the upper range is impractical.

The [assembly](Assembly.lean) checks the exact list through $10^8$ from the finite certificates and the earlier proof. It also proves that the two remaining hypotheses would imply both the exact list for all positive inputs and the original greatest-element assertion.
