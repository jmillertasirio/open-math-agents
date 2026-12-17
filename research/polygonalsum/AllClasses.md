# Every admissible index class for practical plus pentagonal

For $P(k)=k(3k-1)/2$ and $c>0$, the natural period of the values modulo $c$ divides $2c$. In particular $P(k+c)$ can differ from $P(k)$ modulo an even $c$. This is why the theorem specifies the index modulo $2c$.

**Theorem.** For every positive integer $c$, there is a threshold $N(c)$ such that for every $n\ge N(c)$ and every nonnegative $r$ the following are equivalent.

1. $P(r)\equiv n\pmod c$.
2. There are a practical number $p$ divisible by $c$ and a nonnegative integer $k\equiv r\pmod{2c}$ with $n=p+P(k)$.
3. Such a representation exists with $324c\mid p$.

For $c=1$ this gives **both parities** of the index for every sufficiently large $n$. For $c=2$ and even $n$ it gives indices in classes 0 and 3 modulo 4, each with a practical summand divisible by 648. For odd $n$ the classes are 1 and 2.

The proof is formalized in [AllClasses.lean](AllClasses.lean) and [Effective.lean](Effective.lean). Section 5 gives a closed form for $N(c)$. It is a very large bound. The [separate argument for odd moduli](Uniform.md) gives a much smaller explicit threshold if the index is only required modulo $c$.

The implications from 3 to 2 and 2 to 1 are immediate. Our task is to pass from one congruence to an actual representation in that class. The main change from the odd case is that we have to work with **one** lifted index of prescribed parity. We can no longer assume failure for its partner of opposite parity.

## 1. A prescribed lift

Let $K$ be least with $P(K)\ge n$. Write $c=2^j t$ with $t$ odd and put $m=2c$. Assume $K\ge c$.

Take a smooth lift of the same parity as $r$ using the two choices in [section 2 of the finiteness proof](Proof.md#2-two-indices-at-once). By the [odd-modulus lifting lemma](Uniform.md#2-lifting-a-prescribed-index), we can take its offset $X\ge0$ to satisfy $K+X\equiv r\bmod t$ while retaining the parity and all smooth congruences. We then have

$$
P(K+X)\equiv n\pmod{m2^a3^b}
\quad\text{whenever }m2^a3^b\le4K.
$$

Indeed $m2^a3^b=t2^{a+j+1}3^b$. Since $P(K+X)\equiv P(r)\bmod 2^j$ and the two indices have the same parity, the identity

$$
2(P(x)-P(y))=(x-y)(3(x+y)-1)
$$

shows that $K+X\equiv r\bmod 2^{j+1}$. The second factor is odd. Combining the two congruences gives $K+X\equiv r\bmod m$.

It will suffice to prove the following more general fact for $m>0$. Given such an $X$ and $K$ sufficiently large in terms of $m$, we can realize the class of $K+X$ modulo $m$ with a practical summand divisible by $162m$.

## 2. The endpoint product

Put $Q=2^{200}$, $C=3Q$, and let $B\ge67$ be maximal with $Qm3^B\le K$. Assume our class fails. The [stability statement with the fixed factor](Uniform.md#3-stable-remainders) gives a single $d$ with $2d<K$ and for each $67\le b\le B$ a period

$$
K\le m2^{a_b}3^b\le4K,\qquad X\bmod(m2^{a_b}3^b)=d.
$$

Write $E=2(P(K+d)-n)\ge0$. By the factored identity and the lifted congruences, every one of the periods divides $E$. Taking the two endpoints and using coprimality after removing $m$ gives

$$
m2^{a_{67}}3^B\mid E.
$$

First suppose $E>0$. Since $n>P(K-1)$ and $2d<K$, we have $E\le9K(d+1)$. On the other hand,

$$
K^2\le(m2^{a_{67}}3^{67})(Cm3^B)\le C3^{67}mE.
$$

Define $L(m)=18C3^{67}m$. Then $2K\le L(m)(d+1)$. For $K\ge L(m)$ this gives $K\le L(m)d$. This is the lower bound we need on the stable remainder. See [OneLayer.lean](OneLayer.lean).

## 3. When the excess vanishes

If $E=0$, strict increase of $P$ gives $d=0$ and $n=P(K)$. Thus $X\equiv0\bmod m$. We need a representation with index congruent to $K$ itself. This case is handled without any density limit.

Take

$$
D=360717251848678221517212192000
 =2^8 3^5 5^3 7^3 11^2 13^2 17^2 19^2\cdot23\cdot29\cdot31\cdot37\cdot41\cdot43\cdot47.
$$

By the prime-power formula, $\sigma(D)\ge7D$, and $162\mid D$. For $K\ge2^{210}m^2$ there is an integer $z=Dm\,2^a3^b$, with $a\ge1$, satisfying

$$
2z\le K,\qquad 6K\le13z.
$$

Here is the scale choice. Put $D'=D/13$ and choose $j\ge0$ with $2^{20}W\le K<2^{21}W$ for $W=2^j\cdot80D'm$. The [thirteen covering intervals](Proof.md#5-joining-the-scales) give $s=2^u3^v$ with $13sW\le20K\le14sW$. Then $z=2^{j+1}sDm$ satisfies $40z=13sW$ and both inequalities.

Because $1330(Dm)^2\le K\le1330z$, the practical factor $2^a3^b$ is at least $Dm$, so the practical multiplication lemma gives practicality of $z$. Also $\sigma(z)\ge7z$ by scaling every divisor of $D$. Now

$$
P(K)-P(K-2z)=z(6K-6z-1).
$$

The second factor is positive and at most $7z$. Another use of the lemma proves that the difference is practical. Its divisibility and the index class are as required. [Rich.lean](Rich.lean) checks the construction.

## 4. Reaching the stable remainder

Suppose $K\le L(m)d$. Let $R=8L(m)$ and choose $a\ge200$, $b\ge67$ with

$$
\lfloor d/m\rfloor < u=2\cdot2^a3^b
\le (1+1/R)\lfloor d/m\rfloor .
$$

Such a choice exists for all sufficiently large $\lfloor d/m\rfloor$ by [multiplicative density](Within.lean). Section 5 gives a separate integer proof with an explicit threshold.

Let $z=m2^a3^b$. Then $d<2z\le(1+1/R)d\le2d<K$. In particular $b\le B$, and $2z$ divides the stable period at exponent $b$. Hence $X\bmod 2z=d$. With $\delta=2z-d$ we have

$$
50K\delta\le (50/8)d^2\le49z^2.
$$

Take $k=K-\delta$. It has the required class, and $n-P(k)$ is a positive multiple of $z$. For $d\ge1330m^2$ the smooth factor $2^a3^b$ exceeds $m$, making $z$ practical. The size estimate gives

$$
n-P(k)\le 3K\delta\le(147/50)z^2\le z\sigma(z).
$$

The multiplication lemma applies once more. Finally $162m\mid z$ by the lower bounds on $a,b$. This contradicts failure. [AllLifts.lean](AllLifts.lean) proves both the qualitative result and the version with a specified gap bound.

## 5. A fully explicit threshold

The following elementary estimate works for any integer $R>0$. Put

$$
H=9^R,\qquad G(R)=2^{201}3^{67} H^H.
$$

For every $x\ge G(R)$ there is $u=2\cdot2^a3^b$, $a\ge200$, $b\ge67$, with $x<u\le(1+1/R)x$.

To see this, let $q_i$ be the largest power of two at most $3^i$, for $0\le i\le R$. The $R+1$ integers $\lfloor R3^i/q_i\rfloor$ lie between $R$ and $2R-1$. Pick two equal ones. The two cross products $3^iq_j,3^jq_i$ are distinct by their powers of three. Call the larger one $A$ and the smaller one $B$. They are at most $H$, and $A/B\le1+1/R$ since the normalized values $3^i/q_i$ lie in the same interval of width $1/R$ above 1. See [Pigeon.lean](Pigeon.lean).

Take $w=2^{201}3^{67}2^j$ with $j$ largest such that $wB^H\le x$. Then

$$
x<2wB^H\le wA^H
$$

by $(1+1/B)^H\ge1+H/B\ge2$. Replace one factor $B$ at a time by $A$. The first product exceeding $x$ is at most $(1+1/R)x$ and still has the required prime powers. [Reserve.lean](Reserve.lean) proves this with integer inequalities.

With $D_0=2^{1255}3^{10348}$, define

$$
M(m)=2^{210}m^2+665D_0m+L(m)\big(1330m^2+G(8L(m))m\big).
$$

A valid threshold in the theorem is

$$
\boxed{N(c)=3(M(2c)+c)^2+1.}
$$

Indeed $2n\le3K^2$ implies $K\ge M(2c)+c$. The first term of $M$ ensures the size conditions for section 3 and for stability. The second ensures the existence of $B$ by the same bound as in [the odd-modulus proof](Uniform.md#5-every-root-class). In the positive-excess case the last term gives $d\ge1330m^2$ and $\lfloor d/m\rfloor\ge G(8L(m))$. This proves the assertion with no ineffective constants. [Effective.lean](Effective.lean) keeps the powers symbolic.
