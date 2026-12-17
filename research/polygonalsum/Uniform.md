# Prescribing the practical factor and the pentagonal index

Let $P(k)=k(3k-1)/2$ with $k\ge0$. A positive integer is practical if every positive integer up to it is a sum of distinct divisors of it.

**Theorem.** Let $c$ be a positive odd integer. Suppose

$$
n\ge \max\left(10^{10636}c^2,\,3\,000\,000c^4\right).
$$

For every $r$ such that $P(r)\equiv n\pmod c$, there are nonnegative integers $m,k$ with

$$
n=m+P(k),\qquad m\text{ practical},\qquad 162c\mid m,\qquad k\equiv r\pmod c.
$$

In particular, a representation with $c\mid m$ exists **if and only if** the congruence $P(r)\equiv n\pmod c$ has a solution. The necessity holds at every size. [Uniform.lean](Uniform.lean) proves the theorem and this equivalence.

For $c=1$ every sufficiently large target gets a practical summand divisible by 162. For $c=5$ and $n\equiv1\pmod5$, the only root is $r\equiv1\pmod5$, and the theorem forces a practical summand divisible by 810. It applies to $10^{10638}+1$, for example.

There is a much smaller bound if we only need one representation and there are two roots. Write $K$ for the first index with $P(K)\ge n$.

**Two-root theorem.** If $K\ge2^{202}c^2$, at most one root class can fail to occur with the prescribed divisibility $162c\mid m$. In particular, for $c$ coprime to 6, a root $r$ with $6r\not\equiv1\pmod c$ suffices to obtain a representation with a practical multiple of $c$. See [Split.lean](Split.lean).

## 1. Keep the common factor in every period

We use the [finiteness proof](Proof.md) and the [effective version](Explicit.md). The new ingredient is to use periods $2m$ with

$$
m=ct,\qquad t=2^a3^b,\qquad a\ge1,\quad b\ge4.
$$

All satisfy $162c\mid m$. We will ensure $K\le1330m$. When $K\ge1330c^2$, this gives $t\ge c$. The number $t$ is practical and $c\le t\le\sigma(t)$, so $ct$ is practical by the multiplication lemma. Also

$$
\sigma(ct)\ge c\,\sigma(t)
$$

by multiplying each divisor by $c$. This does not require coprimality. The lower bound for $\sigma(t)/t$ therefore applies to $\sigma(m)/m$ too. If $k<K$ comes from the index class $K+X$ modulo $2m$ and $n-P(k)$ is a multiple of $m$ at most $m\sigma(m)$, then it is practical, is divisible by $162c$, and the index class modulo $c$ has been preserved. See [Factors.lean](Factors.lean).

## 2. Lifting a prescribed index

Write $c=3^j u$ with $\gcd(u,6)=1$ and set $M=2^{4K}3^{4K}$. Start with a smooth offset $Z$ as in section 2 of the finiteness proof. Use the Chinese remainder theorem to choose

$$
X\equiv Z\pmod{2M},\qquad K+X\equiv r\pmod u.
$$

For every $m=c2^a3^b\le4K$, the smooth part $2^a3^{b+j}$ divides $M$. We have $P(K+X)\equiv n\pmod m$ by coprimality. Also $P$ is injective modulo $3^j$, since

$$
2(P(v)-P(w))=(v-w)(3(v+w)-1)
$$

and the second factor is a unit modulo $3^j$. Taking $m=c$ gives $K+X\equiv r\pmod{3^j}$ and thus $K+X\equiv r\pmod c$. This uses $c\le K$, satisfied in both theorems.

For the first theorem, take two offsets of opposite parity for the **same** root class. Their smooth parts agree modulo $3^{4K}$. They also agree modulo $c$. Hence they agree modulo $c3^{B+126}$ whenever $B\ge67$ and $3^B\le K$, since $j+B+126\le4K$.

For the two-root theorem use the **same** smooth offset for two different classes. The resulting $X,Y$ agree modulo $2M$. [FactorRoots.lean](FactorRoots.lean) proves the lifting and congruence facts.

## 3. Stable remainders

Suppose the class of $K+X$ fails. In sections 3 to 5 of the finiteness proof replace the scale $w$ by $c$ times a smooth number. The normalized inequalities on $\lfloor X/w\rfloor$ are unchanged. In the 99-period calculation $2m\ge w2^{168}/32$ and $10K\le7\cdot2^{168}w$, so $K\le64m$. The exponents of two and three in the smooth part of $m$ are at least 6 and 4.

More precisely, for any $B\ge67$ with $c2^{194}3^{B-63}\le K$, there is a single $d$ with $2d<K$ such that for every $67\le b\le B$ there is an $a$ with

$$
K\le c2^a3^b\le4K,\qquad X\bmod(c2^a3^b)=d.
$$

The choice of scale uses the same covering intervals, with the starting factor $F$ in section 5 multiplied by $c$. The explicit upper bound on each period ensures that its smooth part divides $M$. See [FactorScreen.lean](FactorScreen.lean) and [FactorLayers.lean](FactorLayers.lean).

## 4. Two distinct roots

Suppose two different root classes fail and lift them using the same $Z$. Take

$$
B=67+\lfloor\log_3 c\rfloor+1.
$$

Then $c3^{67}\le3^B\le 3c3^{67}$ and $c2^{194}3^{B-63}\le2^{202}c^2\le K$. Let $d,e$ be the stable remainders. At $b=67$ take $a$ to be the smaller of the two available dyadic exponents. Then $K\le c2^a3^{67}$ and $d\equiv e\pmod{2^a}$ by the common smooth offset. At $b=B$ we similarly have $d\equiv e\pmod{3^B}$. Thus $d,e$ agree modulo

$$
2^a3^B\ge c2^a3^{67}\ge K.
$$

Both lie below $K/2$ so they are equal. This is impossible because they retain the different residues of $X$ and $Y$ modulo $c$.

If $\gcd(c,6)=1$ and $6r\not\equiv1\pmod c$, the index $s\equiv3^{-1}-r\pmod c$ gives a different root by the factored identity in section 2. This concludes the two-root theorem.

## 5. Every root class

Write $D_0=2^{1255}3^{10348}$. The numerical assumptions of the first theorem imply

$$
K\ge665D_0c,\qquad K\ge1330c^2,
$$

using $2n\le3K^2$ and the integer comparisons $3(665D_0)^2<2\cdot10^{10636}$ and $3\cdot1330^2<6\,000\,000$.

Take $B$ maximal with $2^{200}c3^B\le K$. We have $B\ge67$ and section 3 applies. Suppose a prescribed class fails and lift it with opposite parities. For the terminal calculation in [Explicit.md](Explicit.md) use $w=c3^B$. The normalized offsets agree modulo $3^{126}$ and have opposite parity. The lower bound on $\sigma(m)/m$ holds by section 1. All the periods used in that calculation are at least $K/16$ because the primary period is at least $K$ and there are at most four halvings. The smooth part of each half-period is divisible by 162. The same 16 intervals and four forbidden distances therefore prove that one stable remainder, say $d$, satisfies $K\le665d$. See [FactorTerminal.lean](FactorTerminal.lean) and [FactorBridge.lean](FactorBridge.lean).

Now $\lfloor d/c\rfloor\ge D_0$. Apply the explicit gap lemma to that integer and multiply by $c$ to get $m=c2^a3^b$ with $a\ge200$, $b\ge67$ and

$$
d<2m,\qquad 2720\cdot2m\le 2721c\lfloor d/c\rfloor\le2721d.
$$

In particular $K\le665d<1330m$ and $2m\le2d<K$. By maximality $b\le B$. The period $2m$ divides the stable period at $b$, so $X\bmod 2m=d$. The index $k=K+d-2m$ is in the prescribed class and the gap estimate gives $50K(2m-d)\le49m^2$. This is the second sufficient test in section 1 of the finiteness proof. It produces the required practical multiple of $162c$, a contradiction. [FactorHit.lean](FactorHit.lean) verifies the last step.
