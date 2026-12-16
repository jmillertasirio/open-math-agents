# Finiteness of the exceptional set for practical plus pentagonal

**Theorem.** Every sufficiently large natural number can be written as $p+P(k)$, where $p$ is practical and $P(k)=k(3k-1)/2$ for an integer $k\ge0$.

This is the case $s=5$ of [Somu and Tran, Conjecture 13, JIS 27 (2024)](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The proof is formalized in [Eventual.lean](Eventual.lean) and its dependencies. The sharper maximum in [OEIS A373421](https://oeis.org/A373421) is a separate question.

The idea is to follow the same pentagonal index through a family of moduli built from powers of two and three. A failed representation would force its remainders to agree as ordinary integers over a long range. Two choices of the index have opposite parity, so at least one of these constant remainders has to be large. A slightly larger smooth period then gives a representation.

## 1. A criterion for success

Write $\sigma(m)$ for the sum of the positive divisors of $m$. We use the practical multiplication lemma. If $m$ is practical and $1\le t\le \sigma(m)+1$, then $mt$ is practical. The [parent reduction](../../reductions/oeis-a373421.R1.H2.R2.lean) includes this lemma, the practicality of $m=2^a3^b$ for $a\ge1$, and the density lemma used in the final step.

If $a\ge6$ and $b\ge4$, then $5184=2^6 3^4$ divides $m$. Scaling all its divisors by $m/5184$ proves

$$
\sigma(m)\ \ge\ \frac{15367}{5184}m\ \ge\ \frac{147}{50}m.
$$

Fix a positive integer $n$, and let $K$ be the least index with $P(K)\ge n$. Take an index $x$ such that $P(x)\equiv n\pmod m$. Its remainder modulo $2m$ has the same property. Any $k<K$ in that residue class works if

$$
50(n-P(k))\le147m^2.
$$

Indeed $n-P(k)$ is then $m$ times a positive integer at most $\sigma(m)$. We will use two sufficient tests. First, if $5K\le7m$, then $n\le 3K^2/2\le147m^2/50$. Second, for $k<K$ we have

$$
n-P(k)\le P(K)-P(k)\le3K(K-k).
$$

Thus $50K(K-k)\le49m^2$ also suffices. See [Capacity.lean](Capacity.lean).

## 2. Two indices at once

Put $A=4K$ and $M=2^A3^A$. There are two indices $K+X,K+Y$ whose pentagonal numbers equal $n$ modulo $M$, with

$$
X\equiv Y\pmod{3^A},\qquad X\not\equiv Y\pmod 2.
$$

To get one index, the even-index polynomial $P(2v)=v(6v-1)$ permutes the residues modulo $M$. The difference of two values factors as $(v-u)(6(v+u)-1)$, with the second factor coprime to $M$. Given a root $x$, choose $y$ by the Chinese remainder theorem so that $y\equiv x\bmod 3^A$ and $3(x+y)\equiv1\bmod 2^{A+1}$. The identity

$$
2(P(y)-P(x))=(y-x)(3(y+x)-1)
$$

proves the other congruence and the parity changes. Add multiples of $2M$ to put both indices at or above $K$. Every smooth modulus $m\le4K$ used below divides $M$. [Indices.lean](Indices.lean) proves the simultaneous congruences.

## 3. A finite calculation with 99 periods

Here and below a remainder is the least nonnegative one. Set

$$
Q=2^{168},\qquad p_i=2^{168-\lfloor\log_2(3^i)\rfloor}3^i\qquad(0\le i\le98).
$$

Thus $Q\le p_i<2Q$. The following lemma is a calculation involving integers only.

**Lemma.** Suppose $Z$ is a natural number and all of the following inequalities hold for each $i$.

$$
Z\bmod p_i\le p_i-\left\lfloor\frac{13Q}{20}\right\rfloor
$$

$$
Z\bmod t\le t-\left\lfloor\frac{7t^2}{20Q}\right\rfloor
\quad\text{for }t=p_i/2^j,\quad 1\le j\le5.
$$

Then $Z\bmod p_i<Q/20$ for $52\le i\le64$. These thirteen remainders are equal.

**Verification.** Adjacent periods have a common divisor $g=p_{i+1}/3$ with both periods at most $4g$. Their remainders therefore differ by $jg$ for some integer $-3\le j\le3$. Let $S_i$ be the subset of $[0,p_i)$ allowed by the six inequalities. Propagate sets from left to right, starting with $L_0=S_0$ and using

$$
L_{i+1}=S_{i+1}\cap\bigcup_{j=-3}^{3}(L_i+jg).
$$

Use the reverse recurrence starting at 98 for $R_i$. The exact remainder must lie in $L_i\cap R_i$. The propagation may keep additional possibilities, which only strengthens the test on the computed sets.

[Shifts.lean](Shifts.lean) rounds sets outwards to blocks of length $2^{155}$. A positive or negative shift includes both neighboring rounded values. [Concentration.lean](Concentration.lean) checks by kernel evaluation that every middle intersection fits in the first 400 blocks. Since $400\cdot2^{155}<Q/20$ and $g>Q/20$, two consecutive middle remainders must be equal.

As an independent check, [residues.py](residues.py) intersects lists of closed integer intervals without rounding. It finds that the largest upper endpoint of any middle intersection is

$$
13705784478464849765411019847475352752502188092484 < 0.036633 Q.
$$

## 4. Why failure forces the inequalities

Suppose $n$ has no representation. Choose $w=2^u3^v$ with $u\ge6$, $v\ge4$ and

$$
13Qw\le20K,\qquad 10K\le7Qw.
$$

Use either offset $X$ from section 2 and put $Z=\lfloor X/w\rfloor$. For every $i$ and every $0\le j\le5$ the period $wt$, where $t=p_i/2^j$, is twice an eligible smooth modulus $m\le4K$ from section 1.

For $j=0$, $7m\ge5K$. If $K+(X\bmod wp_i)\ge wp_i$, subtracting the period gives an index in $[0,K)$ and a representation. Hence $K+(X\bmod wp_i)<wp_i$. Dividing by $w$ gives the first inequality of the lemma.

For $1\le j\le5$ let $D=w\lfloor 7t^2/(20Q)\rfloor$. Then $t\le Q$, $D\le K$ and

$$
50KD\le50\left(\frac{7Qw}{10}\right)\left(\frac{7wt^2}{20Q}\right)
=49m^2.
$$

If $(X\bmod wt)+D\ge wt$, then $k=K+(X\bmod wt)-wt$ is in $[K-D,K)$ and passes the second test. This is impossible. Divide by $w$ to get the remaining inequalities.

Now $X\bmod wp_i=w(Z\bmod p_i)+(X\bmod w)$. Section 3 therefore gives equal remainders of $X$ for all middle periods $wp_i$. Each remainder is strictly below $K/2$. See [Screen.lean](Screen.lean).

## 5. Joining the scales

Fix $b\ge67$ with $2^{200}3^b\le K$. We can choose $w$ as in section 4 for which two consecutive middle periods have ternary exponents $b$ and $b+1$.

In detail, set $F=Q2^{26}3^{b-63}\le K$ and choose $j$ with $2^jF\le K<2^{j+1}F$. Let $D=2^jQ2^6 3^{b-63}$. Then $2^{20}D\le K<2^{21}D$. The intervals $[13s,14s]$ for the following values of $s=2^a3^c$, in order, cover $[20\cdot2^{20},20\cdot2^{21}]$.

| $a$ | 19 | 8 | 16 | 5 | 13 | 21 | 10 | 18 | 7 | 15 | 4 | 12 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $c$ | 1 | 8 | 3 | 10 | 5 | 0 | 7 | 2 | 9 | 4 | 11 | 6 | 1 |

Choose $s$ with $13sD\le20K\le14sD$. Then $w=sD/Q$ works, and $i=63-c$ lies between 52 and 63. The two periods $wp_i,wp_{i+1}$ have the required exponents.

For a fixed $b$, two periods $2^a3^b$ are comparable by divisibility. When both periods are at least $K$ and the corresponding remainders are less than $K/2$, the remainders agree. Thus equality propagates through the entire range. For $B$ maximal with $2^{200}3^B\le K$, assuming $B\ge67$, each offset has one stable remainder $d<K/2$ at every ternary exponent $67\le b\le B$. More precisely, at each such exponent there is an $a$ with

$$
K\le2^a3^b,\qquad X\bmod(2^a3^b)=d.
$$

This is the main conclusion of [Layers.lean](Layers.lean).

## 6. A final period

The two stable remainders at $B$ agree modulo $3^B$ and have opposite parity, by section 2. At least one, say $d$, satisfies

$$
3^B\le d<K/2,\qquad K<Cd,\qquad C=3\cdot2^{200}.
$$

Here we used the maximality of $B$. See [Separate.lean](Separate.lean).

For all sufficiently large $d$, multiplicative density of $2^a3^b$ gives $m=2^a3^b$ with $a\ge200$, $b\ge67$ and

$$
d<2m\le d+\frac{d}{8C}.
$$

Indeed the parent reduction proves the density statement from the irrationality of $\log 2/\log 3$. Apply it above $(1+1/(32C))d$ with ratio $1+1/(32C)$ and minimum exponents 201 and 67, to obtain $2m$.

Now $2m\le K$, hence $b\le B$. The stable remainder at $b$ descends to $X\bmod 2m=d$ by divisibility. Put $D=2m-d$. Then $0<D\le K$ and

$$
50KD\le \frac{50}{8}d^2 < 49m^2.
$$

The index $K-D$ passes the second test of section 1, a contradiction. As $K$ tends to infinity with $n$, so does $3^B$. The density statement thus applies eventually.

[Close.lean](Close.lean) formalizes this contradiction. [Eventual.lean](Eventual.lean) concludes that the exceptional set is finite. The argument does not give a practical search bound for its largest element.
