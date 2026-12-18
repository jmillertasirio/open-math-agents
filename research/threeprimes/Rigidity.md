# The local theorem for three primes

[Amplification.lean](Amplification.lean) proves `ThreePrimes.Sol.local_law` for a product of three distinct primes. The [statement](Linkage.lean) involves only natural numbers, divisibility and inequalities. Sections 1–5 give the mathematical proof, including the compactness argument. [Section 6](#6-an-effective-version) explains how to search for the constants with exact rational arithmetic. The search is a separate mathematical corollary.

## 1. Statement

Let $R=pqr$ with $p,q,r$ three distinct primes. Write
$$
\mathcal M(C,K,X,m)
$$
if there is no integer $h$ satisfying all four conditions
$$
0<h,\qquad h\le K,\qquad CKh\le m^2,\qquad X+h\equiv K\pmod m .
$$

**Local theorem.** For every positive integer $C$ there exist integers $D>0$ and $N\ge0$ with the following property. Let $K,X,m$ be nonnegative integers with
$$
0<m\le K<Rm,\qquad R^N\mid m.
$$
Suppose $\mathcal M(C,K,X,(m/b)R^a)$ for all $0\le a\le N$ and every positive divisor $b$ of $R^N$. Then some nonnegative integer $Y$ satisfies
$$
Y\equiv DX\pmod m,\qquad 2R^2|Y-DK|<K .
$$

Only the three primes and $C$ determine $D,N$. In particular they are independent of $X$, which may be much larger than $K$.

## 2. A space of compatible residues

Let $\mathbb T=\mathbb R/\mathbb Z$ and write $[x]$ for reduction to $\mathbb T$. Use the compact metrizable abelian group
$$
G=\{x\in\mathbb T^{\mathbb N}:R x_{j+1}=x_j\text{ for every }j\ge0\}.
$$
It is closed in a countable product of circles. Write
$$
\lambda(t)_j=[t/R^j].
$$
This gives an injective additive map from $\mathbb R$ to $G$. Its image will be called the real line in $G$. The only torsion point on this line is zero.

Let $U$ consist of the positive rationals $p^a q^b r^c$ with arbitrary integer exponents. Every $u\in U$ can be written $b/R^k$ with $k\ge0$ and $b$ a positive divisor of some $R^l$. Set
$$
(ux)_j=b x_{j+k}.
$$
Compatibility makes this independent of the expression for $u$. It gives a group of continuous automorphisms with $u\lambda(t)=\lambda(ut)$. All statements about $u$ tending to 1 refer to its **ordinary real** value. We only use continuity in $x$ with a multiplier fixed.

For $L\ge1$ coprime to $R$, write $U_L$ for those $u=b/R^k$ with $b\equiv R^k\bmod L$. Such multipliers fix every point killed by $L$. The order of any torsion point is coprime to $R$ because multiplication by $R$ is invertible. We say $x$ is of real plus torsion form if $x=\lambda(t)+z$ with $z$ torsion. Equivalently a positive integral multiple of $x$ belongs to the real line.

We will use the following elementary approximation fact.

**Two powers.** For distinct primes $q,r$ and a positive integer $M$, every sufficiently large interval $(aT,bT)$ with fixed $0<a<b$ contains a product $q^{Mi}r^{Mj}$ with $i,j\ge0$.

Indeed, put $Q=q^M$, $S=r^M$. The infinitely many numbers $Q^i/S^{\lfloor\log_S Q^i\rfloor}$ are distinct in $[1,S)$. Taking a quotient of two very close ones, and inverting if necessary, gives integers $A>B>1$ with $1<A/B<b/a$, where one is a positive power of $Q$ and the other of $S$. Choose the quotient closer to 1 than either $Q$ or $S$ to ensure both exponents are positive. The intervals $[B^n,A^n]$ overlap consecutively for all large $n$. Within each interval the successive products $B^{n-j}A^j$ have ratio $A/B$. For example, first place $cT$ in such an interval with $a<c<bB/A$, then round up to a product. This proves the fact.

It follows that $U_L$ is dense in the positive reals. Use $M$ with $p^M,q^M,r^M\equiv1\bmod L$ and divide the products by arbitrarily large $p^{Mn}$.

## 3. Small differences can be enlarged

**Lemma.** Let $d_i\to0$ in $G$, with each $d_i$ outside the real line. Fix $L$ coprime to $R$ and $z\in G$. There is a subsequence and there are $u_i\in U_L$ along that subsequence with
$$
u_i\to1,\qquad u_i d_i\to z .
$$

Choose $t_i\to0$ with $[t_i]=(d_i)_0$. Subtract $\lambda(t_i)$, which contributes a term tending to zero after any multipliers tending to 1. We now have nonzero points $x_i\to0$ with $(x_i)_0=0$.

For a prime $p\mid R$ define the $p$ coordinates
$$
y_{i,k}=(R/p)^k(x_i)_k .
$$
Then $p y_{i,k+1}=y_{i,k}$ and $p^k y_{i,k}=0$. For each $i$ some prime has a nonzero coordinate, since the three integers $(R/p)^k,(R/q)^k,(R/r)^k$ have gcd 1. Pass to a subsequence with this prime fixed and call it $p$. Let $l_i\ge1$ be the first nonzero index. For any fixed $k$ the values $y_{i,k}$ tend to zero in a finite group, so $l_i\to\infty$. For $k=l_i-1+e$ with $e\ge1$ we have
$$
y_{i,k}=[h_i/p^e],\qquad p\nmid h_i .
$$
Indeed $p^{e-1}y_{i,k}$ has order exactly $p$.

Fix for now a target coordinate $j$, a tolerance $\eta>0$ there and a positive tolerance for $|u-1|$. We can take $j$ arbitrarily large subject to being a multiple of a fixed $M$ with $p^M,q^M,r^M\equiv1\bmod L$. Enlarge $M$ so $Q=q^M$ satisfies $Q\equiv1\bmod p$ and, if $p=2$, $Q\equiv1\bmod4$. Put $c=v_p(Q-1)$. For $e>c$ the powers of $Q$ modulo $p^e$ are **all** the units congruent to 1 modulo $p^c$. To check this, the binomial expansion gives
$$
v_p(Q^{p^a}-1)=c+a.
$$
At each step the first term gains exactly one power of $p$ and the later terms have larger valuation, including for $p=2$ since $c\ge2$ then. Thus the order is $p^{e-c}$, the size of the indicated subgroup.

Choose $E>c$ with $p^{c-E}<\eta$. For each $i$, take $e$ in $[E,E+M-1]$ so $k=l_i-1+e$ is a multiple of $M$. As $a$ runs through $0,\ldots,p^{e-c}-1$, the quantities
$$
[Q^a h_i/p^e]
$$
are a grid of spacing $p^{c-e}$. Choose $a$ to get within $\eta$ of $z_j$. Both $e$ and $a$ have bounds independent of $i$ at this fixed accuracy.

Choose a common multiple $B$ of $M$ and $\varphi(p^{E+M})$. By the two-powers fact, for all sufficiently large $i$ we can choose $v,w\ge0$ so that
$$
u=\frac{R^j Q^a q^{Bv}r^{Bw}}{p^k}
$$
is within the prescribed tolerance of 1. The real target $p^k/(R^j Q^a)$ tends to infinity. This multiplier is in $U_L$, and
$$
(ux_i)_j=Q^a q^{Bv}r^{Bw} y_{i,k}=[Q^a h_i/p^e].
$$
Here division by $p^k$ at coordinate $j$ is followed by the factor $R^j$, leaving exactly the $p$ coordinate at $k$. The two extra powers are 1 modulo $p^e$.

Finally let $j$ tend to infinity through multiples of $M$, taking $\eta<R^{-j}/(j+1)$ and $|u-1|<1/(j+1)$. Choose a sufficiently late, strictly increasing index at each step. An error at coordinate $j$ increases by at most $R^{j-t}$ at any fixed earlier coordinate $t$. This gives the claimed convergence. The two primes other than $p$ are essential in this proof because they let us tune the real size while preserving the selected residue.

## 4. A compact set with an excluded interval

Fix $C_0\ge1$. Let $F$ be the set of all $x\in G$ satisfying all the exclusions below.
$$
(ux)_0\ne[-e]\qquad
\left(u\in U,\quad 0<e<1,\quad C_0e<u,\quad C_0ue<1\right).
$$
These are open intervals to avoid, so $F$ is closed. We use a slightly stronger observation. If $x_i\in F$, $u_i\in U$, $u_i\to1$ and $u_i x_i\to x$, then $x\in F$. Otherwise for some fixed $u$ a point of the forbidden open interval is hit. Representatives of $(u u_i x_i)_0$ can be chosen converging to $-e$, and all the strict inequalities still hold with $u u_i$ in place of $u$ for large $i$.

A point of real plus torsion form in $F$ is torsion. Write it as $\lambda(t)+y$ with $Ly=0$. For $u\in U_L$ its first coordinate after multiplication is $[ut]+y_0$. If $t\ne0$, choose a positive real $T$ with $[Tt]+y_0=0$. Multipliers from $U_L$ sufficiently close to $T$ on the side where $(u-T)t<0$ hit the excluded interval. This uses the density proved above and the positive length of the interval near $T$.

**Claim.** $F$ is finite and consists of torsion points.

Choose $L=R^a-1>C_0$ and a point $\tau$ killed by $L$ with $\tau_0=[1/L]$. For example take $\tau_j=[R^{(a-1)j}/L]$. Given $x\in F$, put
$$
S=\{y:\exists u_i\in U_L,\ u_i\to1,\ u_i x\to y\}.
$$
Then $x\in S\subset F$ and $S$ is closed, since it is the slice at 1 of the closure of $\{(u,ux):u\in U_L\}$. If $y\in S$, $v_i\in U_L$, $v_i\to1$ and $v_i y\to z$, then $z\in S$. For each fixed $i$, choose a multiplier sending $x$ close enough to $y$ that the subsequent application of $v_i$ introduces error less than $1/i$, and choose the first multiplier within $1/i$ of 1. This diagonal argument uses only continuity of each fixed $v_i$.

Take the largest $b$ for which
$$
A_b=\{y:y+j\tau\in S\text{ for }0\le j<b\}
$$
is nonempty. Such $b$ exists since $b=1$ works and $b=L$ is impossible. On the first circle coordinate the $L$ points would form a grid of spacing $1/L$ and would hit the forbidden interval of length $1/C_0$ at $u=1$. The set $A_b$ is closed and has the same stability under limits as $S$ because $U_L$ fixes $\tau$. No two members of $A_b$ can differ by $\tau$, by maximality of $b$.

Choose $y\in A_b$ and distinct $u_i\in U_L$ tending to 1. Pass to a subsequence with $u_i y\to z\in A_b$. If $y$ is not of real plus torsion form, at most one $u_i y-z$ can lie on the real line. Indeed subtracting two such relations and clearing the rational denominators would put a nonzero integer multiple of $y$ on the real line. Apply the lemma to the remaining differences, targeting $\tau$. It gives $v_i\in U_L$ tending to 1 with $v_i(u_i y-z)\to\tau$. Pass to a further subsequence with $v_i z\to z'$. Both $z'$ and $z'+\tau$ belong to $A_b$, the latter by applying the stability assertion to $v_i u_i$ and $y$. This contradicts maximality. Thus $S$ contains a torsion point $y$.

If $x$ itself is not of real plus torsion form, take $u_i\to1$ with $u_i x\to y$ as in the definition of $S$. None of $u_i x-y$ lies on the real line. Apply the lemma with the order of $y$ as congruence modulus, targeting a point $z$ such that $(y+z)_0$ lies in the forbidden interval at 1. Such a $z$ can be chosen on the real line. Since the new multipliers fix $y$, the limit of the combined multiples of $x$ is $y+z$, contradicting the exclusion. We conclude that every $x\in F$ is torsion.

Finally, an infinite $F$ would have distinct $x_i\in F$ converging to $y\in F$ with $x_i\ne y$. The nonzero torsion points $x_i-y$ lie outside the real line. Repeating the last application of the lemma, now to $x_i-y$, puts a forbidden point in $F$ by the stability observation for varying $x_i$. This proves the claim.

## 5. Recover the integer assertion

Use $C_0=CR$. Choose a positive integer $D$ killing the finite set $F$, for instance the product of its point orders. If no $N$ works with this $D$, take counterexamples $K_i,X_i,m_i$ with $N=i$. Pass to a subsequence such that
$$
x_i=\lambda((X_i-K_i)/m_i)\ \longrightarrow\ x\in G.
$$

We have $x\in F$. Otherwise let $u=b/R^a$ and $e$ witness a violation. For sufficiently large $i$ we have $a\le i$, $b\mid R^i$, and $m_i'=m_i/u=(m_i/b)R^a$ is a positive integer. Since $(u x_i)_0\to[-e]$, there exist $e_i\to e$ with
$$
[(X_i-K_i)/m_i']=[-e_i].
$$
Thus $h_i=e_i m_i'$ is an integer and $X_i+h_i\equiv K_i\bmod m_i'$. For all sufficiently large $i$,
$$
0<e_i< u/C_0\le K_i/m_i',
\qquad C(K_i/m_i')e_i<CRu e_i<1 .
$$
This contradicts $\mathcal M(C,K_i,X_i,m_i')$.

Now $D x_i\to0$. Hence some integer $Y_i\equiv D X_i\bmod m_i$ satisfies $|Y_i-D K_i|<m_i/(2R^2)$ for all sufficiently large $i$. As $m_i\le K_i$ and $D\ge1$, this is a positive integer satisfying the required inequality. This final contradiction proves the local theorem.

## 6. An effective version

Fix $R,C$ and write $C_0=CR$. There is a terminating search for a suitable pair $D,N$, even though the proof of finiteness of $F$ gives no bound on the orders of its points. For each pair put
$$
W=R^N,\qquad U_N=\{b/R^a:0\le a\le N,\ b\mid W,\ b>0\},\qquad
\delta_u=\min(u,1/u)/C_0,\qquad \rho=1/(2R^2).
$$

Test whether the following **open** intervals cover $[0,W]$.
$$
\left(\frac{k-\delta_u}{u},\frac{k}{u}\right)
\quad(u\in U_N,\ 1\le k\le uW),\qquad
\left(\frac{j-\rho}{D},\frac{j+\rho}{D}\right)
\quad(0\le j\le DW).
$$
Here $j,k$ are integers. The endpoints are rational and $uW$ is integral.

**Sufficiency.** Suppose the intervals cover. Given the hypotheses of the local theorem, take $t=(X-K)/m$ reduced modulo $W$ to $[0,W)$. Membership in a first interval would give $e=k-ut$ in $(0,\delta_u)$. Put $m'=m/u$. Then $h=em'$ is integral because $h=km'-mt$ and $mt$ is integral. We have $X+h\equiv K\bmod m'$, $0<h\le K$ and $CKh<(m')^2$ as in Section 5. This contradicts the hypotheses. Thus $|Dt-j|<\rho$ for some $j$. Take $Y=DK+m(Dt-j)$. It is an integer congruent to $DX$ modulo $m$, and $|Y-DK|<\rho m$ makes it positive and sufficiently close.

**Termination.** Keep a $D$ killing $F$ as in Section 5. If every $N$ fails, take an uncovered real $t_N$ for each $N$. A subsequence of $\lambda(t_N)$ converges in $G$. Its limit belongs to $F$ since any fixed $u\in U$ eventually occurs in every $U_N$ and the excluded intervals are open. But then $[Dt_N]$ tends to zero along that subsequence, so eventually $t_N$ lies in a second interval. This is impossible. Consequently enumeration by increasing $D+N$ finds a successful pair. One need never identify $F$ or know which $D$ kills it in advance.

[cover.py](cover.py) tests one pair. Starting at zero, it advances to the greatest right endpoint among the intervals containing the current point. Each advance certifies all points up to, but excluding, that endpoint. It checks the endpoint itself on the next iteration. If no interval contains it, the point is a witness that this sufficient test fails. Each advance strictly increases the endpoint in a finite set, so the test terminates. The search for a pair is only an effectiveness argument. No feasible runtime for the intended parameters is asserted.

## How the Lean proof fits together

The formal proof uses the same theorem statement, with two strict natural number inequalities in `Close` in place of the absolute value. Some steps are organized differently to make the limits and choices explicit.

* [Axis.lean](Axis.lean) represents $G$ by the predicate `Valid R` on sequences of circle elements. The space of all sequences is compact. The proof checks compatibility after each operation and when taking limits. A `Scale` stores the numerator and the exponent of the denominator. No quotient on these presentations is needed.
* [LogSteps.lean](LogSteps.lean) uses recurrence on the circle to get two close multiples of logarithms, then interpolates between them. [Tune.lean](Tune.lean) proves both the two-powers estimate and `DenseScales`.
* [CircleGrid.lean](CircleGrid.lean) counts the orbit at a single coordinate. [Rotation.lean](Rotation.lean) obtains the required multiplicative order using Mathlib's `ZMod.orderOf_one_add_mul_prime_pow`. [PrimeAxis.lean](PrimeAxis.lean) detects a prime at the first nonzero coordinate. [MatchScale.lean](MatchScale.lean) and [PrimeMatch.lean](PrimeMatch.lean) tune the multiplier without changing the selected residue.
* [NearZero.lean](NearZero.lean) subtracts a small real parameter to make a whole initial segment of the difference zero. It shifts the sequence to treat an arbitrary target coordinate as coordinate zero. [Amplification.lean](Amplification.lean) chooses accuracy $1/((j+1)R^j)$ there, which ensures convergence at each earlier coordinate. The selected indices tend to infinity, which suffices for the limit argument.
* [Exclusion.lean](Exclusion.lean) proves stability of the forbidden interval condition. In `Hit`, the two strict bounds imply $e<1$ when $C_0\ge1$. [Torsion.lean](Torsion.lean) and [LineEscape.lean](LineEscape.lean) rule out a nonzero real component. [Reach.lean](Reach.lean) proves transitivity of the limiting action.
* [Progressions.lean](Progressions.lean) takes $L=Rb-1>C_0$ and $\tau_j=b^j[1/L]$. Instead of maximizing the progression length, it shows that the absence of a reachable torsion point would produce progressions of every length. Length $L$ already contradicts the excluded arc. [Rigidity.lean](Rigidity.lean) proves that a single integer kills all surviving points. If this failed, one could choose a sequence whose $i$-th point survives multiplication by $i!$. A torsion limit would contradict the isolation argument. This gives the exact conclusion needed without a separate cardinality argument.
* [Recover.lean](Recover.lean) converts an interval hit into the integer $h$, and a small representative into $Y$. [CompactLaw.lean](CompactLaw.lean) supplies the uniform exponent $N$ by compactness. The final theorem [local_law](Amplification.lean) supplies both inputs to `local_of_actions`, namely `dense` and `amplification`.

## Background

The use of compact invariant sets and arithmetic progressions is motivated by [Furstenberg's work on disjointness and Diophantine approximation](https://doi.org/10.1007/BF01692494). For the broader setting of restrictions on multiplicative actions, see [Wang on commuting non-hyperbolic toral automorphisms](https://arxiv.org/abs/1101.0321). The proof here uses the three prime coordinates directly and invokes no orbit-classification theorem.
