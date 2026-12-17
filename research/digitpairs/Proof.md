# Why small prime factors cannot support the construction

## What the samples force

Store the digits of each word with the units digit first, as in the project. Write $w$ for the width of the upper repeated block and $W=10^w-1$. Let $B$ be the value of that block and $E$ the value obtained by replacing each digit by its absolute difference from the next digit, with the last digit compared to the first. Let $H$ be the value of the fixed upper part and $J$ its ordinary adjacent difference value. The lowest digit of $H$ is the first digit $b$ of the block.

The first three samples are taken at $s=0,1,1+10^w$. Both the input value and its difference value are quadratic in $s$. Their leading coefficients come from reading the upper repeated block and the upper fixed part, shifted by the insertions lower down. This calculation in [Reading](Reading.lean) works for either reader. Comparing the three values with the prescribed triangular indices forces

$$
d_i^2=2\cdot 10^e W(B+WH), \qquad
d_j^2=2\cdot 10^e W(E+WJ).
$$

Here $e$ counts the fixed digits below the upper block and $d_i,d_j$ are strictly positive. See [Leading](Leading.lean).

Cancel $g=\gcd(W,B,E)$ and put $Q=W/g$, $x=B/g$, $z=E/g$. At each prime $p\mid Q$, at least one of $x,z$ is a unit. For instance, if $p\nmid x$, the first square equals $2\cdot 10^e g^2 Q(x+QH)$ and the final factor is a unit at $p$. As $Q$ is coprime to ten, the valuation of $Q$ at $p$ is even. The other equation works when $p\nmid z$. Thus $Q$ is a square by [Den](Den.lean).

If $W\mid 9B$ the block is constant, $9B=Wb$ and $E=0$. The equations then require

$$
(3d_i)^2 J=d_j^2(9H+b).
$$

If $H$ is a repdigit then $J=0$, contradicting positivity. Otherwise let $t$ be the length of the trailing run of $b$ in $H$ and $a$ the first different digit. The factors $9H+b$ and $J$ have factors $10^t$ and $10^{t-1}$ respectively, with remaining factors congruent to $b-a$ and $|a-b|$ modulo ten. At least one of 2 and 5 does not divide $a-b$. At that prime the two valuations have opposite parity. [Boundary](Boundary.lean) formalizes this argument. Consequently $Q\nmid9$ and $B<W$.

If $E=W$, every edge gives 9 and the digits alternate between zero and nine. In that case $W\mid 11B$, so $Q\mid 11$, impossible for a square $Q>1$. This accounts for both all-nine endpoints before any fractions are read.

## Rotations of the two decimals

Let $y=10z$. The leading digit in the cyclic output word compares the last digit to the first, so one rotation aligns its next digit with the difference between the two most significant input digits. For every $i\ge0$ the initial two digits of the fractional part of $10^i x/Q$ give the initial output digit of $10^i y/Q$. In formulas, with $r_i(u)$ the least nonnegative residue of $10^i u$ modulo $Q$,

$$
D_2\left(\left\lfloor\frac{100r_i(x)}{Q}\right\rfloor\right)
=\left\lfloor\frac{10r_i(y)}{Q}\right\rfloor,\qquad
D_2(10a+b)=|a-b| \text{ for digits } a,b.
$$

[Turn](Turn.lean) checks the boundary digit during rotation and [Orbit](Orbit.lean) proves this equality for all shifts, including those where the leading digit is zero. Cancelling the factor $g$ preserves every digit. The fractions are jointly reduced since $Q$ is coprime to ten.

## The period theorem

Suppose $Q=hp$, with $p$ prime and $p\mid h$. If $10^k=1+hb$, then in fact $p\mid b$. To see this assume $p\nmid b$. Powers of $10^k$ modulo $Q$ have the form $1+hbn$ because $Q\mid h^2$.

If $p\mid x$, the input is unchanged after $k$ digits. The output is then unchanged as well, since two fractions in $[0,1)$ with identical digits at every position are equal. Hence $p\mid y$, contradicting joint reduction.

Otherwise, by choosing $n$ modulo $p$ we visit the input residues $x\bmod h + hj$ for $0\le j<p$ in order of $j$. The corresponding output residue is affine in $j$ modulo $Q$. Its leading digits along any three equally spaced slots have second difference $0,1$ or $-1$ modulo ten, by the carry bound for floors.

For $p\ge100$, take the slots $0,K,2K$ with $K=\lceil9p/20\rceil$. The first slot gives the input pair 00, the second gives 45 or 46, and the third gives 90, 91 or 92. Their differences have second difference between 3 and 7, a contradiction. The [small table](Grid.lean) handles the remaining primes at least seven by testing the 100 possible values of $\lfloor100(x\bmod h)/h\rfloor$. See also [Progression](Progression.lean) and [Track](Track.lean).

At $p=3$ a [three-point test](Three.lean) shows that the second digit of $10^t x/h$ must be divisible by 3 for every $t\ge0$. Therefore $\lfloor 10^{t+1}x/h\rfloor$ is constant modulo 3. Comparing $t=k$ with $t=0$ gives $3\mid 10bx$, again impossible.

Thus $h\mid 10^k-1$ implies $hp\mid10^k-1$ whenever $p\mid h$. To apply this repeatedly, suppose that all primes of $Q$ divide $10^k-1$ with $k>0$. For some positive $n$, Euler's theorem gives $Q\mid 10^{kn}-1$. Remove one prime factor $p$ of $n$ at a time. Lifting the exponent at every prime divisor of $Q$ shows that the shorter period loses at most one factor of $p$. If one is lost it must be a repeated factor, and the preceding argument restores it. This proves $Q\mid 10^k-1$. See [Period](Period.lean) and [Radical](Radical.lean).

## Consequences for prime factors

If $p^a\mid Q$ with $p$ prime and $a>0$, then

* $p^a\mid 10^{p-1}-1$, or
* some greater prime $q\mid Q$ has $p\mid q-1$.

Indeed, take the product of $q-1$ over the distinct primes $q\mid Q$ as the period. Fermat's theorem and the period theorem give a period of the full denominator. In the absence of the second alternative, the extra factors beyond $p-1$ are prime to $p$ and cannot increase the valuation at $p$. See [Prime](Prime.lean).

The largest prime must take the first alternative. Its square divides $Q$, so it is a base-ten Wieferich prime. Suppose all the primes are at most 487. Only 3 and 487 pass the prime square test in this range. Descending through the prime divisors rules out every other prime, since $487-1=2\cdot3^5$ and $Q$ is odd. With only the prime 3 the period theorem would give $Q\mid9$, impossible. With both possible primes the theorem gives $Q\mid 10^{486}-1$. The valuations at 3 and 487 are 7 and 2. Since $Q$ is a square, [Factors](Factors.lean) yields

$$
487^2\mid Q,\qquad Q\mid M=3^6\cdot487^2=172896201.
$$

## Four rotations eliminate 487

Write the same fractions as $X/M,Y/M$. The multiplier $M/Q$ is prime to 487. If $487^2\mid X$, the input has period dividing 81, so the output does too. Since $487\nmid10^{81}-1$, both numerators are then divisible by 487, a contradiction.

Every nonzero residue modulo 487 is a power of ten. Rotate the input and output together until $X\equiv1\bmod487$ if $487\nmid X$. In the other case, rotate until $X\equiv487\bmod487^2$. [Normalize](Normalize.lean) proves the coverage. Taking $0\le X<M$ gives 355,023 and 729 representatives respectively.

The key identity is

$$
1+10^{243}\equiv 10^{81}+10^{324}\pmod M.
$$

It follows since $3^6\mid 10^{81}-1$ and $487^2\mid10^{243}+1$. Define $d_i$ as the difference of the first two decimal digits of the fractional part of $10^i X/M$. If the output fraction exists, these are the initial digits of the corresponding rotations of $Y/M$. The congruence then forces

$$
d_i+d_{i+243}-d_{i+81}-d_{i+324}\pmod{10}\in\{0,1,9\}.
$$

The only possible error in adding two leading digits is a carry from subsequent positions. Subtracting two such sums gives the three residues, proved in [Balance](Balance.lean).

For **each** representative, at least one $i$ between 0 and 14 violates the test. The last index is needed for two representatives. [Census](Census.lean) checks the larger class in 87 batches of 4096, with harmless extra entries in the last batch, and the smaller class separately. [Exclude](Exclude.lean) relates the four constants in those tables to the indicated powers of ten and proves that a valid pair would survive every test. The [independent audit](audit.py) derives the constants from the exponents and prints the counts by first violation.

This rules out 487 as the largest prime, regardless of any fixed parts in the construction. If the largest prime is $56{,}598{,}313$, the order of ten modulo that prime is $56{,}598{,}312$. [Modular](Modular.lean) computes the order by repeated squaring, checking the prime factors $2,3,31,127,599$ of the proposed order. As $Q\mid 10^w-1$, the order divides $w$. Otherwise [Result](Result.lean) produces a prime beyond 487 distinct from that one, with both required square divisibilities.
