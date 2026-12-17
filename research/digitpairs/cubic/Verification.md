# Why the finite search covers arbitrary coefficients

This is the computational part of the [cubic argument](Proof.md). All tests use integers. The two implementations differ in the subdivisions, decimal enclosures and square equations used for rejection.

## Remove three exponents

Write
$$
a=A10^\alpha,\qquad b=\sigma B10^\beta,\qquad c=\tau C10^\gamma,
\qquad 1\le B,C<10,\quad \sigma,\tau\in\{-1,1\}.
$$

Here $\alpha,\beta,\gamma$ are nonnegative integers. Use the five scales, in increasing degree,

$$
(\eta_0,\eta_1,\eta_2,\eta_3,\eta_4)
=(2\beta,\ \beta+\gamma,\ 2\gamma,\ \alpha+\beta,\ \alpha+\gamma)
$$

and put $f_i=F_i/10^{\eta_i}$. The two coefficient equalities from the proof now read

$$
z=\frac{f_4 f_1^2}{f_3^2 f_0}=10^{\alpha+2\beta-3\gamma},
\qquad
f_2=\frac{f_1^2}{4f_0}+\frac{2 f_4 f_1}{f_3}.
$$

Substitution gives another form of the second test

$$
f_2=z\left(\frac{f_3^2}{4f_4}+\frac{2 f_0 f_3}{f_1}\right).
$$

Allow **every** integral power of ten for $z$, including negative exponents. We can forget $\alpha$ and $\gamma$ entirely. We track $\beta$ only because the subtraction of 9 and the truncation of the last block affect $F_0$.

A type consists of $A$, both signs and the residues of the **signed** $b,c$ modulo 9. Require $A+b+c\equiv0\pmod3$. There are $3\cdot4\cdot27=324$ types. Since $10\equiv1\pmod9$, these data fix the boundary digits for all five blocks. The first implementation determines them from the top down. The second uses signed representatives and works from the bottom up. At the bottom $|b|=1$ has a negative coefficient with left digit 1, and $|b|=3$ has a zero coefficient with left digit 0. The same residues still give the correct digits.

## One normalized box

At decimal depth $d$ put $T=10^d$. A box contains

$$
B\in [u/T,(u+w)/T),\qquad C\in [v/T,(v+w)/T).
$$

The main levels have $w=1$. The second implementation also uses half-decades of width $w=5$ before subdivision into fifths. Endpoints may be included for all enclosure calculations.

We enclose the five positive quantities $Tf_i$. For $i=1,2,3,4$ the signed inputs $Tn_i/10^{\eta_i}$ are respectively

$$
250\sigma\tau TBC,\qquad 125TC^2,\qquad
250 A\sigma TB,\qquad 250 A\tau TC .
$$

Take lower and upper bounds of each magnitude at the box corners, rounding out to integers. For the zeroth coefficient first assume $\beta\ge\max(d,5)$. Its scaled input is

$$
125TB^2 - 1125T/10^{2\beta}.
$$

The subtracted term is less than 1. Use the floor at the lower endpoint minus one, and the ceiling at the upper endpoint. After the digit operation, replacing $g$ with $F_0$ changes the scaled number by at most $8750T/10^{2\beta}<1$. Widen the final interval by one on each side. The handling of shorter lengths is given below.

## Enclose a decimal difference word

Suppose a block has preceding digit $p$, signed coefficient $n$, exponent $\eta$ and signed scaled input $s=Tn/10^\eta$. The scaled inputs all have magnitude less than $10^5T$. For the exact input read the decimal expansion of

$$
Y=\frac{p\,10^{d+5}+s}{9}.
$$

Pad it with leading zeros to $d+5$ integer places and prepend the digit $p$ for differencing. The intended expansion follows from the identity

$$
Y=\left(\frac{p\,10^{\eta+5}+n-r}{9}+\frac r9\right)10^{d-\eta}.
$$

In parentheses is the integer block of length $\eta+5$ followed by the recurring digit $r$. This block has exactly the same edge value as any sufficiently long padded block. Even if $d>\eta$, moving the decimal point into the repeated tail only adds zero differences. When $r=9$ take the representation with nines on the right. The concatenation of differences starting at the prepended digit, with first weight $10^{d+5}$, therefore represents $Tg(n,r)/10^\eta$.

For integer bounds $s_-\le s\le s_+$, every possible prefix of $d+5$ digits is in the inclusive interval

$$
\left[
\left\lfloor\frac{p\,10^{d+5}+s_- - 1}{9}\right\rfloor,\quad
\left\lfloor\frac{p\,10^{d+5}+s_+}{9}\right\rfloor
\right].
$$

The subtraction of one in the numerator includes the alternative decimal representation at an exact boundary. It computes the ceiling minus one. The same rule with denominator 90 covers the first $d+4$ digits.

* [enumerate.cpp](enumerate.cpp) takes $d+5$ digits. A digit-by-digit extremum calculation compares all possible continuations in lexicographic order. With the previous digit fixed, the smallest first difference is obtained by the closest allowed digit, and the largest by a farthest endpoint. At a tied maximum the implementation checks both branches. A free suffix has minimum difference word all zero, while a maximum takes a farthest digit and then alternates 0 and 9. If the first differing digits of the input endpoints are consecutive, it also splits at the decimal carry. If a prefix yields the integer difference word $v$, the full result lies in $[10v,10v+10]$.
* [verify.cpp](verify.cpp) takes $d+4$ digits. It splits the prefix interval by all but the final two digits, then looks up minima and maxima for the last two digits in a table computed by direct enumeration. The full result belongs to $[100v,100v+100]$. The maximum range of prefixes differs by less than 300 because $w\le5$, $B,C\le10$ and the largest change in a scaled input is at most $250\cdot5\cdot20+2$. The program checks the bound before using its fixed-size arrays. Its cache stores just the common prefix value, digit width and preceding digit.

Both programs also use $g(n,r)\ge |n|$. Any interval wholly below that lower bound is impossible. All these operations enlarge the set under consideration or remove impossible values.

## Reject a box only on necessary conditions

Use endpoint arithmetic for the positive variables $a',b',c',d',e'=Tf_0,Tf_1,Tf_2,Tf_3,Tf_4$. For instance, the range of the first ratio is contained in

$$
\left[\frac{e'_- (b'_-)^2}{(d'_+)^2 a'_+},
      \frac{e'_+ (b'_+)^2}{(d'_-)^2 a'_-}\right].
$$

If there is no power of ten here, the whole box fails. Otherwise the first implementation compares the $c'$ interval with the enclosure of $(b')^2/(4a')+2e'b'/d'$. The second enumerates all admissible powers $z$ and uses $z((d')^2/(4e')+2a'd'/b')$ instead. Lower bounds use each positive numerator's lower endpoint and each positive denominator's upper endpoint. Upper bounds reverse these choices. Repeated variables need not vary independently for these enclosures to be valid. Both programs test the overall intervals first, then test the combinations of subintervals when a carry was split. Integer cross multiplication avoids floating-point and rounded division in these comparisons.

## Why no finite length is lost

1. For $|b|<10^5$, check every positive odd magnitude and retain those with $8F_0$ square. There are 37 such magnitudes and 1332 compatible types with magnitudes counted separately. The signs do not affect $F_0$. The exact third coefficient divided by its scale is $g(250 A b,r_3)/10^\beta$ by the scaling law. Thus both $f_0$ and $f_3$ can be enclosed directly by rational arithmetic. Only $C$ needs subdivision. Both searches eliminate all these cases.
2. All larger magnitudes have $\beta\ge5$. Start with all 324 types and all leading digit pairs 1 through 9. At each full level $d\ge5$, a possible solution **ending at $\beta=d$** has $|b|=u$ exactly. For every surviving box, check whether $u$ is odd, has the required signed residue and has $8F_0(u)$ a square. Even one match would stop the program with an unresolved case. Neither run encounters one.
3. Every remaining candidate has $\beta\ge d+1$. Its exact mantissas are in some child of its current box, including when $C$ has a terminating decimal. The wider zeroth-coefficient bounds are thus valid again. This inductive step covers every finite $\beta$, with no bound on $\gamma$ or $\alpha$.

At level 619 there were 43 boxes in the first search and 19 in the second. Both have zero boxes at level 620. The guard at 1500 is only a failure limit. Reaching it with any surviving box would **not** give a successful exit. See [reproduction instructions](README.md).
