# A cubic obstruction for A087597

Write $D$ for the [decimal digit-difference function](https://oeis.org/A040115), so $D(171)=66$.

**Theorem.** Let $P\in\mathbb Z[X]$ be nonconstant of degree at most three. Only finitely many positive integers $h$ give a nonnegative integer

$$
m=\frac{P(10^h)^2-9}{72}
$$

for which $D(m)$ is triangular. The coefficients are unrestricted in size and may have either sign. The conclusion applies even to a sparse subsequence of exponents.

An integral $m$ in the theorem is already triangular, since $P(10^h)$ must be an odd multiple of 3. In particular, this rules out generating infinitely many terms of [A087597](https://oeis.org/A087597) with a fixed triangular index $n(10^h)$ where $n$ has degree 1, 2 or 3 and rational coefficients with denominators dividing $3\cdot10^r$ for some $r$. Indeed, shift the argument by $10^r$ and use $P(X)=6n(10^rX)+3$. The nonconstant coefficients are integral, and one integer value forces the constant coefficient to be integral.

This is a computer-assisted proof. The last step uses [two exhaustive integer calculations](Verification.md). The result gives finiteness for each fixed polynomial, with no uniform bound on the last successful exponent. The broader infinitude question stays open.

## Square values along powers

For $A\in\mathbb Q[X]$ with $A(0)\ne0$, if $A(10^h)$ is a rational square for infinitely many $h$, then $A$ is a square in $\mathbb Q[X]$.

To see this, clear denominators by a square and factor $L^2A=U^2 V$, with $U,V\in\mathbb Z[X]$ and $V$ squarefree over $\mathbb Q$. At all successful arguments except possibly zeros of $U$, the integer $V(10^h)$ is a rational square and hence an integer square. If $V$ is nonconstant, choose a residue $r$ modulo 3 containing infinitely many successes and put $h=3j+r$. Then $V(10^r X^3)$ is squarefree. Its derivative cannot vanish at a root since $V(0)\ne0$ and $V$ has only simple roots. Its degree is at least three. [Siegel's finiteness theorem for the hyperelliptic equation](https://doi.org/10.1017/S0305004100060497) contradicts infinitely many integral points with $X=10^j$. Thus $V$ is constant and a square.

We also use the elementary fact that an integral polynomial that is a square over $\mathbb Q$ has a square root in $\mathbb Z[X]$. For each prime, the minimum valuation of the coefficients doubles under squaring. After removing that valuation, reduction modulo the prime gives a nonzero polynomial with nonzero square.

## How a coefficient contributes digits

Put $X=10^h$, choose the sign of $P$ so its leading coefficient $a$ is positive, and write $d=\deg P$, $b=P(0)$. Necessarily $b$ is odd and $3\mid P(1)$, since $10^h\equiv1\pmod 3$. Conversely these conditions give integral $m$ for every positive $h$. Work with

$$
Z=1000m=\frac{UX^{2d}+\sum_{i<2d}n_i X^i}{9},
\qquad U=125a^2,\qquad n_i=125[X^i]\big(P^2-9\big).
$$

The notation $[X^i]$ extracts a coefficient. To right-pad the decimal expansion, append one extra zero to $Z$. Its difference value is

$$
D(10Z)=10^4 D(m)+1000(m\bmod 10).
$$

Here and below $h$ is sufficiently large, so $Z$ is positive.

Start below the leading term, with digit $p\equiv U\bmod9$. At each successive nonzero $n_i$, take the right digit $r\equiv p+n_i\bmod9$. In either choice between 0 and 9 for a zero residue, use 9 if the next nonzero coefficient to the right is negative, and 0 otherwise. The digit at the very end is 0 since $9\mid125(P(1)^2-9)$. A zero coefficient simply repeats the current digit. Thus, for each position $i$, the block of $h$ digits is the padded integer

$$
W=\frac{pX+n_i-r}{9}.
$$

These integers lie in $[0,X)$ once $X$ is large. The starting prefix is $(U-p)/9$ with the initial choice of $p$. Concatenating the prefix and the blocks gives $Z$, by cancellation of the adjacent boundary digits in the numerator. The first digits of the block are all $p$ because $W$ differs from $p(X-1)/9$ by a fixed integer and the rule at 0 and 9 avoids overflow.

Let $g(n_i,r)$ be the decimal word of absolute differences starting with the preceding digit $p$, running through this block and ending at $r$. The preceding digit here is a copy of $p$ to the left of the altered digits. For long enough blocks the result is independent of the padding length. It is zero for a zero coefficient. For nonzero $n$ the left digit is recovered as $p\equiv r-n\bmod 9$, using 9 for residue zero precisely when $n<0$.

Two properties will be useful. Replacing absolute differences by signed differences and telescoping gives $9W+r-pX=n$, up to the direction of subtraction. Thus

$$
g(n,r)\ge |n|,\qquad g(10n,r)=10g(n,r).
$$

The second equality follows by appending another copy of $r$, which changes $W$ to $10W+r$.

## The leading digit test

Let $J$ be the difference value of the prefix $(U-p)/9$ followed by the digit $p$. It accounts for the first boundary. The difference with the next digit of a block is measured at the position of its left digit, owing to the extra zero at the end. Thus

$$
D(10Z) = J X^{2d}+\sum_{i<2d}g(n_i,r_i)X^i.
$$

Dropping the low four places and adding the triangularity constant gives the integer polynomial

$$
10^4(8D(m)+1) =
8\left(JX^{2d}+\sum_{0<i<2d}g(n_i,r_i)X^i+F_0\right),\qquad
F_0=1250+10^4\left\lfloor\frac{g(n_0,0)}{10^4}\right\rfloor .
$$

This polynomial has nonzero constant term. Infinitely many successes force a polynomial square by the argument above.

Write $U=10^k u$ with $10\nmid u$. The integer $k$ is the smaller of the even number $2v_2(a)$ and the odd number $3+2v_5(a)$. If $u\ge10$, the integer $(u-p)/9$ is positive. Multiplying back by $10^k$ appends $k$ copies of $p$ to this prefix. Thus $J=10^k J_0$, where the last digit of $J_0$ is the absolute difference between the last digit of $(u-p)/9$ and $p$. This difference is congruent to $\pm u$ modulo 10.

* If $k$ is even then $u$ is odd. The valuation $v_2(8J)=3+k$ is odd.
* If $k$ is odd then $5\nmid u$. The valuation $v_5(8J)=k$ is odd.

Either conclusion contradicts a square leading coefficient. Hence $u<10$. Factoring $a$ into its 2-part, 5-part and remaining part shows that the remaining part is 1, since its square divides $u$. When $k$ is even the only possibility is $u=5$, and when $k$ is odd the possibilities are $2,8$. Consequently

$$
a=A10^\alpha,\qquad A\in\{2,4,8\},\qquad \alpha\ge0.
$$

In each case $p=u$ and the prefix is a repdigit, giving $J=0$.

## Which polynomial can remain?

Let $j<d$ be the next largest exponent in $P$. It exists since $b$ is odd. After the leading term disappears, the degree is exactly $d+j$ since $g$ is positive on nonzero inputs. This degree must be even. The linear case is impossible. A quadratic would require $j=0$, giving just a positive multiple of $X^2$ plus a positive constant in the displayed square test. The square of a linear polynomial with both coefficients nonzero has a nonzero middle term.

For a cubic we must have $j=1$. Write $P=aX^3+cX+b$ with $c\ne0$. Now the five coefficients $n_4,\ldots,n_0$ are

$$
250ac,\quad 250ab,\quad 125c^2,\quad 250bc,\quad 125(b^2-9).
$$

Write $F_i=g(n_i,r_i)$ for $i>0$, with $F_0$ as above. Every $F_i$ is positive. Comparing coefficients in

$$
8\sum_{i=0}^4 F_i X^i=(LX^2+VX+W)^2
$$

requires all three conditions

$$
8F_0\text{ is a square},\qquad F_4F_1^2=F_3^2F_0,\qquad
F_2=\frac{F_1^2}{4F_0}+\frac{2 F_4 F_1}{F_3}.
$$

[Verification.md](Verification.md) describes a finite covering of all possible coefficients by their normalized significant digits. Both exhaustive checks leave an empty cover. This rules out all the remaining cubics.

## Prior work

The earlier [A087597 notes](https://lefttosolve.com/p/oeis-a087597) include @sashaMSU's signed block formula and searches with bounded coefficients, @rongou's sparse-exponent argument using Siegel's theorem, and @manolosake's valuation obstruction for constant leading blocks. See also [@tharunekam's work on polynomial families](https://github.com/tharunekam/math-work/tree/e3e5fec803a1a5fa24a7adc8bf08f4b5e36831af/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18). The step here that removes the magnitude limits is the simultaneous covering of the two normalized coefficients and the test at the end of each possible length of the constant coefficient.
