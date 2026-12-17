# Sparse polynomial families of arbitrary degree

Let $P\in\mathbb Z[X]$ be nonconstant. Suppose
$$
(P(10^h)^2-9)/72
$$
gives terms of [A087597](https://oeis.org/A087597) for infinitely many $h$. Then

* **$P$ must have at least three nonconstant terms**, whatever their exponents.
* **$P^2$ must have at least seven terms**, including the constant coefficient.

As a consequence, if the coefficients of a rational triangular index have common denominator dividing $3\cdot10^r$, an index with at most two nonconstant terms cannot work infinitely often. For example this includes $n(X)=aX^{5001}+bX^{173}+c$. The same change of variable as in the [cubic theorem](cubic/Proof.md) applies. For an input polynomial $m(X)$ with common denominator dividing $9\cdot10^r$, at least six nonconstant terms are needed. Indeed $8m+1=L^2$ by the [square-value argument](Words.md#the-joint-denominator-is-exact), and $P(X)=3L(10^u X)$ has integral coefficients for some $u$ by the argument in [Words.md](Words.md).

The proof uses the cubic theorem, including its two computer-assisted searches. The new steps here are algebraic.

## A pair of squares with related supports

Use the [coefficient formula and leading digit test](cubic/Proof.md#the-leading-digit-test). Those parts work at **every** degree. Write $d=\deg P$, and let $j<d$ be the next highest exponent present in $P$. This exists since $P(0)$ is odd.

There is a polynomial $R$ with
$$
\operatorname{supp}(R^2)=\operatorname{supp}(P^2)\setminus\{2d\},
\qquad\text{all nonzero coefficients of }R^2\text{ positive}.
$$
Indeed the top digit coefficient vanishes, every other nonconstant term gives a positive contribution exactly when its input coefficient is nonzero, and both constant terms are nonzero. Thus $2m=d+j$ where $m=\deg R$. The case $j=0$ would leave a binomial square with two nonzero terms, impossible. For example, the least positive exponent of a square with nonzero constant is the least positive exponent of its root, strictly below the square's degree.

We use repeatedly the following rule. If the constant term of a square is nonzero, the coefficients of its root through exponent $t$ are determined by the square through $t$ and a choice of sign at zero. This follows by solving for the coefficient of degree $i$ with multiplier twice the constant term. If only multiples of $b$ occur in this prefix of the square, the same holds in the root. In particular, when the full square uses only multiples of $b$, so does the full root.

## The top three exponents

Let $k<j$ be the next exponent below $j$ in $P$, possibly zero. We claim
$$
d\le 3j+2k .
$$
Suppose otherwise. Denote the part of $R^2$ of degree below $d$ by $L$. Since $d>3j$, the top two exponents of $L$ are $2j,j+k$. They come respectively from the square of the degree-$j$ term and its product with the degree-$k$ term, with no other contributions at those exponents. Likewise the top two exponents of $R^2$ are $d+j,d+k$. Choosing $R$ with positive leading coefficient, its top two terms have positive coefficients and exponents $m,m-a$, where $a=j-k$.

The identity $2R^2 R'-(R^2)'R=0$ gives
$$
X^{d-1}\mid 2L R'-L'R .
$$
But at degree $m+2j-1-a$ the latter polynomial has strictly positive coefficient. The only two contributions are from the top of $L$ times the second term of $R$, and the second term of $L$ times the top of $R$, with multipliers
$$
2(m-a)-2j=d-3j+2k>0,\qquad
2m-(j+k)=d-k>0.
$$
The degree in question is less than $d-1$ since $d>3j+2k$. This is a contradiction.

If $P$ has only two positive exponents, then $k=0$. Below degree $d$ the support of $R^2$ consists of multiples of $j$. As $m<d$, the root rule shows $j\mid m$, hence $j\mid d$. Now $d/j>1$ is odd and at most 3. Thus $P$ is a cubic in $X^j$, excluded by the cubic theorem on the subsequence of exponents $jh$. This proves the first restriction.

## Positive squares with at most five terms

We next show that a nonconstant square $R^2$ with nonzero constant term, all its nonzero coefficients positive and at most five terms, has one of the following supports, up to a common factor on the exponents:
$$
\{0,1,2\},\qquad \{0,1,2,3,4\},\qquad \{0,1,4,7,8\}.
$$

Choose $R(0)>0$. Its leading coefficient is also positive since $R$ has no positive real zero. A two-term root gives the first pattern. Otherwise the first two and last two coefficients of the root, ignoring zeros, are all positive by inspection of the square. Write $b$ for the first positive exponent and $m-\ell$ for the last interior exponent of $R$. Then the square has exponents $0,b,2m-\ell,2m$ with $b<m<2m-\ell$.

It must also have an exponent in $(b,m]$. If not, the root rule makes the whole root the truncation of
$$
R(0)\sqrt{1+\lambda X^b},\qquad \lambda>0
$$
through degree $m$. The consecutive terms in positive degrees have alternating signs, contradicting positivity of the top two. Applying the same argument to the reversed polynomial forces an exponent in $[m,2m-\ell)$. With only one remaining slot this forces an exponent at $m$ and exactly five terms in the square.

If there is only one interior term in $R$, its coefficient is positive, and squaring gives six distinct exponents unless $m=2b$. This yields the second pattern. Otherwise the interior exponents form an arithmetic progression of step $b$ from the binomial expansion below $m$. From the other end they have step $\ell$. Thus $\ell=b$, $m=Nb$, and the interior coefficients are proportional to
$$
\binom{1/2}{i}\lambda^i,\qquad 1\le i<N.
$$
In particular $N$ is even because the last of these coefficients is positive. For $2\le i<N$, let $c_i$ denote the coefficient at $ib$. Comparing $|c_i/c_{i-1}|$ with the reciprocal ratio from the other end shows that
$$
\frac{(i-3/2)(N-i-1/2)}{i(N-i+1)}
$$
is constant for these $i$. For $N\ge4$ compare $i=2$ and $3$. Equality reduces to $N=4$ among integers $N\ge4$. This gives the third pattern. It is important to allow that case, as the square of $1+2X-2X^2+4X^3+4X^4$ has exactly this support.

## Putting the top exponent back

Suppose $P^2$ has at most six terms. Then $R^2$ has one of the three supports above, scaled by a positive integer $b$. Since all exponents of $P^2$ below $2d$ are multiples of $b$, the root rule implies that $P$ is a polynomial in $X^b$. Now work in $X^b$, rescaling the exponents. Write $D$ for the new degree of $P$ and $e$ for the highest exponent of $R^2$ after rescaling. Then $e/2<D<e$. The first pattern has no such $D$, and the second gives $D=3$, excluded by the cubic theorem.

For the third pattern $e=8$ and $D$ is 5, 6 or 7. Normalize the constant coefficient of $P$ to 1. The missing degrees 2 and 3 in its square force the initial coefficients to be
$$
1,\quad c,\quad -c^2/2,\quad c^3/2,\qquad c\ne0 .
$$
So its second highest exponent $8-D$ is at least 3, forcing $D=5$. The degree-4 coefficient in $P$ is then zero. Vanishing of the coefficients of degrees 5 and 6 in $P^2$ requires the leading coefficient of $P$ to be both $c^5/4$ and $-c^5/8$, impossible. This proves the second restriction.
