# Counting with free excesses and prefix positions

This gives the bounds implemented by [prices.py](prices.py). See [the application](Differences.md) for the forms to which they are applied. All counts are over [legal gap lists](../README.md).

Fix a level $36\le l\le95$. Put $K=2^l$, $N=2K$ and allow any integer $k\in[K,N]$. A cost is divided by $F=\Phi(k/8)$ throughout. The result of the computation at level $l$ is uniform on this entire interval.

## 1. A normalized bound for each dilation

A typical sum has an underlying list of length $m$, with $s$ distinct positive prefix sums
$u_1<\cdots<u_s$, and a constraint
$$a m+\sum_{i=1}^s b_i u_i+\sum_{i=0}^{p-1} c_i y_i\le k. \tag{1}$$
All the coefficients are positive. The $y_i\ge1$ are integers. We will also use a continuous integral over $y_i\ge0$ with the same coefficient. Such variables occur when removing free gaps, or estimating the number of solutions of a linear equation.

Suppose the contribution **before** the variables $y_i$ are summed, with right side $w\in[0,k]$, is bounded by $M\Phi(w/A)$. Most often $M$ is a [height or border envelope](Envelope.md) through $N/A$, rounded up to the next power of two. From $\Phi'(x)=\Phi(x/2)$,
$$\sum_{y\ge1,\ cy\le w}\Phi((w-cy)/A)
 \le\int_0^{w/c}\Phi((w-cy)/A)\,dy\le\frac{A}{2c}\Phi(2w/A).$$
The multiplier for all $p$ variables is therefore
$$\left(\prod_{i=0}^{p-1}\frac{2^i}{c_i}\right)\beta^p,\qquad\beta=A/2^p.$$
The empty product is one. We keep the product **outside** the following basic bound,
$$\mathcal B(A,p,M)=M\beta^p\frac{\Phi(K/\beta)}{\Phi(K/8)}\qquad (\beta\ge8).\tag{2}$$
The logarithm of $\Phi(x)$ is convex in $\log x$ by Hölder's inequality for the positive series. Thus $\Phi(k/\beta)/\Phi(k/8)$ is nonincreasing in $k$ for $\beta\ge8$, proving the bound. Appending a new variable of coefficient $c$ multiplies the result at depth $p+1$ by $2^p/c$.

Some notation used in the code and the application follows. Each of these prices omits the same outside product.

* $B_j(a,p)$ uses (2) with $A=a$ and the binomial envelope for $\binom hj$. Write $B=B_0$. Similarly $V_j(a,p)$ uses $D(L)\binom hj$ with $D$ as in [Envelope.md](Envelope.md).
* $M(a,b,p)$ counts (1), including the empty list if the tuple $b$ is empty. A direct bound is $B_s(a,p)$.
* $U(a,b,p)$ restricts $M$ to nonempty forced lists. These are lists whose first gap is not free.
* $R(a,d,s,p)$ restricts to step at least $d$. It drops the $b_i u_i$ of (1) for the length restriction but retains the multiplicity of $s$ prefix positions. For $R^=(a,d,s)$ we take $p=0$ and require a fixed equation $a m+\sum b_i u_i=n$ with $n\le k$, allowing also zero coefficients on the positions. In an application of $R^=$ the count is bounded uniformly in that equation.

We suppress $p=0$ in some formulas. At any minimum, only available bounds may be taken. The code returns no price for a switch estimate with inadequate decay. It verifies that all prices used in the final bound exist.

## 2. Expanding a few steps exactly

Consider first the unmarked length of a list. At its first free gap $P=m+y$ over a list $L$ of length $m$, a step-$d$ construction gives
$$dP+m+\sum c_i u_i.$$
There can be at most $\lfloor\log_2 d\rfloor$ distinct positive positions of $L$ in the instructions. Use [the projection and sample proof](../discrete/Proper.md). The program [profiles.py](profiles.py) uses sample tails of $h$ unit gaps and $P=h+1$. To mark also $s$ ordered positive prefixes of the entire output, select the first $j$ of those prefixes no later than $P$, and the remaining $s-j$ at positive positions of the sample tail. The latter positions can coincide with positions used in constructing the gaps. The required sample size is at most $s+\lfloor\log_2 d\rfloor$ and every sample position must actually be used. The legality decisions are unchanged on replacing the sample positions by the corresponding ordered positive prefixes of any $L$. In particular the forbidden multiple at a switch is determined by the endpoint copied to create the previous run. Selecting additional marks does not alter that decision.

For the expression $a$ times the output length plus the terms with coefficients $b_i$, the resulting form is
$$w y+(a+w)m+\sum t_i u_i.\tag{3}$$
Indeed before substituting $P=m+y$, the coefficient of $P$ is $w$, while the old total $m$ occurs separately only with coefficient $a$. In (3) the $u_i$ now run over the distinct used positions of the tail. Group the forms with multiplicity. We refer to this operation as expansion of $(a,b)$ on the given steps.

For $M(a,b,p)$ the direct bound in Section 1 is always available in our uses. With $b$ nonempty, on a free list the first selected prefix may end at $P$, or all may end later. Write $w=a+\sum b_i$. This gives the alternative bound
$$R(a,2,s,p)+\frac{2^p}{w}
  \left(M(a+w,b,p+1)+M(a+w,(b_2,\ldots,b_s),p+1)\right).$$
The recursion may stop at the direct bound at any depth. The code tries at most four free removals, also stopping for $a>19\cdot2^p$.

For $U$ one can always try $R(a,2,s,p)$. Alternatively expand on steps 2 through $d$, with $R(a,d+1,s,p)$ for everything larger. Each resulting (3) costs
$$\frac{2^p}{w} M(a+w,t,p+1).$$
For an **equation**, $y$ is determined if it exists. Hence the corresponding price at $p=0$ is just $M(a+w,t,0)$. With $j$ different right sides spanning at most 12 consecutive integers, multiply this by $\min(j,\lceil12/w\rceil)$, since their admissible values are spaced by $w$. Use $j R^=(a,d+1,s)$ for the larger steps. This also explains the routine `fixed`, which expands from step one.

## 3. Many switches or a large step

We give the proof of both $R$ bounds. The main point is to sum over arbitrary run sizes. Remove switched runs until reaching a fresh run or stopping after $J$ switches. The sizes of the switched runs in restoration order are $k_1,\ldots,k_j$. If $j<J$ there is also a fresh run of size $k_0$, restored first. We try various $J$, always with $J+s\le8$ for a cumulative bound or $J+s\le9$ for a fixed equation. Only a successful choice is needed.

Let $m,h$ be the length and height of the residual list at this point. Set $z_i=1+(k_i-1)/6$ at a switch, $z_0=(k_0+1)/2$ at a fresh run, and $z$ the product of the present factors. Write
$$\lambda_j=\tfrac12(2,3,5,8,13,21,34,55,89,144)_j
 \begin{cases}2&j<J,\\1&j=J.\end{cases}$$
Use [the matrix estimate](../discrete/ProperTail.md), whose argument iterates for any number of switches. It gives the following lower bounds on the restored length.

* At $j=J$ use $\lambda_j z m$.
* For $j<J$ let $y\ge1$ be the fresh excess. Use
  $$\max(\lambda_j z,d+1)(m+y/2).$$
  Indeed the fresh run gives $(k_0+1)m+k_0 y\ge(k_0+1)(m+y/2)$ before the switches. The step assumption independently gives $(d+1)m+dy$ by the progression formula.

In both cases $1\le z\le N/a$. For a nonempty residual list use the length bound. For an empty one there must be a fresh run with initial length at least $k_0\ge z_0$, and the same matrix estimate applies to its restoration.

### Position choices

Record a prefix position for each switch, except at $j=J$ for a fixed equation, when we omit the last in restoration order. Record also the $s$ prescribed positions. Let $e$ be the number of positions recorded. For a fixed equation the fresh excess, or the omitted last gap, is determined if a solution exists. The total length increases strictly with that variable and every selected prefix sum is nondecreasing in it for fixed positions. In the cumulative case drop the $b_i u_i$ terms and sum the excess when present.

Each prescribed position has at most $(h+9)z$ choices, and the $s$ positions in increasing order save a factor $s!$. For a recorded switch numbered $l$, observe that when a preceding run has already been restored, the eligible prefix must extend strictly beyond that run since multiples are forbidden. The number of choices is at most the height **before** the preceding run was restored. In particular the number is bounded by
$$(h+9)\prod_{i\le l-2}z_i$$
using only present factors. This also covers a first switch with no preceding run. For these height bounds expand the product of the relevant factors. The sum of the initial unit sizes is at most nine, and each excess $k_i-1$ contributes at least $(k_i-1)/6$ to the increase in the product. Thus the position multiplicity is at most
$$\frac{(h+9)^e}{s!}\prod_i z_i^{e_i},\qquad
e_i=s+\max(0,e-s-i-1).\tag{4}$$
In all cases $e\le8$.

### Summing the sizes

Let $r=2$ if the fresh excess must still be summed and $r=1$ otherwise. Use
$$A=\min\left(128\cdot2^p,\frac{a}{r}
  \begin{cases}\max(d+1,\lambda_j)&j<J,\\\lambda_j&j=J,\end{cases}\right)
\qquad t=\max(1,rA/(a\lambda_j)),\qquad Z=\max(1,z/t).$$

The restored expression is at least $A Z m$ for $r=1$. For $r=2$ it is at least $2AZm+AZy$. In the latter case sum over $y$ first. The integral from Section 1 changes the argument of $\Phi$ from $w/(2AZ)$ to $w/(AZ)$ with multiplier one. Thus in either case apply (2) with $AZ$ in place of $A$, using the envelope for $(h+9)^e$ through $N/A$. The position factors in (4) are still to be included.

For this $A$ let $Y=K2^p/A$. Choose an integer $\rho$ such that
$$\Phi(Y)\ge (N/a)^\rho\Phi(Ya/N).$$
Logarithmic convexity gives $\Phi(YZ^{-1})\le Z^{-\rho}\Phi(Y)$ on $1\le Z\le N/a$. Thus the scale cost is bounded by (2) at $A$ times $Z^{p-\rho}$. For any integer $2\le q\le\rho-p$, use
$$Z^{p-\rho}\le t^q z^{-q}.$$
Now each multiplicity factor sums separately. With $b_i=2$ for a fresh size and $6$ for a switch, $u=q-e_i\ge2$, use
$$\sum_{n\ge0}(1+n/b_i)^{-u}
 \le \sum_{n=0}^{6}(1+n/b_i)^{-u}
       +\frac{b_i+6}{u-1}(1+6/b_i)^{-u}.$$
This is the integral bound for a decreasing function. Multiply the results by $t^q/s!$. At $t=1$ only the largest available $q$ need be tried.

When $j=0$ the fresh size equals the step and is at least $d$. For $s=0$ or $d\le8$ an alternative is to use $Z=(k_0+1)/(d+1)$ directly. The position multiplicity is at most $(h+9)^s Z^s/s!$ and the growth bound still holds with $AZ$. Sum at cost $(1+(d+1)/(\rho-p-s-1))/s!$ when the denominator is positive.

Finally add the terms $j=0,\ldots,J$, and take the smallest bound among the choices of $J$ that work. The routine can skip larger values of $J$ once it has a valid bound or a required summand is unavailable.

## 4. Arithmetic

The coefficients in (1) and (3) are integers. The scale $A$ used with (2) is stored as $4A$ in the general run estimate. Dyadic bounds use unit $2^{-180}$. To bound $\Phi(n/d)$ start with one and replace the previous term by that term times $n/(d\,j\,2^{j-1})$ for order $j$, rounding down and up at each step. The sum is truncated at order 121 or when the lower rounded term vanishes and the term ratio is at most $1/2$. The program checks this ratio in both cases, so one more copy of the last upper term covers the rest. For the chord test, start with the upper bound on $\Phi(Ya/N)$ and repeatedly multiply by $N/a$ with upward rounding, stopping before exceeding the lower bound on $\Phi(Y)$. All costs use integer operations and ceiling division or positive rational factors with a final ceiling. The final comparisons use the unprinted dyadic bounds. Each column of [costs.tsv](costs.tsv) is rounded upwards separately in millionths.
