# A fifth moment at every length

Let $\mathcal L$ be the [legal gap lists](../README.md). Their length $m$ is the sum of the gaps and their height $h$ the number of gaps. Write
$$
\Phi(y)=\sum_{j\ge0} e_j(y),\qquad
e_j(y)=\frac{y^j}{j!\,2^{\binom j2}},\qquad
g(y)=\max(1,(y/2^{96})^{1/8}).
$$

**Claim.** For real $N\ge0$,
$$
\sum_{L\in\mathcal L,\ m\le N}(h+256)^5\le 2^{47} g(N)\Phi(N). \tag{1}
$$
In particular the same bound with $h+9$ to order $0\le j\le5$ holds with $2^{47}$ replaced by $2^{7+8j}$. This follows by dividing by $256^{5-j}$.

The [finite reduction in Lean](../Tall.md) supplies the induction on lists. Its numerical hypotheses are verified below, using the same majorant for the fifth moment and the unweighted count. The estimates on functions and series are separate from the Lean proof.

For $N\le 2^{96}$ the last row of [the cumulative envelopes](../range/envelope.tsv) gives (1) with $2^{46}$ in place of $2^{47}$. Expand $(247+(h+9))^5$ and use the bounds for each power in the row. We prove (1) for larger **integer** $N$ by strong induction. Monotonicity of the right side handles all real arguments in between. The estimate for very tall lists in Section 3 uses the induction hypothesis only for lengths strictly less than $N$.

## 1. Scale and run estimates

The logarithmic derivative $d(y)=y\Phi'(y)/\Phi(y)$ is the mean of the index $j$ under probabilities $e_j(y)/\Phi(y)$. For $y=2^x\ge2$,
$$
x-\log_2(x+2)\le d(y)\le x+2.
$$
Indeed with $b=\lceil x\rceil$, successive term ratios starting from $e_b$ are at most $1/(b+1)$. Translating the tail by $i$ gives $\Pr(j\ge b+i)\le (b+1)^{-i}$ for $i\ge1$. Thus $d\le b+1$. Since $\Phi'(y)=\Phi(y/2)$, Jensen's inequality gives $d=y\,\mathbb E\,2^{-j}\ge y2^{-d}$, proving the lower estimate.

The function $\log\Phi(y)$ is convex in $\log y$ by Hölder's inequality. With $A=x-\log_2(x+2)$, the chord from $y/2$ to $y$ gives
$$
\Phi(y/\lambda)\le\lambda^{-A}\Phi(y),\quad 1\le\lambda\le2.
$$
We also use the chord to $1/2$. For $1\le z\le 2y$,
$$
\Phi(y/z)\le z^{-q}\Phi(y)
\quad\text{if}\quad \Phi(y)\ge (2y)^q\Phi(1/2). \tag{2}
$$
This holds with $q=12$ at $y\ge2^{95}$ by keeping $e_{24}$, and with $q=4$ at $y\ge2^{15}$ by keeping $e_{10}$. Use $\Phi(1/2)<2$.

Remove the first run of $l\ge1$ copies of a gap $p$. Below this run let the length and height be $m,h$. In a **fresh** run $p=m+u$, $u\ge1$. In a **switch**, $p$ is a positive prefix sum of the old list other than a multiple of its first gap. Thus it has at most $h$ choices and $p>m/2$ by [the switch rule](../Runs.lean). In both cases the new length is $m+lp$.

Two useful ways to bound the number of restorations through length $n$ are as follows.

* If $S$ is a cumulative bound on the weights of the old lists, a fresh run contributes at most $\sum_{u\ge1}S((n-lu)/(l+1))$, setting $S$ to zero at negative arguments. For a nondecreasing bound replace the sum by the integral over $0\le u\le n/l$. This sends $e_j(n)$ to $(2/(l+1))^j e_{j+1}(n)/l$. It sends $\Phi(n)$ to at most $\frac{l+1}{2l}\Phi(2n/(l+1))$.
* For a switch there are at most $h$ possible prefixes and $m\le 2n/(l+2)$. In the case $l=1$ use [the finer count by prefix position](../Tall.md#2-numerical-functions-for-the-short-lists). For $b=128$ the number of switches is at most
  $$
  \frac{h}{b}\sum_{j=0}^{b-1}\mathbf1_{m\le (2b-j)n/(3b-j)}.
  $$
  The stated bound follows with $h$ in place of $h-1$ and also covers $h=0$.

## 2. Heights below $8\sqrt N$

Set $G=2^{47}g(N)$ and $x=\log_2 N>96$. All estimates in this section are divided by $G\Phi(N)$. In summing a run the weight on the old list is $(h+256)^5$. The change of weight costs at most $(1+l/256)^5$.

The empty list costs less than $0.001$. A fresh singleton costs at most
$$
(257/256)^5 2^{-1/8}<0.936.
$$
Indeed the old lengths are at most $N/2$. At all arguments through $N/2$ the multiplier on $\Phi$ can be taken at most $2^{-1/8}G$, using the stronger base bound at lengths through $2^{96}$.

For a switched singleton use $h\le8\sqrt N$ for the old lists that occur, then use (1) at each input cutoff from Section 1. The relative cost is at most
$$
\frac{8\sqrt N}{b}(257/256)^5\sum_{j=0}^{b-1}
\left(\frac{2b-j}{3b-j}\right)^A
<0.035,\qquad A=x-\log_2(x+2).
$$
[The exact rational check](verify.py) takes $x=96$ and replaces $A$ by 89. The bound decreases thereafter. Indeed $A'>0.98$ by $\log 2\ge2/3$ with natural logarithms, the ratios are at most $2/3$, and $(3/2)^{49}>2^{25}$. Thus each term decreases even after multiplication by $2^{x/2}$.

For all switched runs with $l\ge2$ take at most $8\sqrt N$ choices. Apply (2) at $y=N/2$ with $z=(l+2)/4$ and $q=12$. For all fresh runs with $l\ge2$ use the integral and apply (2) at $y=2N/3$ with $z=(l+1)/3$. In both cases $l\le N$ and $1+l/256\le (1+2/256)z$. Thus the sum of the change factors times $z^{-12}$ is at most $(1+2/256)^5(1+4/6)<2$, by integrating the decreasing power after the first term. Together they cost at most
$$
16\sqrt N\,\frac{x+2}{N}+2(3/2)^{-A}<0.001.
$$

## 3. Tall lists have one long run

For a list of run sizes $k_i$ and total height $h=\sum k_i$ we have
$$
\sum_{i<j} k_i k_j\le N.
$$
Indeed the gap in run $i$ exceeds the length after the first gap of the next run, so it is at least $\sum_{j>i}k_j$. Multiply by $k_i$ and add. Hence for $h\ge8\sqrt N$ and $r=\max_i k_i$,
$$
h(h-r)\le h^2-\sum_i k_i^2\le2N,\qquad r\ge31h/32.
$$
Take a power $K=2^t$ with $K\le r<2K$. We have $t\ge50$, $4N<K^2$ and $h<3K$. We count lists of height at most $3K$ with largest run in $[K,2K)$. At lengths through $N$ there is exactly **one distinguished run** of this size, since two such runs would give at least $K^2$ pairs. This enlarged family is preserved on removing any runs preceding that one. [The formal reduction](../Tall.md#1-finding-the-long-run) proves these facts. In the estimates below we use the weaker bounds $t\ge48$ and $N\le K^2$.

### Bounding the number of extensions

Put $w=K^{1/6}$ and let $r$ count the consecutive singleton runs at the front of a list, capped at two. Weight each distinguished list by $w^{2-r}\ge1$. Let $S(n)$ count them with this weight through real length $0\le n\le N$. Use the integer
$$
u=\lceil3t/2\rceil+4.
$$

First consider the case that the distinguished run is at the front. For $n<K$ the count is zero. Otherwise there are $K$ possible run sizes, at most $n/K$ possible gaps and an underlying list of length at most $2n/K$. The induction bound for the number of underlying lists is at most $G\Phi(2n/K)$. For $1\le z\le K$, $\Phi(2z)\le6 z^{t+3}$ by the logarithmic derivative bound and $\Phi(2)<6$. Thus this case costs at most
$$
6 G K w^2 (n/K)^u = B e_u(n),\qquad
B=6G K^{4/3-u}u!\,2^{\binom u2}.
$$

In every other case remove the leading run. The bounds below describe the action on a term $e_j(n)$ of a majorant for $S(n)$, for any $j\ge u$.

* A fresh singleton does not increase the weight and takes $e_j$ to $e_{j+1}$. Longer fresh runs can multiply the weight by $w^2$. Their additional multiplier on $e_{j+1}$ is at most
  $$
  w^2(2/3)^j(1+3/(j-1))\le \tfrac1{10}(2/3)^{j-u}.
  $$
  Use Section 1 and sum over $l\ge2$ by the integral bound.
* A switched singleton above a list with $r<2$ decreases the weight by the factor $1/w$. If $r=2$ it has to include at least two gaps. By [the bound for two singletons](../Fibonacci.lean) their sum is at least $3m/5$. Longer switched runs use the general factor $w^2$. There are at most $3K$ positions. Thus the sum of the switch multipliers on $e_j$ is at most
  $$
  3K\left(w^{-1}(2/3)^j+(5/8)^j+w^2\,2^{-j}(1+4/(j-1))\right)
    \le\tfrac12(2/3)^{j-u}.
  $$
  Use $m\le2n/(l+2)$ for $l\ge2$ and the decreasing-power integral bound.

For the two numerical inequalities divide by $(2/3)^{j-u}$ and take $j=u$. One may decrease $u$ to $3t/2+4$. The resulting terms decrease with $t$, so $t=48$ suffices. The checks in [verify.py](verify.py) use only rational numbers at that point.

### Summing the extensions

Write $a_j=\frac12(2/3)^{j-u}$, $b_j=1+\frac1{10}(2/3)^{j-u}$. Set
$$
c_u=\frac1{1-a_u},\qquad c_{j+1}=\frac{b_j c_j}{1-a_{j+1}}.
$$
Every $c_j$ is bounded by $\exp(3(1/10+1))<32$ using $-\log(1-a)\le2a$ on $[0,1/2]$. Consequently the series below converges and
$$
S(n)\le B\sum_{j\ge u} c_j e_j(n)\le 32B\Phi(n).
$$
This gives the numerical test for [the weighted recurrence](../Tall.md#3-removing-runs-from-tall-lists) using $f(n)=B\sum_{j\ge u}c_j e_j(n)$. For the first inequality induct on $\lfloor n\rfloor$. Each input list has positive length and the input cutoffs are at most $2n/3$. For $n<K$ there is nothing to prove. For $n\ge K$ the source and the switch terms at order $u$ cost $1+a_u c_u=c_u$ in units of $B$. The fresh and switch terms at the next orders cost $b_j c_j+a_{j+1}c_{j+1}=c_{j+1}$. This also justifies the bound when the integrals over fresh runs are used, since the majorant is nondecreasing.

At $n=N$ multiply by $(4K)^5$ for the fifth moment. Dividing by $G\Phi(N)$, the cost from $K=2^t$ is at most
$$
D_t=2^{18+(19/3-u)t+\binom u2} u!.
$$
Both $D_{48}$ and $D_{49}$ are less than $2^{-20}$. The ratio
$$
D_{t+2}/D_t=(u+1)(u+2)(u+3)\,2^{u-3t+29/3}
$$
is less than $1/2$ in both starting cases and decreases along each parity, since $u$ then increases by three and the exponential factor falls by eight. The total from this section is below $0.001$.

Adding Section 2 gives less than one, completing the induction for (1).
