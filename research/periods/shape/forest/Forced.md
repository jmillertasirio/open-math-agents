# A separate estimate on forced lists

This calculation treats the distinguished families at $d=7,8,16,32$ in [the subset estimate](../bridge/Envelope.md). For seven the weights are $(2,4)$. For each of the powers of two they are $(1,2,\ldots,d/2)$ with each entry twice its predecessor. The sum $V$ is $d-1$. Write $C=2d\cdot 2^p$. We seek an upper bound on the negative part of the sum
$$\sum_{M,L,\,(v_i)}K_d\left(k-CM+\sum_i a_i v_i\right),\quad k\le N,\quad
K_d(z)=[X^z](1-X)(1-X^{12}) f_d.$$
Here $M$ is the length of $L$ and $v_i$ are independently chosen borders. In this note we take **only** lists whose first gap is forced. They have inner step $e\ge2$. Use [the projection variables](Expansion.md) $b,e,P,y,\alpha,x$, the subsets $U,R$ on new and old borders, and $Y,w,\beta$ as there.

[Split.cpp](Split.cpp) uses the single-list masses $E_j(L,R)$ of the subset estimate, on the old list of length $b$. With subdivisions $H$ and $V(R)=\sum_{i\in R}a_i$, these have the property
$$-\sum_{(v_i)_{i\in R}}K_d\left(z+\sum_{i\in R}a_i v_i\right)
\le\sum_{j=0}^{H V(R)} E_j(L,R)\,\mathbf1_{\{z+jb/H\ge d\}}.$$
Their cumulative bounds, including height moments, are the ones from [RunBounds.hpp](../bridge/RunBounds.hpp). For an empty subset it suffices to use one unit at zero. The rank method and the nonnegative weights in that estimate permit dropping forbidden projection choices **after** bounding the loss group by group. In particular the permission to overcount does not apply directly to a signed kernel.

## Small inner steps

Use $2\le e<16$ at $d=7,8$ and $2\le e<8$ at $d=16,32$. Keep the exact combinations of border locations, multiplicities and coefficients from the projection. For fixed old list and choices of projected prefixes, the outer argument before the old marks is
$$k-(w+Y)b-wy-\sum\beta_l x_l.$$

If $\gcd(d,w)\mid 12$, apply the checked prefix loss bound $A(w)$ in [the subset estimate](../bridge/Envelope.md). For fixed choices of the old marks, summing over $y\ge1$ is summing a prefix of the arithmetic progression of stride $w$ from its first nonnegative argument, or zero if there are no such arguments. Legality is constant as $y$ varies. A necessary condition for any contribution is
$$(w+Y-V(R))b+\sum\beta_l x_l+\sum_{i\in R}a_i(b-v_i)\le N.$$
Bound the count on this condition by the rank method with weights $\beta$ and the old weights combined. Multiply by $A(w)$.

Otherwise apply the mass rule above. For each mass index $j$ the number of positive $y$ that fit is at most
$$\frac1w\left(N-(w+Y-j/H)b-\sum\beta_l x_l\right)_+.$$
Here only the projected prefix variables require rank estimates.

For clarity, let $s$ be the sum of the rank weights in the applicable case. Use the age classes and lower locations of [the subset calculation](../bridge/Envelope.md). In each class the distribution for one independent prefix has an atom at zero, atoms for the first $r$ ranks and a uniform interval with mass $h-r$, with $h$ the number of gaps. Round each weighted position down in units $sb/48$. Convolve over the ranks, accumulating the power of $h-r$. In either case round $48(w+Y-V(R))+is$ down to a multiple of
$$\max(1,\lfloor 2^{\lfloor\log_2(48(w+Y-V(R))+is)\rfloor}/128\rfloor)$$
for a total bin number $i$. Denote the rounded number divided by 48 by $q$. In the first case take the corresponding cumulative moment through $\lfloor N/q\rfloor$. In the second case use $\rho=q+V(R)-j/H$ and sum the cumulative, mass-weighted moment over integer cutoffs $0\le u<\lceil N/\rho\rceil$, multiplying by $\rho/w$. This works because
$$(N-\rho b)_+\le\rho \sum_{0\le u<\lceil N/\rho\rceil}\mathbf1_{\{b\le u\}}.$$
Single-unit integrals use the preceding value. Longer blocks use the value at the right endpoint. The cumulative moments to be bounded are nondecreasing, even if their estimates vary.

## Larger inner steps

First take a nonempty old list and $P\ge17$. Write $J$ for the number of gaps from the front through $P$, inclusive. There are $J$ choices of new border for each mark in $U$. At prefix rank $t=0,\ldots,J-1$ the prefix before that border has length at least $t(M-b)/J$ by nonincreasing gaps. Put $\delta=\sum_{i\in U}a_i t_i/J$. The new marks therefore satisfy
$$CM-\sum_{i\in U}a_i v_i\ \ge\ Yb+(Y+\delta)\left(eP+\sum_l\alpha_l x_l\right).$$
The lower bound $17eY\le N$ is necessary even with all old marks at $b$, since $Y>V(R)$. Use this common test for the whole set of ranks. For the old mass at $j$, the number of $y$ to charge is bounded by
$$\left(\frac{N-(Y-j/H)b}{e(Y+\delta)}-b-\frac{\sum_l\alpha_l x_l}{e}\right)_+.\tag{1}$$
Dropping the restriction $P\ge17$ after the test is safe here.

### Reducing the number of ranks

For fixed other values, (1) is convex and nonincreasing as a function of $\delta$. If the numerator in its first term is nonpositive the whole function is zero. For a convex nonincreasing function $g$ let $L_j(g)$ be the average at $0,1/j,\ldots,(j-1)/j$. Then $L_{j+1}(g)\le L_j(g)$. Indeed, take $t$ uniform on $0,\ldots,j$ and let $u=t-1$ with probability $t/j$ and $u=t$ otherwise. Then $u$ is uniform on $0,\ldots,j-1$ and
$$\mathbb E[u/j\mid t]=t(j-1)/j^2\le t/(j+1).$$
Apply monotonicity and Jensen's inequality conditionally. Apply this separately to each mark, retaining the actual multiplicity $J^{|U|}$. A projection can at most double its step at each insertion. Thus $J\ge5$ for $e\ge16$ and $J\ge4$ for $e\ge8$. Use these lower bounds for the number of sampled ranks.

### Projected masses

At $d=7,8$ use the projected masses from [the step estimates](../bridge/Steps.md) for each number $f$ of choices. They include binomial moments in $J$ through order three. Convert to $J^{|U|}$ with nonnegative coefficients. Group the given step values additionally by rounding $e$ down to a multiple of $\max(1,2^{\lfloor\log_2 e\rfloor}/16)$, taking integer part for the unit. For $d=16,32$ the condition $17eY\le N$ gives $e\le226$ through $N=65536$. Enumerate those projection lists directly by [terms.py](terms.py) and take the actual powers.

Use the lower weights $c_l$ in [the step estimates](../bridge/Steps.md). For $f=1$ take $e-1$. Otherwise take $\lceil e/2\rceil$ in the first position and $2^{f-l}$ in each remaining position $l$. Rounding $e$ down and using these lower weights can only increase (1). To see this, first replace the coefficients in the numerator after bringing (1) over the common denominator $e(Y+\delta)$. If this numerator after subtracting the displacement term $(Y+\delta)\sum c_l x_l$ from $N-(Y-j/H)b$ is nonpositive, both bounds vanish. Otherwise the fraction increases as $e$ decreases. These lower weights are nondecreasing in $e$ for fixed $f$. Also $17eY\le N$ becomes weaker. Hence the summation by parts used in the step estimates applies to the relaxed count for the nonnegative combination of the binomial moments.

Use prefix zero plus the uniform interval of mass $h$ at each projection choice. Round each displacement $c_l x_l/(eb)$ down to units of $1/32$. For $q$ the resulting total in ordinary units, set
$$a=Y-j/H+(1+q)e(Y+\delta).$$
The price is the sum of $(N-ab)_+/(e(Y+\delta))$ against the corresponding old masses weighted by powers of $h$. For $m=\lfloor N/a\rfloor$ the numerator of that sum is
$$a\sum_{u=0}^{m-1}S(u)+(N-am)S(m),$$
where $S$ is the cumulative weighted mass on nonempty lists. Evaluate with integer cutoffs and directed upper bounds on the moments.

### Remaining lists

Use all lists with $P\le16$ from [Cap.cpp](../bridge/Cap.cpp), ignoring the inner step restriction. Also include the constant runs for the empty old list and $P\ge17$. At a length cutoff $n$ their count at step $e$ is $(\lfloor n/e\rfloor-16)_+$, and their height is $e$. In these two parts the negative part of a single $K_d$ is at most one. Assign each outer mark either to prefix zero or to a uniform rank of mass equal to height. Use 16 left endpoints for that uniform rank. These choices give a lower bound on $CM-\sum_i a_i v_i$ in the rank calculation, so the corresponding length cutoff and height moments bound the total loss. At $d=16,32$ the additional moments through order five in the same calculation are exported by compiling with `-DHIGH_POWERS`.

## Use in the comparisons

For seven and eight evaluate at depths $p=0,1,2$. The forced price is available as an alternative to the other forced bounds in [RunBounds.hpp](../bridge/RunBounds.hpp). Round the length cutoff for the outer argument up on a grid with 128 cells per doubling from 1024 to 131072. For the separate prices at 16 and 32 use only $p=0$, with 32 cells per doubling from 8192 to 65536.

The file `forced8.tsv` also records a bound at $p=0$ leaving out inner step two entirely. The [middle comparison](../bands/README.md) can then count the contributions with inner step one or two separately. In `without8.tsv` the same omission is made only when this particular forced bound is used inside the full subset calculation. If $B$ is a lower bound for the actual inner-step-two contribution, subtracting the additional cost $\max(0,-B)$ suffices. This covers both a bound with that part omitted and an alternative bound for the whole sum. The omission occurs only in the final combination at depth zero.
