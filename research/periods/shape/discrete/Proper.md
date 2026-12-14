# Proper borders at one length

Let $A(n)$ be the count of legal gap lists of total length $n$. The accumulated signs in the [first part](Finite.md) include both the empty and the full border. Now omit the full border and fix the length. Put

$$H(n)=\sum_{|L|=n}(\sigma(L)-\epsilon_n),\qquad H_+(n)=H(n),\qquad H_-(n)=A(n)-H(n).$$

The objective is

$$0<H(n)<A(n)\qquad(n\ge2).\tag{1}$$

At $n=0,1$ the values are $0,1$ respectively. Both inequalities are about sums over all the lists. An individual list can have a negative proper sum.

The [signed recurrence](../../compact/Weighted.md) checks (1) through 7680. At a larger length $n$ the lists starting with a free gap contribute exactly

$$C_\eta(\lfloor(n-1)/2\rfloor)$$

to $H_\eta(n)$. Indeed, the proper borders are all the borders of the old list, including its full length. We need an upper bound on the cost from the remaining lists, namely how much their contribution can subtract. The [finite calculation](Finite.cpp) uses two estimates, one up to $2^{30}$ and one from there to $2^{60}$. The [infinite estimate](ProperTail.md) uses the same decomposition as the second one. The following arguments adopt the notation of [the cumulative estimate](Finite.md).

## 1. Projecting to coefficients

Stop at the first free gap $P$ from the front of the output. Let $L$ denote the tail after $P$, with length $m$ and height $h$, so $P\ge m+1$. Each preceding gap copies a prefix of the gaps already present. Record the prefix positions. By the [progression rule](../README.md) we have

$$n=dP+m+\sum_{i=1}^s c_i u_i,\qquad c_i>0,$$

with distinct increasing positive prefix sums $u_1,\ldots,u_s$ of $L$. The integer $d$ is the step. For fixed instructions and tail, there is at most one possible $P$ at a given $n$. If the number of gaps through $P$ is $j$, the contribution to $H_\eta$ is $P_\eta(L)$ plus $j-1$ signs with factor $\eta$. For $d\ge2$ its cost is at most

$$L_\eta(L)+j-3/2.\tag{2}$$

This holds since $P_\eta(L)\ge1/2-L_\eta(L)$.

In the part **before** $P$, replace every gap by its coefficient of $P$. The list of coefficients $D$ has positive entries with sum $d-1$. We need two facts about it.

* It is a legal gap list in which every free gap is minimal, i.e. equals one plus the length of the list to its right.
* If $D$ has $f$ free gaps, at most $(1+h)^f$ sets of instructions can give it over a fixed $L$.

To prove the first assertion, build outwards from $P$. A copied prefix reaching $P$ has coefficient $1+|D|$, a new minimal free gap. Here $|D|$ refers to the coefficients already placed. A prefix stopping earlier gives a prefix sum of $D$. A repeat of the first gap remains a repeat. Consider a prefix going strictly beyond the initial run of coefficients $q$ and stopping before $P$. The run coincides with a run of equal actual gaps, except that the original $P$ is omitted if that run includes it. Indeed a switch always increases the coefficient, since its prefix contains at least two positive coefficients or reaches $P$ beyond the current front.

Let $E$ be what follows the run in $D$. When $q$ was first inserted it was either a minimal free gap, with $|E|=q-1$, or a legal switch over $E$, with $q\le |E|<2q$ by the run rule. The latter use of legality is inductive. In a prefix past the run, the only possible extra multiple of $q$ comes from a prefix of $E$ of sum $q$. Such a prefix exists only in the switch case, and then is unique. It ends at the same place as the prefix copied to create the run. Its actual sum is exactly the actual first gap. Hence that choice would be a forbidden multiple also for the actual list. Prefixes within the run obey the repeat rule immediately. This proves legality, starting with the empty list.

For the second assertion, a coefficient that copies within $D$ specifies the endpoint uniquely by positivity. A minimal free coefficient reaches $P$ and can stop there or at one of $h$ positive prefixes of $L$. The height of $D$ is $j-1$, and $2^f\le d$ since each minimal free gap doubles one plus the previous length.

## 2. Steps from 2 to 15

[SmallSteps.hpp](SmallSteps.hpp) enumerates the instructions with all their coefficients for these steps. There are at most three distinct $u_i$, since one can occur for the first time only on reaching $P$. For $s=0,1,2,3$ use a sample tail of $s$ unit gaps with $P=s+1$. Generate all the prefixes available for copying, keeping a formal coefficient vector for each. Keep only outputs with all $s$ variables used, and step in the desired range. This gives 256 profiles counted with multiplicity.

Here is why the sample is valid. If the run at the front has actual gap $p$, the length after the run is less than $2p$. A prefix ending within the run is allowed only at the first position. Past the run the only possible forbidden position is the end of the prefix copied to create $p$ if it was a switch. In the free case there is no such position. These decisions refer only to equality and order of prefix positions. Replacing the selected positive prefixes by those of the unit sample preserves all the decisions, including a copy that ends exactly at $P$. Each selection of $s$ positive prefixes in an arbitrary $L$ is therefore covered.

Use $N$ for a common upper endpoint for $n$. The general restriction on $m$ is $m\le(N-d)/(d+1)$. For each age $r$ and type in [the cumulative calculation](Finite.md), choose the subset of the $s$ positions lying in the first $r$ gaps, including their exact indices. There remain $l$ positions chosen after $r$, giving the factor $\binom{h-r}l$. If the bound on the $i$th suffix is $\alpha_i m$, its corresponding prefix is at least $(1-\alpha_i)m$. Use $2/f_i$ for $\alpha_i$ in the switched family and $1/f_{i-1}$ in the free family, for $1\le i\le r$. For positions beyond $r$ use the bound for $r$, with $\alpha=1$ when $r=0$. Hence use the moments for (2) up to

$$\left\lfloor\frac{N-d}{d+1+\sum c_i(1-\alpha_{\text{position of }u_i})}\right\rfloor.$$

Two improvements apply at step two, where $j=2$.

* With one positive prefix and age zero, the mark $v=m-u_1$ is proper. If $v\le m/2$, then $m\le 2(N-2)/7$. For larger marks use the first-run bound from Section 5 of [the cumulative calculation](Finite.md) at $(N-2)/3$. At these arguments the latter upper estimate includes all forced lengths. Take the smaller of this split bound and the one from all $h$ choices.
* With no positive prefix we have $n=2P+m$. For a forced tail use (2). For a free tail $L$ at length $m$, let $K$ be the list after its first gap. The contribution is
  $$P_\eta(K)+\eta\epsilon_m+\eta\epsilon_{(n+m)/2}.$$
  The sum of the first term for fixed $m$ is nonnegative by the cumulative bound. Let $M=\lfloor(N-2)/3\rfloor$. For $m\equiv n\pmod 2$ up to the true endpoint, the free count $U(\lfloor(m-1)/2\rfloor)$ is nondecreasing, with zero at $m=0$. Its sum over one parity is at most half the total plus half the last value, by alternation. The last sign in the display alternates on this parity, so costs at most the last value. Consequently the two signs together cost at most
  $$\tfrac12(FU)(M)+\tfrac32 U(\lfloor M/2\rfloor).$$

Up to $n=11520$ we replace the entire step-two cost by its exact value, discarding any gain. [step2.py](step2.py) uses the single-mark counts $C(m,v)$ and full sign sums $W(m,v)$ from the [weighted recurrence](../../compact/Weighted.md). Every marked list gives one start at $4m+2-v$ and recurs every two lengths. The proper sum of an output is the full sum of the marked list plus $\epsilon_{m+P}$. The latter sign starts at $-1$ for $P=m+1$ and alternates at subsequent visits. Accumulate counts and full sums with stride two, and subtract the previous alternating count and the new starts to obtain the new alternating count. The cutoff only needs $m\le3840$, since the first visit is no earlier than $3m+2$.

## 3. Steps at least 16

[Cores.hpp](Cores.hpp) first counts the coefficient lists from Section 1, with upper estimates after length 512. It uses a separate cumulative table, at all integers through 512 and thereafter 16 subdivisions per doubling up to $2^{29}$. For each nonempty list of coefficients with height $b$, put $z=b-1$ and let $f$ be its number of free gaps. Use cumulative moments of $\binom zl$ by $f$ and the number of initial singleton runs capped at five. For each class also store the same moments with an extra factor equal to the number of eligible switches. The extra factor is needed to one order less. As in the main grid, assign one additional order at the rounded endpoint $2M/3$ when the order at $M$ is known, and propagate orders backwards. At least order one is retained.

In the small table enumerate by prepending a repeat, a legal switch, or the sole minimal free gap. For first gap $p$ and total $a$, the number of eligible switches is exactly $b-\lfloor a/p\rfloor$. Indeed every multiple of $p$ through $a$ is a prefix sum by periodicity, and these are exactly the forbidden choices when a switch is required.

At an upper endpoint $M>512$, sum the following contributions.

1. The all-ones lists have $f=1$ and no switches. They give $\sum_{i=1}^M\binom{i-1}l=\binom M{l+1}$. Only the length-one list has a singleton run at the front.
2. A run of $k$ minimal fresh gaps over a nonempty list uses the input through $\lfloor(M-k)/(k+1)\rfloor$, adding one to $f$. Here only the last of the $k$ equal gaps is free.
3. For a switched run of $k$ copies, retain $f$ and use the rank bound of [Section 3](Finite.md) with factor $b-1=z$. Use 12 subdivisions through $k=4$, four through $k=10$, and one thereafter. Take the minimum with the extra-factor estimate at $\lfloor 2M/(k+2)\rfloor$. When there are $r\ge2$ initial singleton runs, also take the minimum with the sum of the estimates for positions $2,\ldots,r$ and at most $z$ additional positions at the bound for position $r$. The bound on the suffix at position $i$ is $2/f_i$ times the input length.

In the last two cases $k\le M/2$. Increment $z$ by $k$ using binomial translation. The new number of eligible switches is the **old** $z+1$ for a fresh run and the old $z$ for a switched run, since the old length is respectively below the new gap or between it and twice that gap. This accounts for the extra moments by a multiplication before translation. A singleton increments the capped number of initial singleton runs, and other runs reset it. Use individual sizes through 11, then groups from $k$ through $K=\min(\lfloor M/2\rfloor,k+\lfloor k/5\rfloor)$, with the lower size for input restrictions and the upper one for the shifts. The factors for the new switch counts do not depend on the size of the run.

### Combining the two tables

First take $16\le d\le(N-1)/3$ and $m\ge1$. At each $d$ and $f$ use $m\le\lfloor(N-d)/(d+1)\rfloor$. A coefficient list contributes at most
$$(h+1)^f\left(L_\eta(L)+1/2+z\right)$$
per tail, by (2). Use the two cumulative quantities for coefficient lists, count and sum of $z$. The corresponding residual quantities are sums of $(h+1)^f(L_\eta+1/2)$ and $(h+1)^f$ over all nonempty tails. Multiplication by $h+1$ has nonnegative coefficients in the binomial basis. Remove the empty list, whose count and losses are exactly $1,0,1/2$.

For clarity, subtraction of ordinary cumulative upper estimates need not bound a single increment. Here we use summation by parts. Replace each of the two cumulative upper estimates by its running maximum. At the starting point $d-1=14$ both are exact, even in machine arithmetic, from the small enumeration. Their successive nonnegative differences therefore give masses with cumulative sums dominating the true ones from 15 onwards. For each grid cell use the residual quantity at its smallest $d$. The **true** residual quantities are nonnegative and nonincreasing with $d$, so summation by parts justifies the replacement. We can then replace each such quantity by its upper bound. A last partly used cell is included in full.

For $d>(N-1)/3$ and $m\ge1$ we must have $P=2$ and $L=[1]$, since $n\ge dP+m$. Remove the first run of $k$ copies if it is switched. Its gap is determined by $n,k$ and the remaining list. The remaining length is at most $2N/(k+2)$, so the remaining coefficient list has length at most

$$\left\lfloor\frac{\lfloor2N/(k+2)\rfloor-1}{2}\right\rfloor-1.$$

For a nonempty coefficient list use the two cumulative quantities there, with multiplicity at most $2^f$. The proper contribution costs at most $z+1+k$, since $\sigma([1])=0$. Sum over $k$, grouping from $k$ to $k+\lfloor k/3\rfloor$ from size ten onwards. Use the lower size for the argument, the upper size in the factor. There are at most $N$ possibilities each for a switched run leaving an empty coefficient list, for no switch over this fixed tail, and for outputs with $m=0$. In the last case the gaps must all equal $P$ since any switch would copy a forbidden multiple. All three cases together cost at most $3N^2$ by height.

## 4. Combining with the cumulative bound

For $2^{30}<n\le2^{60}$ use [the next estimate](ProperTail.md), implemented in [LargeSteps.hpp](LargeSteps.hpp). All the finite estimates on the costs apply on a cell $(M,N]$ with the upper argument $N$, including the split at $(N-1)/3$. The exact step-two costs take the maximum on the cell. All grid lookups of nonnegative cumulative quantities round up after the integer floor. For alternative upper estimates it suffices that each is valid throughout the cell.

On this same cell, $\lfloor(n-1)/2\rfloor$ lies at $M/2$ or in the next cell ending at $N/2$. Take the lesser of the two lower bounds for $C_\eta/P$ and subtract the upper cost divided by the lower bound on $P(M/2)$. This gives a lower bound on

$$H_\eta(n)/P(\lfloor(n-1)/2\rfloor).$$

The calculation checks that it is strictly positive throughout. For indices through the exact base, the two proper sums are checked directly. The arithmetic conventions, including downward rounding by sign reversal, are as in the [cumulative calculation](Finite.md).
