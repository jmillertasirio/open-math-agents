# Subsets and larger steps

Use the [subset estimate](../bridge/Envelope.md) for a signed family of independent marks in the [step expansion](../spectrum/README.md). The step is $d$, the weights are positive and sum to $d-1$. The sign $\sigma$ is that of the coefficient in the expansion. The price bounds the negative part of the sum with kernel $\sigma K_d$ at arguments through $Cn$, $C=2d\cdot 2^p$. Multiply it by the absolute coefficient.

## 1. Arbitrary rows

[plans.py](plans.py) generates the signed rows through 64, together with the list to be run through the subset procedure. There are 245 such rows.

* For 7 and 8 and the distinguished powers-of-two families at 16 and 32, [Extras.cpp](Extras.cpp) uses the same exact base as the larger comparison. The cutoffs for $n$ at $p=0$ are 32768, 16384, 8192 and 8192, respectively. Take the minimum with the old price at the same endpoint.
* Use [Variable.cpp](Variable.cpp) on every remaining signed family at steps 9 through 31 and on the selected rows above 32. The exact list bound $B$ is 64 at the lower steps and 32 at the higher ones. The number $Q$ of subdivisions is one. At $p=0$ round $\lceil 262144/(2d)\rceil$ up to a power of two for the cutoff. Use all the usual moment endpoints but only every fourth endpoint and the first positive one for the final price recursion. A lookup rounds up. Take the extra forced estimate through depth four and stop at depth fourteen. The four distinguished families use the original limits five and eighteen.

The common code is [Sampler.hpp](../bridge/Sampler.hpp) and [RunBounds.hpp](../bridge/RunBounds.hpp). The following details apply to the generalization.

1. The single-list mass recurrence uses the signed losses. Multiply the histogram differences by $\sigma$. The peak $\pi$ on one assignment is two for $d=11,\sigma=1$ or $d=13,\sigma=-1$. It is one otherwise. The two adverse pulses are respectively 11 and 13 apart. This also gives the peak for the empty list with any nonempty subset of marks.
2. The empty subset bin always stores the bare count. Whenever the old subset is empty in a direct estimate, apply $\pi$ once. In particular, assigning all $s>0$ marks to a new run of $k$ gaps costs $\pi k^s$ before refinement. This factor also occurs in the matching first-run correction. A short signed sum already includes its peak factor.
3. The same arithmetic-progression test on the signed kernel gives the bound two for every tested interval when $\gcd(w,d)\mid12$. The test only needs $p<d$ for the improvement that charges $2k^{s-1}$ on new marks. Use $d$ as the cutoff if there is no failure below it. This works also at $d=12$, where the divisibility test always passes.
4. In the free contribution with at least one full mark, take the additional [signed cell price](Layers.md) where present. At other steps and depths keep the ordinary price. [Refine.hpp](Refine.hpp) checks the remaining weights before applying this alternative.
5. Cumulate the free contribution with no full marks by a right sum on the chosen price endpoints. At a parent endpoint $n$ use the rounded-up child location for $\lfloor n/2\rfloor$. The child array always extends this far. The other alternatives are pointwise upper estimates through $Cn$. The running maximum gives a nondecreasing result.

## 2. Direct small prefixes

[Direct.cpp](Direct.cpp) supplies an **additional** exact price, independent of the run model. For $s$ marks, use lengths through $b_s$ as follows.

| $s$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $b_s$ | 1536 | 672 | 156 | 56 | 31 | 20 |

For each $m\le b_s$ compute the exact number of lists having all $s$ prescribed borders. This uses the [compact recurrence](../../compact/README.md) with budget $3072\ge 2^s b_s$. The constant word gives a single period set with every possible border. Its contribution for each row is the polynomial
$$\prod_{i=1}^s(1+x^{a_i}+\cdots+x^{m a_i}).$$
Add only the counts in excess of one. They can be found by visiting sorted tuples, abandoning a partial selection as soon as its count is one. Extra marks can only decrease a count and the constant set always survives. Apply every distinct permutation, including the effects of repeated marks.

If $D_j$ counts the resulting assignments at $j=Cm-\sum_i a_i v_i$, with zeros at negative indices, the exact loss obeys
$$g(t)=g(t-d)+\sigma(D_{t-d-1}-D_{t-d}+D_{t-d-12}-D_{t-d-13}).$$
Start at zero for $t<0$. The smallest argument touched by a larger list is at least $(b_s+1)(C-d+1)+d$. Thus at each $p$ the running maximum through $Cn$ is valid up to
$$n\le\min\left(\left\lfloor2^{19}/C\right\rfloor,\left\lfloor\frac{(b_s+1)(C-d+1)+d-1}{C}\right\rfloor\right).$$
The calculation checks that eight times the full bound $\sum_{m\le b_s}A(m)(m+1)^s$ fits in a signed 64-bit integer. This controls both the histograms and the signed stride sums. The separate [audit](audit.py) computes small prefix maxima directly.

## 3. Steps 32 through 128

[Tuned.cpp](Tuned.cpp) uses an unsigned upper count for these steps and takes the better of this and a second signed count through step 64. In the unsigned count drop the forbidden equalities between adjacent selections in [the weight construction](../spectrum/weights.py). This enlarges the set of assignments. Charge only the two negative pulses for each assignment. No signed cancellation is used on this enlarged set. In the signed count keep all the terms of inclusion and exclusion, applying the sign as in Section 1. Use the subset estimates on the rows selected for them. Use the following estimate for every other row.

With $P=m+y$, $y\ge1$, the total length is
$$(d+1)m+d y+\sum a_i u_i$$
for independent prefixes $u_i$. The two adverse equations use $k-1,k-12$ for a positive coefficient and $k,k-13$ for a negative one. There is at most one solution in $y$ for fixed choices across both equations. A necessary restriction is
$$(d+1)m+\sum a_i u_i\le N-d.$$

Use the [prefix rank bound](../bridge/Steps.md) with the actual weights $a_i$ and 96 bins, with separate classes for all seven switch ages. Also use the combined family bound. Take the minimum. Keep the empty tail in both the combined bound and the class with zero age that also contains the repeated runs. This supplies its one assignment in **every** row, including when the signed decomposition uses a mixture of rank and subset estimates.

Alternatively omit the last weight $a_s$ from the length restriction and solve for its prefix modulo $d$. Write $g=\gcd(d,a_s)$, $o=d/g$ and let $l$ be two if $g$ divides the distance between the equations, one otherwise. There are at most $l$ residue classes modulo $o$. The number of possible last choices on a tail of length $m$ is at most
$$\min\left(l(1+\lfloor m/o\rfloor),\quad r+l(1+\lfloor\beta_r m/o\rfloor)\right),$$
using the rank parameters $r,\beta_r$ of the class. Indeed, apart from at most $r$ initial positions the remaining prefixes all lie in the final interval of width $\beta_r m$. For $r=0$ use $\beta_0=1$. Evaluate at the upper bound on $m$ from the other positions. Sum by the number of weights and the pair $(o,l)$, taking the smaller of the full rank count and the congruence count in each group.

## 4. All later steps

Use the [congruence estimate](../bridge/Steps.md) starting at 129, with the same projected masses and small-$P$ bound as in the larger range. The masses through 128 are exact. The hypotheses on monotonicity for the cumulative upper estimates thus apply from the new starting point. At $N\le 2^{18}$ and $P>16$ only $d\le 2^{14}$ can enter. [Ranks.cpp](../bridge/Ranks.cpp) saves this additional sum, including the small-$P$ term and $N+1$ for empty tails. For empty tails each step $129\le d\le N$ has at most one positive gap size across the two equations. Taking the smaller of the resulting estimate for steps from 32 and $F_0(N,32)$ gives the final price.
