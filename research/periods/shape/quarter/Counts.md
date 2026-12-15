# Two upper bounds used in the comparison

The [comparison](README.md) needs an upper bound on the cumulative count $T(n)=\sum_{m=0}^n A(m)$. It also uses cancellation between two adjacent residue classes of borders. Both use the same scale
$$\Phi(y)=\sum_{j\ge0}\frac{y^j}{j!\,2^{j(j-1)/2}}.$$

Write $B_L$ for the suffix lengths of a [gap list](../README.md) $L$, including zero and its total length $m$. It has $h$ gaps. For $r$ modulo five put
$$
B_r(n)=\sum_{|L|\le n}\#\{v\in B_L:v\equiv r\pmod5\},
$$
and use $B_r^\circ$ when omitting $v=m$. This removes the sole border at $m=0$. Put
$$
D(n)=\max_{r\bmod 5}\max\left(
 |B_r(n)-B_{r+1}(n)|,\ |B_r^\circ(n)-B_{r+1}^\circ(n)|
\right).
$$

[Counts.cpp](Counts.cpp) gives the following bounds through $2^{36}$. Each row of [the table](counts.tsv) covers all arguments up to the displayed power of two.

$$
T(n)\le6.1085\Phi(n),\qquad D(n)\le22\Phi(n).
$$

[The last section](#4-continuing-the-count) gives $T(n)<6.109\Phi(n)$ for **all** $n\ge0$. The same bounds apply at real arguments by rounding the count down to an integer argument.

## 1. Basic recurrences

Use the [window counts](../window/Counts.md) and the [refined step bounds](../bridge/Steps.md). Write $U_0(n),U_1(n)$ for the number of **nonempty** forced lists with length at most $n$, and the sum of $h$ on the same family. A list is forced if its first gap is at most the total of the rest. Its step is at least two. We use these upper bounds.

* The array `extra` gives both quantities, with an extra one at order zero for the empty list. The group of index zero bounds lists with at least two identical initial gaps, again allowing the empty list.
* Write $R_j(n,d)$ for the cumulative count at steps at least $d$, weighted by $\binom hj$. The array `H` of the step calculation gives the bounds. In particular $U_j(n)=R_j(n,2)$ for $j=0,1$.

Take the better bound where both are available. Use
$$Ff(n)=\sum_{i=0}^{n-1} f(\lfloor i/2\rfloor).$$
Free extensions give the exact decomposition
$$T(n)=FT(n)+1+U_0(n).$$
After a free extension every old border is proper. The only new border is the full length. With a fixed old list of length $m$, the possible lengths $2m+1,\ldots,n$ form an interval. The difference between the two residue counts among these new borders has absolute value at most one. The forced part costs at most $h+1$ per list. This proves
$$D(n)\le FD(n)+T(\lfloor n/2\rfloor)+1+U_0(n)+U_1(n).$$

For the induction it suffices to use a pointwise majorant $g\ge D$ inside $Fg$. Exact initial values for $T$ come from [the full count](../../compact/results.tsv) through 8,192. Through 4,096 compute $D$ exactly by accumulating [the counts with one required border](../../compact/README.md) in five bins. For proper borders remove the full-length contributions at **each** length, including zero.

## 2. Improving the forced part of the count

From 8,193 through 16,384 the [first fifteen columns](../marks/steps.tsv) give one more upper bound on $T(n)$. Sum the columns through $n$, add one for the empty list and add $R_0(n,16)$.

For a separate bound at all lengths, count step two using the position of its mark, then add $R_0(n,3)$ to cover every higher step. For $d=4,8,16,\ldots$ let
$$
S_d(Y)=\sum_L\#\{v\in B_L:dm-v\le Y\},\qquad
I_d(Y)=\int_0^Y S_d(t)\,dt.
$$
The number of lists of step two through $n$ is $\sum_{y\ge1}S_4(n-2y)$, using zero at negative arguments, since their length is $4m-v+2y$. It is at most $I_4(n)/2$ by monotonicity.

In $S_d(Y)$ the full marks give $T(Y/(d-1))$. For a proper mark on a list starting free, write $m=2b+z$ with $z\ge1$. The mark is now an arbitrary border on the old list of length $b$. Summing as above gives an upper bound $I_{2d}(Y)/d$.

For a proper mark on a forced list set $r=\lfloor Y/(d-1)\rfloor$ and $b=\lfloor 2Y/(2d-1)\rfloor$. All the marks cost at most $U_1(r)$. Marks of length at most $m/2$ alone cost at most $U_1(b)$. For a leading singleton at most one proper border can exceed $m/2$. Indeed at a switch the second suffix length is less than the new gap by the [switch rule](../Asymptotics.md), and the new gap is at most $m/2$. For repeated leading gaps take all proper marks. With $J(r)$ the sum of $h$ on the repeated family we get
$$
S_d(Y)\le T(r)+\min\big(U_1(r),U_1(b)+U_0(r)+J(r)\big)+I_{2d}(Y)/d.
$$
At $d=2^{37}$ only the empty list can enter for $Y\le2^{36}$, so the last integral can be omitted there. On each cell compute the integrals in decreasing order of $d$. The upper endpoint price for $S_d$ times the width bounds its integral on the cell. The lookups of $T$ above round $r$ up to an earlier grid endpoint if it exceeds the direct table.

## 3. Normalization and rounding

Use the [grid](../window/Counts.md) with all integers through 1,024 and 256 equal subintervals per doubling thereafter. At zero both ratios equal one. Through each exact base check all integers and accumulate the exact-base free sums with upward rounding.

On a later cell $(m,n]$ use as $c$ the larger of the two upper ratios at the cell ending at $m/2$ and the cell $(m/2,n/2]$. This applies separately to $f=T,D$. For $m\le x\le n$ at integer arguments,
$$
Ff(x)\le G+c(\Phi(x)-\Phi(m))
$$
where $G$ bounds $Ff(m)$. Indeed $f(\lfloor i/2\rfloor)\le c\Phi(t/2)=c\Phi'(t)$ for $i\le t\le i+1$ in the cell. Use the displayed bound at $n$ as the next $G$. After division by $\Phi(x)$ the right side is affine in $1/\Phi(x)$, so take the larger endpoint ratio. Divide the separate costs of Section 1 by a lower bound on $\Phi(m)$. For the alternative using fifteen columns divide at each individual integer, with the step remainder taken at the cell endpoint.

All reported upper bounds use directed rounding. The integer totals and residue differences fit in signed 128-bit storage. For the initial columns even $2^{14}\cdot 15\cdot10^{25}$ bounds the sum by the checked field widths. Each marked count for the residue calculation is at most the full count at that length and fits in signed 64 bits. There are fewer than $2^{24}$ entries. Conversion uses the upper enclosure in [Tables.hpp](../bridge/Tables.hpp). Series bounds, rounding and exception checks are as in [the earlier finite calculation](../discrete/Finite.md).

## 4. Continuing the count

Assume $T(x)\le c\Phi(x)$ through $2^j$, $c\ge1$. For $2^j<n\le2^{j+1}$ the same derivative argument gives
$$T(n)\le c(\Phi(n)-1)+1+U_0(n)\le c\Phi(n)+U_0(n).$$

For $36\le j<93$ use the unmodified [range estimates](../range/Prices.md) at $k=8n$, level $j+3$. The term `forced(8, (), 0, 2)` bounds $U_0(n)/\Phi(n)$ by expanding through step two or using the direct bound. Here the cutoff on length is $8m\le k$ with no prescribed positions. [compare.py](compare.py) adds fewer than 82 millionths over these 57 doublings.

For $j\ge93$ use the [geometric bound on the forced weight](../beyond/Signs.md#2-cumulative-signs-at-all-large-lengths). In that argument the bound on $U(n)\ge U_0(n)$ already uses $\Phi(n)$ for the denominator, and the other charges can be dropped. The loss summed from $j=93$ is below $0.06\cdot 2^{-13}$, less than eight millionths. This proves the stated uniform upper bound. Only after this calculation may the multiplier of $\Phi$ for the unsigned count be capped at seven in the remaining price calculations.
