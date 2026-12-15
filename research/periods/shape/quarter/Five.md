# A congruence at step five

This sharpens one term of [the difference estimate](../range/Differences.md#the-exception-at-step-five). The calculation uses it at levels 37 through 43. The purpose is to charge a discrepancy between residue classes in place of the entire marked count at the last expansion.

Let $2^\ell=K\le k\le N=2K$. As in the [range prices](../range/Prices.md), use units of $\Phi(k/8)$. We write $B(a,p),B_1(a,p)$ for the basic prices for the count and first height moment, and $U(a,b,p)$ for a forced price with prescribed prefix coefficients $b$ and $p$ integrations. The expressions below omit the outside integration factor until the indicated divisions.

## 1. The last prefix

Take the pattern with length $5x+6m+4u$, $x\ge1$, $u$ a positive prefix on a free list of length $m$. Remove a free gap whenever the current prefix is positive and the list starts free. At depth $j$ we have
$$
 5x+S+a_j b+4v,\qquad
 S=\sum_{i=1}^j10\cdot2^{i-1}y_i,\qquad
 a_j=10\cdot2^j-4.
$$
Here $b$ is the residual length, $v$ a prefix sum between $0$ and $b$, and $y_i\ge1$. At each removal a positive prefix was the free gap plus an arbitrary old prefix. Thus all the inner lists and positions in this expression are allowed with no additional condition from the earlier removals.

Use the [previous argument](../range/Differences.md#the-exception-at-step-five) up to depth $J=12$. For one first difference the part with $v=0$ at depth $j$ costs at most
$$\big(3B(2a_j,j)+2U(a_j,(),j)\big)/10^j.$$
At $j<J$ also charge $U(a_j,(4),j)/10^j$ for $v>0$ on forced lists. These forced prices use expansion through step three. At $j=J$ it remains to cover $v>0$ on **all** lists.

## 2. An exact common interval

Fix the excesses $y_i$ at depth $J$. Let $a=a_J$, $s=a+4$ and $t=b-v$, so $t$ is a proper border, possibly zero. The expression for the output becomes
$$5x+S+sb-4t.$$
At an argument $q$ the possible value of $x$ is unique. Its integrality is equivalent to $t\equiv q\pmod5$ since $5$ divides $S$ and $s$.

For the first differences take the pairs $(k,k-1)$ and $(k-12,k-13)$, with opposite orientations. For each pair let $Y$ be its smaller argument minus $S+5$. For
$$sb\le Y$$
the requirement $x\ge1$ holds at both arguments whenever the residue matches. The signed difference from this common interval has absolute value bounded by
$$D(Y/s)\le22\Phi(Y/s)$$
using [the proper-border residue estimate](Counts.md). At negative $Y$ the interval is empty. The bound applies since $N/s\le 2^{36}$ here.

Integrating the $J$ excesses gives scale $s/2^J=10$ and outside factor $10^{-J}$. This cancels the scale multiplier $10^J$. By the [basic ratio estimate](../range/Prices.md#1-a-normalized-bound-for-each-dilation) the normalized cost for this part is at most
$$22\frac{\Phi(K/10)}{\Phi(K/8)}.$$

## 3. The remaining interval

Only a negative contribution needs a bound outside the common interval. Since $v\ge1$, even at the larger of the two arguments a necessary condition is $ab+4v\le Y+1$, and hence
$$ab\le Y<sb.$$
Holding everything except $y_1$ fixed, $Y$ has spacing 10. This leaves at most $1+4b/10\le1+2N/(5a)$ choices of $y_1$. Remove its term from the inequality on $ab$. Count all $h$ positive prefixes of the remaining list and integrate the $p=J-1$ excesses with coefficients $20,40,\ldots$. The normalized cost for this part is at most
$$\left(1+\frac{2N}{5a}\right)B_1(a,p)/20^p.$$

Double the three parts for the two first differences. [compare.py](compare.py) performs the calculation in `Quarter.five`. It uses the original estimate from level 44 onwards.
