# Comparison at $2^{17}\le k\le2^{18}$

Use all the definitions in [the larger comparison](../bridge/Difference.md). The decomposition of the loss into thirteen columns is unchanged. [Compare.cpp](Compare.cpp) implements the following refinements.

## 1. Marked equations and ranks

Suppose that a list of length $m>0$ and height $h$ has step at least $D$. We want to bound the cost of an equation
$$a m+b_1u_1+\cdots+b_s u_s=t\le N,$$
with $a>0$, all $b_i>0$ and the $u_i$ increasing positive prefixes at positions $1\le i_1<\cdots<i_s\le h$. As in [the larger-step bounds](../bridge/Steps.md), the equation has at most one solution in the free gap $P$ for a fixed tail, fixed instructions and fixed indices. Its spacing in $P$ is at least $aD$. The length and the selected prefixes are smallest at the least admissible $P$. Thus $F_s(\lfloor N/a\rfloor,D)$ is a bound for one equation.

For $1\le s\le3$ use also the following refinement. By nonincreasing gap sizes $u_j\ge m i_j/h$. Each qualifying index tuple gives a disjoint box
$$ (i_j-1)/h<x_j\le i_j/h\quad(1\le j\le s).$$
The box has volume $h^{-s}$, its coordinates are ordered, and throughout the box the least length is at most $N/(a+\sum b_j x_j)$. Consequently an upper bound is the integral over ordered coordinates in the unit cube of the admissible counts weighted by $h^s$. To form these weights from $F_1,F_2,F_3$ use
$$h=\binom h1,\qquad h^2=\binom h1+2\binom h2,\qquad
h^3=\binom h1+6\binom h2+6\binom h3.$$

Here is the integration rule. Put $p_i=\sum_{j=i+1}^s b_j$ for $0\le i\le s$ and $p_s=0$. The spacings $x_1,x_2-x_1,\ldots,1-x_s$ range over the unit simplex, and the linear form on them has distinct vertex values $p_0,\ldots,p_s$. The volume fraction below $t$ is
$$Q(t)=\sum_{i=0}^s\frac{(t-p_i)_+^s}{\prod_{l\ne i}(p_l-p_i)}.$$

For completeness, slice off the last vertex with barycentric coordinate $u$. With the remaining coordinates scaled to sum to one the normalized volume density is $s(1-u)^{s-1}$. Apply the formula for one fewer dimension at $(t-p_s u)/(1-u)$, starting from the indicator at dimension zero. Integrating the term for $p_i$ gives
$$\frac{(t-p_i)_+^s-(t-p_s)_+^s}{p_s-p_i}\cdot
\frac{1}{\prod_{l\ne i,s}(p_l-p_i)}.$$
The coefficients of the second powers add to the required one for $p_s$, since $\sum_i 1/\prod_{l\ne i}(p_l-p_i)=0$ for $s\ge1$. This last identity is the leading coefficient in interpolation of the constant polynomial one.

Use 96 equal subintervals of $[0,p_0]$. Compute increments of $Q$ exactly after multiplication by $96^s\prod_{i<j}(p_i-p_j)$, and divide volume fractions by $s!$ to obtain volumes. On each subinterval use the count at the left endpoint. The code asserts increasing fractions and total one. Here $p_0\le11$. The products fit signed 64-bit integers since even the sum of four absolute numerator bounds is at most $4\cdot 11^6(96\cdot11)^3<2^{63}$. As usual multiply the final price by the spacing allowance when the right side lies in a window of equations.

## 2. How to read the columns

Split the range into 256 closed cells $K\le k\le N$ of width 512. For the main terms at arguments $\lfloor(k-6-4i)/8\rfloor$, $i=0,1,2$, use the lower coefficients of [charges.tsv](../bridge/charges.tsv) on all intersecting rows. The result is $3c_\eta\Phi(K/8)$, after charging the same differentiation loss as in the larger comparison. Here $3c_+=6.860376$ for even $k$, $3c_-=9.572472$ for odd $k$. The scale is increasing.

* **Odd correction.** Price the step-four part with the smaller of the two estimates at each argument parity. Take the larger over these parities and add the cost of one equation for steps from five with coefficient two.
* **Full.** Use $2D_3$. For the common bound in $D_c$ on $C_+$ and the free part of the inner difference one can reduce the price from $T(m)$ to $\max(C_+(m),C_-(m))$. For even arguments only $C_+$ occurs. For an odd argument $t=2x+1$ the free contribution of the inner $A(x)$ uses the cutoff $\lfloor(x-1)/2\rfloor=\lfloor(t-2)/4\rfloor$. Hence the difference with $C_+$ gives exactly the complement at that cutoff, apart from the zero-length exception already allowed. Use $T$ through 7680. From there through 32768 both charges are at least $2.25\Phi(m)$ by the first three rows of the charge table. On each grid interval take the upper $T$ at the right endpoint less $2.25$ times the lower scale at the left, then take running maxima. Use [the signed difference estimates](Layers.md) for the other terms of $D_c$.
* **Proper.** Use the grouped inner steps for the forced tail starting at step three, row 1 of the [single-border calculation](Displacements.md), and the least of the estimates on the old borders of step two, including the [designated price](Layers.md).
* **Shift.** Use $3W_8(N/8)+10\Phi(N/16)$ with the [displacement refinement](Displacements.md). Use its $W_4$ also in $D_3,D_4$.
* **Steps three through six.** Take $2D_4$ in step three, keep the forced full and empty allowances for four, use the same single-border rows as before, and include the designated price on the two proper marks for four as an alternative. Steps three, four and six use their [grouped inner prices](Layers.md). Retain the earlier simultaneous estimate as an alternative at six.
* **Steps seven and eight.** Take the better of the simultaneous prices and the [subset estimates](Subsets.md).
* **Other and step sixteen.** For each step 9 through 31 take the smaller of its entire signed subset estimate and its ordered estimate from the larger comparison. The alternative using the two successive excesses is retained for 9, 10 and 11. The earlier simultaneous estimate is also available at 9, 10, 11 and 14. Add the steps apart from sixteen into `other` and record sixteen separately.
* **Steps from 32.** Use the [larger-step comparison](Subsets.md) at the right endpoint.

At the end of each cell divide the costs by a lower bound for $\Phi(K/8)$. Take maxima by parity, both on the individual columns and on the **sum in one cell**. Round each maximum upwards to millionths. The last column is the left endpoint where the unrounded upper estimate for the total was largest.
