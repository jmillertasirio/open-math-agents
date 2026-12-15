# More precise single-border and displacement prices

We continue the [single-border](../bridge/Kernels.md) and [displacement](../bridge/Shift.md) calculations. The two main changes are to sum known terms with their signs and to isolate the alternating sum of the full marks. All bounds are through their specified cutoff.

## 1. Single-border kernels

[Cells.cpp](Cells.cpp) uses the same six kernels, in the same order, as the larger comparison. The common code is [Single.hpp](../bridge/Single.hpp). Write $J$ for the kernel, $d$ for its period and $r$ for the single weight. As there, work at $C=2^p C_0$ and arguments $z\le Cn$. The maximum normalized endpoint for this calculation is the first grid point at least $\lceil262144/C\rceil$.

When $\lfloor Cn/(C-r)\rfloor\le4096$ use the direct answer. At depth four that suffices. Otherwise use the following estimates.

* The free contribution with the mark proper is summed from the next depth, as before. The full free mark has coefficient $w=C-r$ on the excess, with residual shift $2(C-r)m$. It can be included with the ordered expansion on forced lists through step eight. Retain the allowance for the empty list, the separate allowance for the additional kernel in row 5, and the old upper bound on the steps from nine.
* Group the selected ordered terms by coefficient $w$ of the excess. A term with argument $z-a m-\sum b_i u_i-wy$ and $y\ge1$ is handled by summing with both strides $w,d$ and the finite starting pulses of $-J$. The exact contributions are added with signs **before** taking the two parity maxima in a grid cell. Keep the $w=2C$ terms together and separate from the other coefficients for the alternative estimate in row 5.
* With at most one positive prefix use the exact shifted counts through $m=4096$. With two prefixes and $w=tC$ for $t=2,3$ there are exactly the two assignments to distinct proper borders $u,v<m$, at shift
  $$C(2tm-(t-1)u)-rv.$$
  Indeed the two prefix coefficients are $r,(t-1)C$ in either order, from residual leading coefficient $(t+1)C-r$. Check this against the generated rows. For $m\le1024$ project the joint counts to the pair of coordinates $2tm-(t-1)u,v$, retaining both orders.
* A row extending outside its exact base also incurs its raw marked bound with the short-sum constants $A,B$ at stride $w$. If all the possibly incomplete rows of this group incur that bound at this endpoint, subtract the contribution **to the raw bound** of their known entries. With $D_j$ those entries at shift $j$, the subtrahend is
  $$\sum_{j\le Cn}D_j\left(A+\frac{B(Cn-j)}{\operatorname{lcm}(w,d)}\right).$$
  This quantity uses signed 128-bit integers up to the final division, and is rounded down. All other profiles keep their raw price.

For row 5 one can instead pay for the $w=2C$ terms together with the additional unmarked kernel at internal step two using the earlier paired estimate. Pay for the other unmarked forced terms by the cumulative count at steps from three. The program takes a minimum on the **same** terms and returns to cumulative maxima over cells. [Compare.cpp](Compare.cpp) also keeps the earlier price if better.

## 2. Alternating sum on all full marks

Write $\epsilon_m=(-1)^m$, $T(s)=\sum_{j=0}^{\lfloor s\rfloor} A(j)$, with zero for $s<0$. Use
$$E_q(t)=\sum_{L,v\in B_L}\epsilon_v\mathbf1_{m-v/q\le t<m},\qquad W_q(n)=\sup_{t\le n}|E_q(t)|.$$
At $0\le t\le n$ the full marks from **all** nonempty lists contribute
$$\sum_{x<m\le y}\epsilon_m A(m),\qquad x=\lfloor t\rfloor,\quad y=\lfloor qt/(q-1)\rfloor\le M=\lfloor qn/(q-1)\rfloor.$$

For $s\ge0$, let $S_d(s)=\sum_{m=1}^s\epsilon_m T_d(m)$. Then
$$S_1(s)=-\mathbf1_{s\text{ odd}}T(\lfloor s/2\rfloor),\qquad
S_2(s)=\sum_{i=1}^{\lfloor s/2\rfloor}\left(C_+((s-2i)/4)+E_4((s-2i)/4)\right).$$
For the first identity sum $\epsilon_m$ over $2b+1\le m\le s$ for a fixed older list of length $b$. The second follows from $m=4b+2i-v$ and $\epsilon_m=\epsilon_v$.

To difference $S_2$ between $y$ and $x$, move $x$ to $x'=x+1$ if the parities differ and use $x'=x$ otherwise. The cost of the move is at most one fixed equation on forced lists through $M$, expanding steps two through any of three to seven. The remaining common terms cancel. At $j=\lfloor x'/2\rfloor,\ldots,\lfloor y/2\rfloor-1$ the surviving arguments are $(2j+(y\bmod2))/4$. Here $0\le C_+\le T$, by [the sign bounds](../bridge/Charges.md), and
$$\sum_j T(\lfloor j/2\rfloor)
=\sum_j T_1(j+1)
\le T(\lfloor y/2\rfloor)-T(\lfloor x'/2\rfloor).$$
Consequently these positive terms plus $S_1(y)-S_1(x)$ together lie between $-T(\lfloor y/2\rfloor)$ and $T(\lfloor y/2\rfloor)$. The $E_4$ terms cost at most
$$\sum_{i=1}^{\lfloor M/2\rfloor} W_4(\lceil i/2\rceil),$$
evaluated by right sums. In particular the ceiling allows the odd parity of $y$.

At step three the signs alternate in the positive excess. The difference on an interval therefore costs only $F_0(M,3)$. At steps from four use $R_0(M,4)$ or take an ordered expansion through any of four to ten. Every odd step in that expansion costs the marked estimate of order zero, by the same alternation. At even step $d$ use the order-one estimate divided by $d$. For the remaining steps use the cumulative $R_0$ bound with the corresponding threshold.

## 3. Proper displacements

[Motion.cpp](Motion.cpp) takes the smaller of the earlier estimate and a second one for $q=8,16,32,64$ when $n\ge3600$ and $qn\le262144$. Both use the same cumulative sum for the free part with a proper mark. For the second estimate combine Section 2 with the following terms.

* At steps two and three a border from the older list gives
  $$j=2db+d y-(d-1)u,\qquad j-v/q\le t<j,\qquad u,v\in B_L,\quad y\ge1.$$
  Use the [old-mark estimate](../bridge/Shift.md) at $a=2d$, normalized cutoff $\lceil n/(2d)\rceil$. For step three the generalization in [Displacement.hpp](../bridge/Displacement.hpp) uses stride $3$ on the excess and coefficient $2$ on $u$. In detail replace $a b+2y-eu$ by $a b+d y-e(d-1)u$. The width multiplier on $V$ is $1/(dq)$, and replace $e$ in the cutoff denominators by $e(d-1)$. For the full $u=b$ on free lists recurse with $a-(d-1)$, omitting $u$. For $u$ proper on a free list use $u\le b/2$. The forced pair bound substitutes $(d-1)u$ in the same rank restrictions. Neither the exact two-stride peak table nor the odd-$a$ shortcut is used at step three.
* At each expanded step $d$ write $l$ for the coefficient of the excess $y$ in the chosen border. Omit $l=d$ (full mark), and also $l=0$ for steps two and three (taken above). A displacement is the difference of two cumulative events at the lower and upper endpoints, with the same sign. Use integer coordinates scaled by $q$. Where the ordered row has at most one positive prefix, sweep these events on older lengths through $4096$. The lower endpoint has the form $z+(qd-l)y$ and the upper $h+qdy$, with $z=(q(d+1)-1-l)b+\sum b_i u_i$ from the ordered rule, and $h=q(d+1)b+\sum q c_i u_i$ before subtracting the selected border. The sign for the $y$-th event is $(-1)^{z+ly}$. Sum by the two strides, starting at $y=1$. Subtract upper events before recording the maximum to respect the open upper endpoint.
* For an uncomputed part, use the old excess multiplier times the ordered marked price. It is safe to include the known entries again **in this absolute majorant**. For a single prefix with lower coefficients $a,b_1$, if $(2a+b_1)4097>2qn$ then the omitted part has no older list with a free first gap. A positive prefix on such a list would exceed half its length. One can use the forced-only price here.
* Compare cutoffs after steps three through seven, paying the [higher step remainder](../bridge/Shift.md) for the steps left. Its absolute bound allows omitting their full marks. The earlier separate bound on the forced displacement remains available for the auxiliary half-integer sums. The same cumulative maxima are used as in that calculation.
