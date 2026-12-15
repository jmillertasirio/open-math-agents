# Comparison on the interval

Let $A(k)$ be the number of distinct period sets at length $k$, with $A(0)=1$. We use [the gap-list description](../README.md) and its decomposition $A(k)=\sum_d T_d(k)$ at positive lengths into progressions of steps $d$. In this note $T_d$ denotes the contribution of step $d$, while $T$ without a subscript is the cumulative sum of $A$. Set
$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13).$$

The proposed bound, subject to the finite estimates, is
$$G_A(k)>0\qquad (2^{18}\le k\le2^{24}).$$

Fix a cell $K\le k\le N$, with 256 equal cells for each doubling. We retain the main term and bound the losses in units of
$$\Phi(K/8),\qquad \Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}}.$$
All costs are upper bounds on the negative contributions. A fixed equation in the following argument uses [the step bounds](Steps.md) and a marked price $M(a,b,p)$ uses [the prefix calculation](../window/Counts.md). Use endpoint $N$ unless another is given. An indicated expansion range on an equation means expanding the internal steps in this range by the ordered rules and using $F_s$ for the higher steps, with the spacing multiplier at each stage. Equations of the form $\alpha m+\sum b_i u_i=t$ have positive leading coefficient $\alpha$ and nonnegative coefficients on ordered positive prefixes. For each expanded form the remaining argument for $M$ uses $p=0$.

## 1. Main term

Write $\epsilon_v=(-1)^v$ and use [the two signed counts](Charges.md)
$$C_+(x)=\sum_{m\le x}\sum_{|L|=m}\sum_{v\in B_L}\epsilon_v,\qquad C_-(x)=T(x)-C_+(x).$$
For $0\le i\le2$ put $Y_i=k-6-4i$. Throughout each doubling take $c_\eta$ to be the smallest entry in the corresponding column of [charges.tsv](charges.tsv), divided by a million, over the rows meeting the integer range of $\lfloor Y_i/8\rfloor$. Thus
$$C_\eta(Y_i/8)\ge c_\eta\Phi(\lfloor Y_i/8\rfloor+2).$$
We also use $0\le C_+\le T$ at all smaller arguments, from the same computation and its [base table](../../compact/charge.tsv).

The first step gives zero for even $k$. For odd $k$ it gives $A(a)-A(a-6)$ with $a=(k-1)/2$. The step-one contribution inside this is three $A$ counts at $\lfloor(k-3-4i)/4\rfloor$. Their free parts give $\sum_i T(Y_i/8)$. Steps two and three do not decrease over six units. Charge the step-four difference by [the odd correction](Kernels.md) with argument $a\le N/2$, taking the larger price over both parities of $a$. Charge steps at least five at $a-6$ by a fixed equation with coefficient two, expanding steps five through eleven. These two costs form the `odd` column.

For the second step the contribution is $K_2(k-4m+v)$ summed on lists and borders $v$, with the [signed kernel](Kernels.md) $K_2(z)=\epsilon_z\mathbf1_{2\le z\le13}$. For a proper border on a free list, $m=2b+y$, $y\ge1$, and $v$ is any old border of the list of length $b$. Summing over $y$ gives sign $\epsilon_k\epsilon_v$ times the number of $i=0,1,2$ with $8b-v\le Y_i$. By [the displacement definition](Shift.md) its total is
$$\epsilon_k\sum_{i=0}^2\big(C_+(Y_i/8)+E_8(Y_i/8)\big).$$
The sum with the first step therefore leaves the three $C_\eta$ terms, with $\eta=+$ for even $k$ and $-$ for odd $k$, less the stated costs and at most three displacement prices.

Since $\lfloor Y_i/8\rfloor+2\ge k/8-1$ and $\Phi'(x)=\Phi(x/2)$, the main term can be taken as $3c_\eta\Phi(k/8)$ if we include a loss of $3c_\eta\Phi(N/16)$. The code checks $3c_\eta\le10$ and uses
$$3W_8(N/8)+10\Phi(N/16)$$
in the `shift` column.

## 2. Remaining terms of step two

Use $D_c$ for an upper bound on $|A(n)-A(n-1)|$ through $1\le n\le N/c$ at $c=3,4$. The free difference is zero for even $n$ and $A((n-1)/2)$ for odd $n$. The second step of this difference gives
$$\epsilon_n\sum_{4m-v\le n-2}\epsilon_v
=\epsilon_n\big(C_+((n-2)/4)+E_4((n-2)/4)\big).$$
The free part of the inner $A$ and the $C_+$ term have opposite signs when both are present. Each is bounded in absolute value by $T(N/(4c))$, so use this common bound once. Add one for the zero-length exception, one fixed equation at $2c$ for the forced part of the inner $A$ (steps two through seven), and $W_4(\lceil N/(4c)\rceil)$. Finally add one fixed equation at $c$ for steps three and above of the original difference, expanding through step seven. The absolute value of that last difference is bounded by the larger of the two counts.

For the full mark, $K_2(k-3m)$ is supported on four consecutive values of $m$ with alternating signs. Pair them at cost $2D_3$ for the `full` column.

For a proper mark on a forced tail of internal step at least three, bound $3m+(m-v)$ by twelve equations in a twelve-integer window, expanding steps three through seven. At internal step two write
$$m=4b+2y-u,\qquad y\ge1,\quad u\in B_L,\quad |L|=b.$$
The middle border $2b+y$ gives $K_2(k-14b+4u-7y)$, hence row 1 of [the single-border calculation](Kernels.md). The old borders $v\in B_L$ give $K_2(k-16b+4u+v-8y)$, hence the `old` price for $U_{8,2}$ with weights $1,4$. An alternative for this last term uses row 0 for $u=b$. Otherwise the residual expression is $11b+4(b-u)+(b-v)$, where the first indicated prefix is positive. The other can be zero, equal or on either side. At most two values of $y$ fit, giving twice the sum of $M(11,t,0)$ over $t=(4),(5),(1,4),(4,1)$. Use the smaller of the two estimates for the old borders. All three contributions here are included in `proper`.

## 3. Steps three through eight

The step profiles from [generate.py](generate.py) give terms
$$K_d(k-(d+1)m-\textstyle\sum b_i u_i),$$
where $u_i$ are increasing positive prefixes. For steps $3,4,5,7,8$ these also have the form $K_d(k-2dm+\sum a_i v_i)$ with independent borders of weights $(2),(1,2),(4),(2,4),(1,2,4)$ respectively.

* **Three.** A full mark gives $K_3(k-4m)$. Each class modulo four has one positive mass among $3,6,9,12$ and one negative mass among their successors. The two lengths differ by at most two, giving cost $2D_4$. On free lists a proper mark gives $K_3(k-12b+2v-6y)$, hence row 2 of the single-border calculation. For proper marks on forced lists bound $4m+2(m-v)$ by four negative equations in a twelve-integer window, expanding steps two through six.
* **Four, both full.** This gives $K_4(k-5m)$, with negatives at $5,9,13$, distinct modulo five. Use one empty allowance plus a fixed equation at five on forced lists, expanding steps two through seven. For free lists the contribution is $U_{5,4}(k-10b)$ summed on the older lists. This term is included with step five below.
* **Four, other terms.** For each profile containing a positive prefix on forced lists use three negative equations in a twelve-integer window, expanding steps two through six. For free lists with exactly one full mark use $K_4(k-12b+v-6y)$ or $K_4(k-14b+2v-7y)$, giving rows 3 and 4. With both marks proper take the $U_{8,4}$ price with weights $1,2$. Alternatively these patterns have two positive prefixes or the single coefficient three. The coefficient of $y$ is eight, so at most two negative values fit. Expand the free tail once and use twice the residual $M$ price for each form.
* **Five.** Row 5 of the [single-border calculation](Kernels.md) combines the entire step with the part set aside above.
* **Six.** Use the [multiple-border price](Kernels.md) or two negative equations per ordered pattern in a twelve-integer window, expanding steps one through five. A possible empty term vanishes because $6\mid12$ and $k>13$.
* **Seven and eight.** Use the multiple-border prices, strengthened by the [subset estimates](Envelope.md) where available.

## 4. Remaining steps

For $9\le d\le31$ use $M(d+1,b,0)$ for each ordered profile, doubled only for eleven. The two negative pulses of $K_d$ can occur together only if $d\mid11$. At step twelve use instead one negative equation for each profile, expanding steps one through five. Again the empty term vanishes. Here are additional estimates used by taking minima.

* At steps 9, 10 and 11 expand the internal steps through five. For each expanded form the two excesses have coefficients $d,w$. Use [the two-variable bound](../window/Kernels.md) with the residual $M$ price of order zero, and when $\gcd(d,w)\nmid12$ also the price of order one divided by $\operatorname{lcm}(d,w)$. For unexpanded steps charge the cumulative count $R_{|b|}(\lfloor N/(d+1)\rfloor,6)$ plus one empty allowance, doubling both only at eleven.
* At steps 9, 10, 11 and 14 take also the multiple-border price.
* At step 16 remove the distinguished family with weights $1,2,4,8$ from the ordered profiles. Its contributions are exactly one copy of each tuple of pairwise bit-disjoint positive coefficients below 16, including the empty tuple. Each bit omitted selects a zero prefix. The generator and comparison check these multiplicities. Use the subset price on this family and the original estimate for the remaining copies.

Together all steps $d\ge32$ cost at most $F_0(N,32)$. For fixed instructions and tail at most one free gap can satisfy either of the two negative equations, eleven apart. For $N\le 2^{19}$ take also [the congruence estimate](Steps.md) for steps at least 33 with a separate price at step 32. At 32 the [independent expansion](../spectrum/README.md) has one family with five marks and positive coefficient one. Use the subset estimate there. For all others expand back into ordered profiles with absolute multiplicities, using $M(33,b,0)$. Even for a negative coefficient the two relevant pulses, now thirteen apart, cannot coincide modulo 32.

## 5. Comparison

[Compare.cpp](Compare.cpp) records the maxima of the individual columns and, separately, the maximum of the sum in each doubling. The [table](costs.tsv) gives ceilings in millionths and the left endpoint of a cell attaining the largest computed total. The largest losses are $6.619423$ on the even side and $7.230486$ on the odd side. On $2^{18}\le k\le2^{19}$ the corresponding lower coefficients $3c_\eta$ are $6.777729$ and $9.529749$. On the later doublings the even loss is at most $4.334289$ and the odd loss at most $4.679675$, against lower bounds $6.711564$ and $9.506568$. Thus the comparison gives strictly positive $G_A$ throughout the interval, subject to the estimates above. [verify.py](verify.py) checks the comparison using the actual rows intersected for each doubling.
