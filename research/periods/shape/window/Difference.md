# Comparing the four counts

We prove the following bound subject to the [finite calculations](README.md).

$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0\qquad(2^{24}\le k\le 2^{36}).$$

Use $A(0)=1$ and the [progression decomposition](../README.md) $A(n)=\sum_d T_d(n)$ at positive lengths, with $T_d$ counting progressions of step $d$. All costs are upper bounds on losses. A cell has lower and upper endpoints $K,N$, and $K\le k\le N$. We will divide losses by $\Phi(K/8)$. The goal is to compare them to a positive multiple of $\Phi(k/8)$.

[Window.cpp](Window.cpp) assembles the costs. Refer to [the counting bounds](Counts.md) for $M,R,R^=$, to [the cutoff calculation](Movement.md) for $E_q,W_q$, and to [the kernel estimates](Kernels.md) for $K_d$ and the six indexed functions, here called $J_0,\ldots,J_5$. Every use of $M$ below is at endpoint $N$ unless otherwise specified.

## 1. Main term

Write $\epsilon_j=(-1)^j$ and
$$C_+(X)=\sum_{|L|\le X}\sum_{v\in B_L}\epsilon_v,\qquad C_-=T-C_+.$$
The [finite signed induction](../discrete/Finite.md) and its [table](../discrete/bounds.tsv) give
$$C_\eta(X)\ge c_\eta\Phi(\lfloor X\rfloor+2),\qquad c_+=1.1,\quad c_-=2$$
for $\lfloor X\rfloor$ from 1,025 through $2^{33}$. We use also $0\le C_+\le T$ at all smaller arguments.

Put $Y_i=k-6-4i$ for $0\le i\le2$. For odd $k$, $G_{T_1}(k)=A(a)-A(a-6)$ where $a=(k-1)/2$. Within this difference, the step-one part is three $A$ counts at $\lfloor(k-3-4i)/4\rfloor$. Retaining just their free parts gives at least $\sum_i T(Y_i/8)$. Steps two and three do not decrease over six units. Charge steps four and higher at $a-6$, by a fixed equation with coefficient 2 and no positions, expanding steps 4 through 11. This is the odd-only cost. At even $k$, $G_{T_1}(k)=0$.

Step two has one progression per tail $L$ of length $m$ and mark $v\in B_L$, with contribution $K_2(k-4m+v)$. A proper mark on a free tail has $m=2b+y$, $y\ge1$, with $v$ any border of the old tail of length $b$. The sum over $y$ counts the first three positive choices that fit, with sign $\epsilon_k\epsilon_v$. Hence this part is exactly
$$\epsilon_k\sum_{i=0}^2\big(C_+(Y_i/8)+E_8(Y_i/8)\big).$$
After combining the steps we have $\sum_i C_\eta(Y_i/8)$ with $\eta=+$ for even $k$ and $\eta=-$ for odd $k$, less the stated costs.

Since $\lfloor Y_i/8\rfloor+2\ge k/8-1$ and $\Phi'(x)=\Phi(x/2)$, we can use $3c_\eta\Phi(k/8)$ with a further shift cost of $6\Phi(N/16)$. The motion column is this cost plus $3W_8(N/8)$.

## 2. Remaining terms of step two

**One difference.** Let $D_c$ bound $|A(n)-A(n-1)|$ for $1\le n\le N/c$, $c=3,4$. The free difference is zero for even $n$ and $A((n-1)/2)$ for odd $n$. The step-two difference is
$$\epsilon_n\sum_{4m-v\le n-2}\epsilon_v
=\epsilon_n\big(C_+((n-2)/4)+E_4((n-2)/4)\big),$$
with all marks and multiplicities. The free difference and the $C_+$ term have opposite signs whenever the former is present. Both $C_+$ and the free part of the inner $A$ are bounded by $T(N/(4c))$. Thus use this common bound once, together with

* one for the zero-length case,
* a fixed equation at $2c$ for the forced part of the inner $A$, expanding steps 2 through 7,
* $W_4(\lceil N/(4c)\rceil)$,
* one fixed equation at $c$ for steps 3 and higher of the original difference, expanding through 7. Its absolute value is at most the larger of two nonnegative counts.

**Full marks.** Here $K_2(k-3m)$ is supported on four consecutive $m$ with alternating signs. Pair them for cost $2D_3$.

**Proper marks on forced tails.** For tail steps at least three bound $3m+u$, $u=m-v>0$, in a twelve-integer window, expanding steps 3 through 7. For step two itself, write
$$m=4b+2y-u,\qquad y\ge1,\quad u\in B_L,\quad |L|=b.$$
The proper mark $2b+y$ produces $K_2(k-14b+4u-7y)$, giving $J_1$ after summing $y$. An old border $v$ produces $K_2(k-16b+4u+v-8y)$. When $u=b$ this gives $J_0$. Otherwise the residual expression is
$$11b+4(b-u)+(b-v),\quad b-u>0.$$
The second prefix can vanish, coincide with the first, or be on either side. At most two values of $y$ fit, so use twice the sum of $M(11,t,0)$ over $t=(4),(5),(1,4),(4,1)$.

## 3. Steps three to eight

For each pattern of step $d$ the outer excess contributes $K_d(k-(d+1)m-\sum t_i u_i)$. The complete pattern tables use [the profile expansion](forms.py). In particular, for the steps below other than six we can replace this by
$$K_d(k-2dm+\textstyle\sum_i\alpha_i v_i),$$
with independent borders $v_i$, allowing full, zero and repeated marks. The weights are $(2),(1,2),(4),(2,4),(1,2,4)$ for $d=3,4,5,7,8$. The generator checks these identities by sorting the complementary prefixes, discarding zero positions, and combining the weights at each positive position with all multiplicities.

**Step three.** A full mark gives $K_3(k-4m)$. Among $3,6,9,12$ there is one positive mass in each class modulo four, and the same is true of the negative masses at their successors. The two resulting lengths differ by at most two. Charge $2D_4$. On free tails a proper mark gives $K_3(k-12b+2v-6y)$, hence $J_2$. For the remaining proper marks use four negative equations in a twelve-integer window with $(4,(2))$ on forced tails, expanding steps 2 through 6.

**Step four.** Both marks full gives $K_4(k-5m)$. The negatives at $5,9,13$ are distinct modulo five. Charge one $A$ through $N/5$ by a fixed equation at 5, expanding steps 1 through 7 and allowing one empty term. For each pattern with a positive prefix on a forced tail use three negative equations in a twelve-integer window, expanding steps 2 through 6. On free tails there are two possibilities.

* Exactly one mark is full. Summing the free excess gives $J_3$ from $K_4(k-12b+v-6y)$ or $J_4$ from $K_4(k-14b+2v-7y)$.
* Both marks are proper. These are the patterns with two positive positions or the single coefficient 3. The coefficient of $y$ is eight, so at most two negatives fit. Expand the free tail once and use twice the residual $M$ price for each form.

**Step five.** The entire contribution is $J_5$ summed on the one marked border.

**Step six.** For every pattern use the two negative equations in a twelve-integer window and expand inner steps 1 through 5.

**Steps seven and eight.** Use the independent-mark calculation of [Section 3](Kernels.md) on empty and free tails. On each pattern on forced tails use the smaller of the forced prefix price (allow one extra empty term) and the two-excess estimate in Section 4 with free tails omitted.

## 4. Two excesses and the remaining steps

A pattern with tuple $t$ has residual expression $a m+\sum t_i u_i$, $a=d+1$, and contributes $K_d$ at $k$ minus this expression. The negative pulses can both occur only if $d\mid11$. For $9\le d\le12$ this gives the bound $M(a,t,0)$, doubled only at eleven.

For $7\le d\le12$ use also the following estimate, taking the smaller when applicable. On $d=7,8$ we need only forced tails here. Expand internal steps through five. Free tails have $w<2a$, since $\sum t_i\le d-1$, and forced tails have $w\ge2a$. Each form supplies two positive excesses of coefficients $d,w$. Apply the [two-variable estimate](Kernels.md) with residual cost $M(c,t',0)$ and, when $\gcd(d,w)\nmid12$, also $M(c,t',1)/\operatorname{lcm}(d,w)$. Include the multiplicity of the form and the factors in that estimate. For the unexpanded steps use $R(\lfloor N/a\rfloor,6,|t|)$, plus one empty allowance, doubling both only for $d=11$.

For $13\le d\le31$ use $M(d+1,t,0)$ directly. For all $d\ge32$ the two negative equations are only eleven apart. For fixed instructions and tail there is at most one possible free gap across both equations. Thus $R^=(N,32,0)$ applies once.

## 5. Comparison

The [output table](costs.tsv) is in millionths of $\Phi(K/8)$. The two totals are maxima of sums over the individual cells. The maxima of distinct columns need not occur on the same cell. Across the twelve levels the respective totals are at most $2.791514$ and $3.287533$. Both are below $3c_\eta$, respectively $3.3$ and $6$. The cell endpoints cover the closed interval in the claim.
