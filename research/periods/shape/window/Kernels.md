# Bounds on short signed sums

Use $G_f(z)=f(z)-f(z-1)-f(z-12)+f(z-13)$. Define $K_d=G_f$ for $f(z)=\mathbf1_{z\in d\mathbb Z_{>0}}$. Thus a progression with lengths $c+dy$, $y\ge1$, contributes $K_d(k-c)$. For $d\mid12$ there is a cancellation leaving positive unit masses at $d,2d,\ldots,12$ and negative unit masses at their successors. In particular $K_2(z)=(-1)^z\mathbf1_{2\le z\le13}$.

A **loss bound** on a function is an upper bound on its negative. It need not bound its absolute value. All standalone costs below are nonnegative. The implementation is in [Kernels.hpp](Kernels.hpp), with the [counting prices](Counts.md) from [Prices.hpp](Prices.hpp).

## 1. Summing a periodic pattern over one more excess

Let $J$ be a sum of unit pulses, each with sign, beginning at specified integer offsets and repeating to the right with a common spacing $d$. The last offset is $b$. Thus $J(z)=0$ for $z<0$, and $J$ is periodic for $z\ge b$. We use pairs $A,B$ of nonnegative integers for which
$$-\sum_{y\ge1}J(z-wy)\le A+B\frac{(z)_+}{\operatorname{lcm}(d,w)}.\tag{1}$$
Put $l=\operatorname{lcm}(d,w)$.

* At $w<b$ compute the sum $S(z)$ on the left before negation by $S(z)=S(z-w)+J(z-w)$ through $b+2l$. Use the maximum of $0,-S(z)$ for $A$ and the maximum of $0,S(z-l)-S(z)$ for $b+l\le z\le b+2l$ for $B$. Adding $l$ to the argument once past $b$ adds a full cycle of the periodic part. The number of extra cycles is at most $z/l$.
* At $w\ge b$ start at the smallest nonnegative residual $r<w$. The sum, when nonempty, starts with $J(r)$ and continues with $J(r+jw)$ for consecutive $j$ from one onwards. The latter terms are periodic in $j$, with period $d/\gcd(d,w)$. Use the maximum loss through the first cycle including the initial term for $A$, and the maximum loss on the cycle alone for $B$, always allowing zero. Residuals through $b+d-1$ suffice, even if that includes extra cases. The answer here only uses $w\bmod d$ once $w\ge b$.

This is the function called `summed`. Only integer arithmetic is used. When the argument is $z=k-cm-\sum t_i u_i$ with ordered positive prefixes, summing the price over them and the list costs
$$A M(c,t,0)+(B/l) M(c,t,1).$$
For negative $z$ the left side is zero, which permits restricting the first term to $z\ge0$.

A related special case in `loss` concerns $J=K_d$ with $d\le12$ and $g=\gcd(d,w)$ dividing 12. Its periodic cycle over a step $w$ has zero sum, because the opposite pulses twelve apart are in the same residue class modulo $g$. Hence $B=0$. The code computes the count of positive solutions to $dx+wy=z$ by a recurrence in step $d$, then takes $G$ of this count. Through $2l+32$ is sufficient by the same cycle argument.

If $g$ does not divide 12, a negative evaluation at $z-1$ or $z-12$ has at most $1+(z)_+/l$ positive solutions, by the spacing in $x$. These two evaluations can both occur only if $g\mid11$. In the cases here this means $g=11$.

## 2. A single marked border

The following six functions include the effect of two positive excesses in the first five rows, one in the last. Put $U_{w,d}(z)=\sum_{y\ge1}K_d(z-wy)$. The columns $c,r$ specify that the argument is $k-cm+rv$.

| Index | Function $J$ | $c$ | $r$ | Pulse spacing |
|---|---|---:|---:|---:|
| 0 | $U_{8,2}$ | 12 | 1 | 8 |
| 1 | $U_{7,2}$ | 14 | 4 | 7 |
| 2 | $U_{6,3}$ | 12 | 2 | 6 |
| 3 | $U_{6,4}$ | 12 | 1 | 6 |
| 4 | $U_{7,4}$ | 14 | 2 | 7 |
| 5 | $K_5$ | 10 | 4 | 5 |

Define
$$L_C(n)=\max\left(0,\sup_{z\le Cn}\left(-\sum_{L,v\in B_L}J(z-Cm+rv)\right)\right),\quad C=c\,2^p.$$
Use integer $z$. The desired price is $L_c(\lceil N/c\rceil)$. At a given depth $p$ and grid point $n$ set $M=\lfloor Cn/(C-r)\rfloor$. Only lengths through $M$ matter. One bound throughout is the peak loss of $J$ times the number of marks through $M$.

### Direct values

For $M\le4096$ use the [single-mark recurrence](../../compact/README.md). Form a histogram at $Cm-rv$ with the multiplicity of that mark, sum along the pulse spacing, apply the signed offsets, and retain the largest loss through $Cn$. This includes all arguments below the endpoint. The finite computation may be reused for all higher $C$ once $C>4096r+64$ and the pulse spacing divides $C$. Indeed the offsets from different lengths are then separated. More explicitly, the support of the first pulse occurrences for length $m$ is in $[Cm-rm,Cm+b]$. Between successive such intervals there is a whole period of the running sum. Increasing $C$ by a multiple of the pulse spacing only inserts extra complete periods in those gaps and translates each interval by a multiple of the period. The cutoff $Cn$ stays in the same position relative to the $n$-th interval, and no later interval enters it. Here $b+d<64$ for every row.

### Removing a free gap

Write $m=2a+y$, $y\ge1$. On a proper border we inherit $J(z-Cy-2Ca+rv)$. As in [the displacement argument](Movement.md), the loss is at most
$$\mathcal U L_{2C}(n)=\sum_{j=1}^n L_{2C}(\lfloor j/2\rfloor).$$
For the full border apply (1) with $w=C-r$. Its drift $B$ is checked to be zero at every depth. Thus this costs $A\,T(M/2)$. Allow one peak for the empty list.

### Forced lists

For the forced part use the raw peak times the number of forced marks. Also, for $p\le7$, expand the inner steps two through six as in [the prefix estimates](Counts.md). Apply them to the expressions $(C-r)m$ for the full border and $(C-r)m+r u$ for a positive prefix $u=m-v$. Each form has its own spacing $w$. Use (1) with the residual argument through $Cn$, respecting multiplicities. At inner steps seven and higher use the peak times $R(M,7,0)+R(M,7,1)$.

Combine the forced, free and empty parts and take the minimum with the all-list estimate. Depth 34 can stop at the all-list estimate. At each depth take running maxima in $n$, using the nondecreasing upper sum on grid cells for $\mathcal U$. The tables need only lengths through $2^{36-p}$ at depth $p$, or 1,024 if larger, with the further restriction $M\le2^{36}$. All child lookups are covered because the argument is at most half the current length before rounding up to the grid.

## 3. Independent marks at steps seven and eight

For step seven use $(\alpha_i)=(2,4)$, for step eight $(1,2,4)$. These choices follow from the complete [profile list](forms.py), including every equality of positions. The marks $v_i$ are now independent and the expression is
$$K_d\left(z-Cm+\sum_i\alpha_i v_i\right),\qquad C=2d\cdot2^p.$$
At $p=0$ price the **empty and free** lists only. The forced part at that depth is covered separately in the [final comparison](Difference.md). At all higher depths price all lists. Take the same supremum over $z\le Cn$. The loss on a single assignment is at most one, since the two negative evaluations are eleven apart. The raw bound is the sum of $H^s$ through $M=\lfloor Cn/(C-d+1)\rfloor$, where $s$ is the number of marks.

On free lists use $\mathcal U$ when every mark is proper. Otherwise let $j$ be the sum of the coefficients on full marks. It specifies the subset uniquely, of size $\operatorname{popcount}(j)$. After removing the free gap, use (1) for $K_d$ with $w=C-j$. The program checks $B=0$. The old length $a$ satisfies
$$(2C-j-d+1)a\le Cn,$$
since the remaining coefficients sum to $d-1-j$. Charge $A$ times the cumulative sum of $H^{s-\operatorname{popcount}(j)}$ through that cutoff.

Allow one for the empty list. On the forced lists when required take the raw forced count of assignments. At depths one through seven also convert each mark into its complementary prefix, combine equal positive positions and discard zero positions. This gives precisely the profiles for step $d$, with leading coefficient $C+1-d$ replacing $d+1$. Use the forced prefix price from [Section 3](Counts.md). The same depth limit and running maxima as in Section 2 apply.
