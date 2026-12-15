# A second expansion on signed cells

Use $A,T,T_d,C_\pm,\Phi$ and the terms of the [larger comparison](../bridge/Difference.md). A border $v$ of a list $L$ of length $m$ corresponds to the prefix $m-v$. We include both endpoints, and write $B_L$ for all the borders and $H=|B_L|$. We need upper bounds on negative contributions. The kernels are
$$ f_d(z)=\mathbf1_{z\in d\mathbb Z_{>0}},\qquad
K_d(z)=f_d(z)-f_d(z-1)-f_d(z-12)+f_d(z-13),\qquad
U_{w,d}(z)=\sum_{y\ge1}K_d(z-wy). $$

## 1. Which terms are combined

[plans.py](plans.py) produces the following rows. Each row uses independent border marks with positive weights $a_1,\ldots,a_s$, $1\le s\le3$, $r=\sum a_i$. Allow repetitions. The relevant sum through argument $z$ is
$$\sum_L\ \sum_{v_i\in B_L} J(z-Cm+\sum_i a_i v_i),\qquad C=2w.$$
If the integer coefficient of a row is negative, negate the kernel $J$ and multiply the resulting price by the absolute coefficient. Take the maximum over **both** parities if the argument parity is unknown.

* `Delta` prices $T_d(t)-T_d(t-1)$ and its negative, for $3\le d\le8$, with $w=d$ and $J=f_d(z)-f_d(z-1)$. The [independent expansion](../spectrum/README.md) gives the rows. For each sign and parity add the prices and $F_0(\lfloor N/c\rfloor,9)$ for the tail. The tail costs only one equation, on the member of the difference having the adverse sign. Take the maximum, or use the original single-equation bound for **all** steps from three. In the bound on $D_c$ for $c=3,4$ evaluate this price at $\lceil N/c\rceil$.
* `Odd` uses $w=d=4$, weights $1,2$ and $J=f_4(z)-f_4(z-6)$, for the odd correction at argument $(k-1)/2$. Use the better of this and the earlier estimate per parity of the argument.
* `Designated` prices the old term of step two and the free proper term of step four. In both use $w=8$ and $J=U_{8,d}$. The weights are $(1,4)$ for $d=2$ and $(1,2)$ for $d=4$. See Section 3.
* `Inner` regroups terms of steps $d=2,3,4,6$ at a second expansion. The kernel is $U_{w,d}$. See Section 2.
* `Free` is for the [subset estimate](Subsets.md). For a free extension $m=2b+y$, $y\ge1$, put a nonempty subset of the marks on the full border. If their weights sum to $l$, the argument changes from $z-C_0m+\sum_i a_i v_i$ to $z-(C_0-l)(2b+y)+\sum_{\rm old}a_i v_i$. Thus $w=C_0-l$, $J=U_{w,d}$, using only the surviving weights. The program identifies every such price by the step, doubling depth, coefficient $w$ and actual tuple of remaining weights. It applies these replacements only to the positive kernel $K_d$.

## 2. Regrouping at an inner step

Let $a=d+1$. Start with all ordered terms of the outer step, excluding the empty tuple except at step six. Expand the list once at its own step $e$. The resulting equation has the form
$$(a+w)b+w y+\sum_j t_j u_j,$$
where $b$ is the new tail length, $y\ge1$ is the second free excess, $w$ is its coefficient and the $u_j$ are distinct increasing positive prefixes of the tail. These are the ordered rules of [forms.py](../window/forms.py). Group by the entire triple $(d,e,w)$.

Replace the group only if the generator supplies an exact signed decomposition with independent weights adding to $w-a$. In fact
$$(a+w)b+\sum_i a_i (b-v_i)=2wb-\sum_i a_i v_i.$$
To verify the decomposition expand each candidate tuple back into all possible ranks of its prefixes. Omit zeros, merge equal positive prefixes and multiply by the signed coefficient. Compare **every** ordered multiplicity with the full group of rules, including the empty prefix pattern. The positive excess sum gives $U_{w,d}$. Only supported tuples of at most three independent marks are used. For every replaced group compare the sum of the resulting prices with the sum of the original prices. This procedure never takes a signed difference of two upper bounds.

The original prices use the following parameters, with the same 12-integer window as before.

| Outer step | Expanded inner steps | Equation allowance $b_d$ |
|---:|---:|---:|
| 2 | 3 to 7 | 12 |
| 3 | 2 to 6 | 4 |
| 4 | 2 to 6 | 3 |
| 6 | 1 to 5 | 2 |

For each expanded row pay $\min(b_d,\lceil12/w\rceil)$ times its ordered marked estimate, with the row multiplicity. For inner steps beyond the table use the analogous estimate with step at least $D$, the first step omitted. The optional rank refinement is described in [Comparison](Comparison.md).

## 3. Cell prices

[Layers.cpp](Layers.cpp) uses the [signed procedure](../bridge/Kernels.md) with the following changes. Compute an upper bound separately on each parity in
$$C(n-1)<z\le Cn.$$
Values inside this calculation can be negative. When a prefix bound is needed, take a running maximum including zero.

* For one, two or three marks the available exact base $B$ is respectively 4096, 1344 or 672. For $\lfloor Cn/(C-r)\rfloor\le B$ take the largest actual loss in the cell by convolving the histogram at $Cm-\sum_i a_iv_i$ with $-J$. This includes the empty list.
* At larger arguments use the raw bound, or allow the empty list and expand free and forced lists. The free terms with all marks proper induce the child calculation with $2C$. For each positive excess $y<n$ its argument is $z-Cy$, in child cell $\lceil(n-y)/2\rceil$ and of the same parity. Thus take the **sum of the individual child cell bounds**, equivalently add the bound at $\lfloor n/2\rfloor$ when increasing $n$ by one, with cell zero assigned zero. This does not require monotonicity. For the other free contributions use the short-sum bound at $C-l$ as before.
* On forced lists the alternatives are the raw estimate with the one-coordinate rank integral, and expansion through any of the available inner steps beginning at two, with the same rank estimate for the remaining steps. All ordered terms use the [marked estimate](../bridge/Marked.hpp). Rounding the cutoff up to the next pair of grid cells is only used for these nonnegative estimates. At maximum depth six the raw or exact bound suffices.
* For `Designated` take the last mark full on **all** lists first. This removes its weight from $C$, leaves the other weight one and includes the empty list. Take the maximum for all cells at the smaller coefficient that intersect the original cell. At the initial coefficient for step two the first single-border calculation gives another price for this term. Restrict the subsequent expansion to a proper last mark. When passing all proper marks to a child they can again include any full marks on the older list.
* When $12$ is divisible by $\gcd(w,d)$, $U_{w,d}$ is ultimately periodic. This follows by summing the differences over one cycle of the stride, whose total is zero. Use a period $w$ for $d\mid12$, and $\operatorname{lcm}(w,d)$ otherwise. For $12$ not divisible by the gcd, first compute cell bounds on $K_d$. Sum them on the progression of argument shifts $wy$, respecting parity. Write $z=u+wm$ with $1\le u\le w$. The shifted arguments are $u+wj$, $0\le j<m$, in cells $\lceil(j+1)/2\rceil$. The parity of $u$ is that of $z-wm$. The two partial sums in `price` are indexed by this parity with an offset of $w$.
* In any short sum, a stride at least the last starting offset plus the period can be reduced to another such stride of the same residue when computing the two integer constants. At most the first term of the progression precedes periodicity. Its possible starting values run over the whole initial segment and a full period. Always keep the **original** stride in the denominator.

## 4. A discount for two old marks

In the forced expansion of a designated or odd row, take step two with both marks old. Write its length as $4b+2y-u$. Here $u$ is a border of the tail of length $b$. Let $v,t$ be the two old borders of weights $1,\lambda$ with $\lambda=2$ or $4$. This gives an argument shift
$$C(4b-u)-(v+\lambda t)+2Cy.$$

[Axis.cpp](Axis.cpp) records exact counts in the two coordinates $4b-u$ and $v+\lambda t$. Use $b\le768$ and for the three marks sorted as $a_1\ge a_2\ge a_3$ impose $8b-4a_1-2a_2-a_3\le4096$. This is a sufficient [marked row budget](../../compact/README.md). Repetitions and zero marks are redundant, and can only reduce the required budget. Count every distinct permutation. The partial table is intentional.

Let $x=C(4b-u)-(v+\lambda t)$ and $M_x$ be this known subcount. At right endpoint $Z=Cn$ each nonnegative upper estimate that expands step two includes at least the actual raw price on this subcount,
$$\sum_{x\le Z}M_x\left(A+B(Z-x)/\operatorname{lcm}(2C,d_J)\right).$$
Here $A,B$ are the short-sum constants for $J$ at stride $2C$ and $d_J$ is its period. Replace **only this subcount** by the largest actual loss from it over the cell, using the convolution with the additional positive excess. Subtract the difference rounded down. This remains valid when the raw bound was evaluated at a larger endpoint, since the underlying raw sums are nondecreasing. The other alternative, with no expansion, is left unchanged.
