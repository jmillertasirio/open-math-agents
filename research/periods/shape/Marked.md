# Repeating the expansion and bounding its remainder

The [signed formula](Projection.md) counts binary period sets by choosing independent prefixes on a shorter list. This extension proves in Lean that we can apply the same method to that shorter list **with all its marks still present**. It also gives a rigorous way to stop an expansion early. All claims here hold for a finite cutoff chosen by the reader.

## The series

Fix a cutoff $b$. Use a finite set of labels and nonnegative integer weights $w_i$, with total $V$. Let $C=c+V$ with $c>0$. If $L$ is a legal list, let $m$ be its sum and $B_L$ its set of suffix lengths, including both endpoints. In [Suffixes.lean](Suffixes.lean) the function `F` is

$$
F_b(C,w)=\sum_{\substack{L\text{ legal}\\m\le b}}\,
 \sum_{v\in B_L^{\text{labels}}} X^{Cm-\sum_i w_i v_i}.
$$

The equivalent nonnegative expression for the exponent is $cm+\sum_i w_i x_i$, where $x_i=m-v_i$ is a prefix length. Multiple labels may take the same prefix. This is why any one assignment to a list of sum greater than $b$ has zero contribution through degree $b$.

Write $f_t(X)=\sum_{q=0}^{b-1}X^{t(q+1)}$. Theorem [`recurrence`](Recurrence.lean) gives the identity through degree $b$

$$
F_b(C,w)=1+\sum_{d=1}^b\ \sum_{s,U,j,J}
 (-1)^{|J|}\,f_t(X)F_b(2t,w').
$$

The following data specify a term, without reference to the old list.

* Choose a template $s$ of step $d$. Its front describes the gaps before the free gap $P$. Let $\alpha_k$ be the weight of reach $k$. A particular front prefix of $j$ gaps has length $p_j P+\sum_k\gamma_{jk}x_k$ by [`part_formula`](Prefixes.lean). The $x_k$ are choices on the old list. The identities $\sum_k\alpha_k=d-1$ and $\sum_k\gamma_{jk}=p_j$ include the case of no reaches.
* Choose a set $U$ of the incoming labels. For each $i\in U$ choose an index $j_i$ from zero through the height of the front. These prefixes end before the free gap. Every other label keeps its weight and chooses a prefix of the old list, after passing the free gap.
* Put $g=c+\sum_{i\notin U}w_i$. The new geometric step and uncontracted weights are
$$
t=gd+\sum_{i\in U}w_i p_{j_i},\qquad
\beta_k=g\alpha_k+\sum_{i\in U}w_i\gamma_{j_i k}.
$$
* Choose $J$ among the links of the template. Add the $\beta_k$ on each connected component, including isolated vertices. Append these component sums to the weights kept outside $U$ to get $w'$.

If the old list has length $m_0$ and $P=m_0+y$ with $y>0$, the exponent is $ty+(c+t)m_0$ plus the weighted sum of the new prefix choices. Indeed $\sum_k\beta_k=t-g$. The new weights sum to $t-c$, so the new multiplier is $2t$ and the new cost $c+t$ is strictly greater than the new total weight. Theorem [`child_positive`](Children.lean) preserves strict positivity of the weights whenever it held on input.

[Contributions.lean](Contributions.lean) sums these terms and [Catalogue.lean](Catalogue.lean) proves that the truncated domain covers each required nonempty list exactly once. [Expansion.lean](Expansion.lean) collects the factors and justifies the cutoff. With $C=1$ and no marks, [`period_sets` and `layer_counts`](Recurrence.lean) identify the coefficients with the original counts and with each separate step of the progression decomposition.

## What can be discarded

Take an integer polynomial multiplier $p$. It can encode a signed multiplicity, several geometric sums and the two difference factors. [`cutoff`](Residual.lean) keeps the empty term and all layers with $d<r$. For each $n\le b$ the exact error is the coefficient after multiplying by $p$ of the marked sum over **nonempty** lists with step at least $r$. Call these lists $A$.

Let $u_i$ be nonnegative integers satisfying

$$
-[X^j]p\le\sum_{i=0}^j u_i\quad (0\le j\le b).
$$

For $m\le b$, write $D_A(m)$ for the number of labelled assignments to lists in $A$ of exponent at most $m$. By [`lower`](Costs.lean), subtracting

$$
\sum_{i=0}^b u_i D_A(b-i)
$$

from the retained coefficient gives a lower bound at **every** $n\le b$. Any upper bounds for these cumulative counts can be used instead. [`adverse`](Costs.lean) also handles omitting a whole marked sum, including its empty term.

Suppose $r>0$ and every negative coefficient of $p$ through degree $b$ lies in $[a,a+J]$. In [`early_lower`](Early.lean) we may restrict $A$ to the first

$$
1+\left\lfloor J/(cr)\right\rfloor
$$

offsets on each progression. With the prefix ranks held fixed, the exponent increases by at least $cr$ each time the free gap increases by one. All adverse offsets therefore lie within that many consecutive positions. They may start late. Translate them to start at zero, preserving their spacings. The charges can only increase and the translated positions are still distinct. [Offsets.lean](Offsets.lean) proves this inequality, and [Motion.lean](Motion.lean) justifies fixing the ranks.

## Verification and scope

Use the [replay command](README.md#reproduction). The recurrences and error bounds above require no numerical input. [The rank bound](Ranks.md) reduces the assignment counts to binomial sums over lists, with a separate option for progression starts. To apply the bounds one must still check the price increments, the support of the negative coefficients and the upper counts at the required arguments. These theorems do not certify the floating point calculations or the sign of the final difference.
