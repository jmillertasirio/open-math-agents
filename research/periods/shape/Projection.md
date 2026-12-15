# A signed formula for the exact count, proved in Lean

Let $a(k)$ count the distinct period sets of binary words of length $k$. The theorem [`signed_counts`](Series.lean) identifies $a(k)$ with a coefficient of a finite polynomial for every $k$. The formula uses the same independent prefix choices as the [calculation of individual steps](spectrum/README.md).

In [`positive_iff`](Changes.lean) the coefficient test is equivalent to Rowland’s inequality for any given index. The sign of that coefficient still requires proof. In particular these theorems do not verify the numerical estimates or the implementation of the table generator.

The [extension with marks](Marked.md) proves that the same expansion can be used again on the shorter lists, and bounds the error when keeping only some of the steps. [The rank bound](Ranks.md) estimates the number of choices on the shorter lists using the distribution of their numbers of gaps.

## An example at step six

Take a valid old gap list $L$ of sum $m$. Include the empty and full prefixes in $P_L(z)=\sum_i z^{u_i}$, where $u_i$ is the sum of the first $i$ gaps. Its contribution to progression **starts** at step six is

$$
z^{7m+6}\big(P_L(z^3)P_L(z^2)+P_L(z^4)P_L(z)-P_L(z^5)\big).
$$

The projected gaps are listed from front to back. In the two rows with a pair of choices, the two prefix indices must differ.

| Projected gaps | Weights of choices in order of creation | Signed contribution after removing the common power |
|---|---|---|
| $1,1,1,1,1$ | $5$ | $P_L(z^5)$ |
| $2,2,1$ | $3,2$ | $P_L(z^3)P_L(z^2)-P_L(z^5)$ |
| $3,1,1$ | $4,1$ | $P_L(z^4)P_L(z)-P_L(z^5)$ |

This explains the single subtraction. For the empty old list the three factors in parentheses give $1+1-1=1$. There is just one start at length six in that case.

## The general formula

Fix any cutoff $b$. For step $d$ and a valid old list $L$, start with the free gap $P=m+1$ followed by $L$. The [progression decomposition](README.md) varies $P$ one unit at a time. At each copy before $P$, either stop before $P$ or reach through $P$ and take a prefix of $L$. Project all gaps before $P$ onto their coefficients of $P$.

A template $s$ describes just these stops and reaches. Its projected gaps must be legal with sum $d-1$. Give each reach a position $i=0,\ldots,f-1$. Its choice is a prefix index $j_i$ of $L$ with weight $w_i$ in the length formula

$$
(d+1)m+d+\sum_{i=0}^{f-1}w_i u_{j_i}.
$$

A reach excludes the previous prefix index precisely when every intervening stop copies just the first gap. Call the set of these links $E(s)$. Each link is indexed by its right endpoint. For $J\subseteq E(s)$, merge the positions connected by $J$ and add the weights in each component $C$, giving $w_C$. Isolated positions are components too. Write

$$
S_d(z,L)=z^{(d+1)m+d}
 \sum_{s\in\mathrm{templates}(d)}
 \sum_{J\subseteq E(s)}(-1)^{|J|}
 \prod_C P_L(z^{w_C}).
$$

The product has $f-|J|$ factors. Their positive weights add to $d-1$, and $2^f\le d$. At step one the product is empty and equals one.

The polynomial tested at cutoff $b$ is

$$
A_b(z)=1+\sum_{d=1}^b
 \left(\sum_{q=0}^{b-1}z^{dq}\right)
 \sum_{\substack{L\text{ legal}\\\sum L\le b}}S_d(z,L).
$$

For every $0\le k\le b$ the coefficient $[z^k]A_b(z)$ equals $a(k)$. In particular for $b\ge n+13$,

$$
[z^{n+13}](1-z)(1-z^{12})A_b(z)
= (a(n+13)-a(n+12))-(a(n+1)-a(n)).
$$

No assertion is made about the higher coefficients. This is a finite version of the series identity and avoids any convergence assumptions.

## Following the proof

All the new definitions and results are in `Gaps.Script`.

1. [Script](Script.lean) encodes the two kinds of copies and decodes the resulting progression. [Lifting](Lifting.lean) proves `accepted`. The divisibility test inside the front is preserved by projection. For a prefix reaching the old list there is at most one forbidden index. A reach records its choice, a repeat preserves the exclusion and a longer stop clears it.
2. [Weights](Weights.lean) proves `birth_formula` by evaluating the front on basis vectors. [Projection](Projection.lean) proves a bijection between starts and pairs of old lists and labelled scripts using `decode_lift`.
3. [Template](Template.lean) erases the labels and recovers all the exclusions from a path on the reaches. [Labels](Labels.lean) proves the fibre sum over assignments of bounded prefix indices.
4. [Links](Links.lean) applies inclusion and exclusion. [Contraction](Contraction.lean) maps each position to the leftmost point of its component. Pulling back assignments gives exactly the labels constant along the selected links.
5. [Signed](Signed.lean) factors the resulting independent choices by distributivity in a commutative ring. [Coefficients](Coefficients.lean) specializes to polynomials and counts the starts.
6. [Series](Series.lean) sums the progressions and invokes the partition of all nonempty lists. [Changes](Changes.lean) proves the weight bounds after contraction and the coefficient test.

Use the [replay command](README.md#reproduction) from this directory. The statement file is pinned by its SHA-256 digest and the proof checks use the original definition of binary autocorrelation.
