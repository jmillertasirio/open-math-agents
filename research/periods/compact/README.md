# Computing the marked-border recurrence in blocks

The [original inequality](../README.md) asks whether

$$G(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0,\qquad k=n+13,\quad n\ge1.$$

Here $A(m)$ counts **distinct** sets of periods of length-$m$ binary words, and $A(0)=1$. The C++ calculation in this directory gives $G(k)>0$ through $k=8192$, or $n=8179$. It also tests both sufficient conditions in the [Lean reduction](../Count.lean). A [proposed proof for all lengths](../shape/Argument.md) continues beyond this calculation. The Lean certificate covers $n\le307$.

| Output | Value at the last length |
|---|---:|
| $A(8192)$ | 213,685,862,646,078,382 |
| $A(8192)-A(8191)$ | 201,820,370,423,639 |
| $G(8192)$ | 2,406,400,498,252 |
| $2G_D(8192)-A(2047)$ | 2,960,332,958,429 |
| $2G_R(8192)+A(2047)$ | 1,852,468,038,075 |

[results.tsv](results.tsv) has the same columns as the earlier [length 2048 table](../results.tsv). [starts.tsv](starts.tsv) supplies the starts in the [progression decomposition](../shape/README.md) and statistics of proper borders. Its two start columns run to 8192 and the last three columns to 4096.

A [weighted version](Weighted.md) of this recurrence also evaluates the sum of border signs through length 7,680. It gives the first and second moments through 3,840.

## Counting states

Represent a period $p$ by the border $m-p$, a length where the prefix and suffix agree. For a decreasing list $S$ of required positive proper borders, write $C(m,S)$ for the count. We may insert or remove marks at 0 or $m$ without changing it. The largest mark $b$ is zero when $S$ is empty. Write $w_d=M(\lfloor m/(2d)\rfloor)$ for the summatory Möbius function evaluated at the indicated quotient. If $m>2b$, the [recurrence](../README.md) gives

$$C(m,S)=\sum_{b\le j<m/2} C(j,S)+\sum_{1\le d\le m/2} w_d C(m,S\cup\{m-d\}).\tag{1}$$

The split $A=D+R$ puts the first sum and the $d>m/4$ terms for $S=\varnothing$ into $D$. The weights vanish on $m/6<d\le m/4$. The remaining terms form $R$. Apply the same difference as in $G$ to each part. The two tested conditions are $2G_D(k)>A(\lfloor(k-1)/4\rfloor)$ and $2G_R(k)\ge-A(\lfloor(k-1)/4\rfloor)$.

Two reductions make (1) practical.

1. **Reduce a forced period.** At length $m$, if two periods $p,q$ satisfy $p+q\le m$, replace both by their gcd. This is equivalent on each word. Subtract the smaller period repeatedly to obtain the gcd, and use multiples in the reverse direction. With a forced $p\le m/2$, consume all other marks at least $p$ this way, updating $p$ after each gcd. For the remaining marks $T$, put $x=m\bmod p$. Repeated contraction of $p$ gives
   $$C(m,\{m-p\}\cup T)=C(p+x,\{x\}\cup T).$$
   Each contraction removes one full copy and carries the next forced border. All marks in $T$ are below $p$.
2. **Canonicalize the marks.** If $a>b>c$ are consecutive marks and $a\le b+c$, then $b,c$ are borders of the common prefix and suffix of length $a$. Conversely, such borders there give precisely the corresponding borders of the word once $a$ is required. Replace $b,c$ by $a-\gcd(a-b,a-c)$. This preserves the set of admissible words. The replacement is at least $b$ and strictly below $a$.

Use rows satisfying $a>b+c$ on every triple. The function `attach` prepends $a$ to a canonical row by the second rule until the new first triple is valid. Increasing the next mark and discarding following marks preserves the canonical condition below it. The implementation does not need uniqueness among all equivalent lists.

## Exact row budget

For $S=(b_1,\ldots,b_s)$ use

$$P(m,S)=2^s m-\sum_{i=1}^s 2^{s-i}b_i.$$

This applies $u\mapsto2u-b_i$ in decreasing order of the marks. Sorting in that order minimizes the result, by an adjacent exchange. When the starting length is at least every mark, discarding any mark or increasing a mark within the allowed range cannot increase the budget. The two reductions above preserve or lower the budget. For the forced contraction, $2(p+x)-x\le m$.

Store precisely the canonical rows with $m>2b$ and $P(m,S)\le N$. If $K(S)$ is the maximum allowed length, then

$$K(\varnothing)=N,\qquad K(x::S)=\left\lfloor\frac{K(S)+x}{2}\right\rfloor.$$

For a suffix with first two marks $b,c$ (use zeros when missing), its possible new heads are the contiguous interval

$$b+c+1\le x\le\left\lfloor(K(S)-2)/3\right\rfloor.$$

Thus the row index can be computed by a single addition to the child offset of its suffix. Offset arithmetic for this index and the row storage uses unsigned 32-bit residues. The final array indices must fit in 32 bits, checked at construction. We use 128-bit packed keys with eight 16-bit positions for the short lists passed between lookups.

For the first sum in (1) the budget only decreases. For $d\le b$ the gcd consumes $b$, leaving the other marks and a forced period. For $d>b$, write $q=\lfloor m/d\rfloor$, $x=m\bmod d$, $y=d+x$. The new budget is at most $P(2d+x,S)\le P(m,S)$ by placing $x$ first before sorting. Conversely each stored state $(y,x::S)$ can be requested from $(2y-x,S)$ with $d=y-x$ and $q=2$. This parent has the same budget, the small marks are unchanged and the coefficient is one. Iterating reaches an unmarked count. Thus no unused range of lengths is required in the dense version.

## Discarding most of the table

All dependencies from an irreducible length $m$ have length strictly less than $2m/3$. For free terms this is immediate. For contraction, $3(d+x)<2(2d+x)\le2m$, also after reducing the period. Store the cells of budget at most $\lfloor2N/3\rfloor$ and evaluate them in parallel waves of lengths $[L,\lfloor3L/2\rfloor]$ starting at $L=1$. Dependencies are complete before each wave starts.

For larger budgets almost all dependencies still land in this stored part. In fact the following slightly stronger bound also permits a cutoff of $\lfloor5N/8\rfloor$. When a length is scaled down by a factor $t\le1$, retaining any common suffix $T$ scales its budget by at most $t$, since $P(u,T)$ is affine with nonpositive intercept. In the following comparisons take $S=b::T$ whenever $b>0$.

* Free terms have at most half the budget.
* For $d\le b$ put $g=\gcd(d,m-b)$. Then $m-b=\ell g$ with $\ell\ge2$, $b=ag+r$ with $a\ge1$, $0\le r<g$. After consuming $b$ the new budget is at most $P(2g+r,T)$. This is at most half of $P(2m-b,T)$ since $2m-b=(2\ell+a)g+r$. Any further gcd yields a divisor $p$ of $g$, hence $2p+(m\bmod p)\le2g+r$.
* For $d>b$ and $q\ge4$ the new length before applying the common suffix is at most $2d+x\le3m/5$.
* Suppose $d>b$ and $y\le2b$. Set $g=y-b$, so $x<g\le b$. Contract the period $g$ at $y$, writing $r=b\bmod g$. The budget is at most $P(4g+2r-x,T)$ by applying first $r$ and then $x$, with the same divisor argument if a gcd intervenes. Here $2m-b\ge3b+4g-2x\ge7g+3r-2x$. The ratio of the two arguments is at most $5/8$, since $r+2x\le3g$.
* Suppose $y>2b$. If $x$ is zero, a duplicate, or triggers a merge, the budget is at most $P(2y-\max(b,x),T)$ for $b>0$. In the merge case the first affected triple has to contain the new mark. Its two survivors dominate the two old marks componentwise, and later reductions only help. The denominator $2m-b$ is at least $4y-2x-b$. The ratio is at most $3/5$ since $y>2\max(b,x)$. When $b=0$ only $x=0$ needs this case and the ratio is at most $1/2$.

Consequently the only remaining dependencies at high budget **insert a new mark without a merge** at $q=2,3$. Visit high cells by decreasing largest mark, then decreasing number of marks. A child with the same head is available in the current block. A child with larger head $x$ has already been computed. At that earlier time we sent its value to the subtotal for its unique parent row, at lengths $q(y-x)+x$ within that row. Both weights are one. Such a parent must have length at least $3(b+c+1)+2$. We allocate only the possible subtotals. For a fixed $x$ each parent has just one such child row, so the parallel writes do not race. Keep the empty and single-mark rows for the output.

## Batching the arithmetic

For $d\le b$, (1) needs only one query per nonzero group of periods with a given $g=\gcd(m-b,d)$. For each divisor $g$ of $m-b$ up to $b$ start with

$$\sum_{j\le b/g} M(\lfloor m/(2gj)\rfloor).$$

This is a prefix sum indexed by $\lfloor m/(2g)\rfloor$ and $\lfloor b/g\rfloor$. Subtract the finished groups for strict multiples of $g$ in descending divisor order.

For $d>b$ and $y>2b$, fixing $x$ and $q$ gives a contiguous range of $y$ and a stride $q$ in the destination. Otherwise fix $g=y-b$ and $q$, then vary $x<g$. The destination length is $q y-(q-1)x$. The gcd involving $g$ and the old marks can be done once for the whole group.

Counts use signed 64-bit storage with checked 32-bit unsigned storage in the small low-budget rows with at least three marks. Contributions accumulate in signed 128 bits. Even a bound of $N$ terms of weight $N$ times a 64-bit count per output, with $N\le8192$, leaves ample room. Narrowing and index assumptions are checked with assertions. Builds disabling assertions are rejected.

## Reproduce

Use Python 3.11 or later, GCC with OpenMP and a 64-bit system. Run these commands here.

```sh
python3 verify.py --only-files
python3 verify.py --sanitize
```

The first checks the recorded tables, the earlier outputs and the [gap-list census](../shape/census.tsv). The second also recompiles with runtime checks and tests 70 sizes. In particular it compares every one of 38,557 intermediate counts for $N=269$ with the Python recurrence, checks the dense and blocked versions against each other, and checks 9,180 one-mark counts through length 134. For lengths through 18, 358 intermediate states are also tested by exhaustive binary words.

For the full run use

```sh
g++ -std=c++20 -O3 -march=native -fopenmp compact.cpp -o compact
OMP_NUM_THREADS=6 ./compact 8192 --shape new-starts.tsv > new-results.tsv
cmp results.tsv new-results.tsv
cmp starts.tsv new-starts.tsv
```

This run evaluated 27,535,796,534 cells in 249,569,272 rows. The stored lower portion had 4,153,737,936 cells. On the test machine with six threads it used about 29.7 GiB of resident memory and took about 50 minutes. That measurement included the optional `--borders FILE` output of all single-mark counts through length 4096. At smaller sizes `--dense` retains all cells, and `--states` replaces the usual output with individual intermediate counts and their marks. The full calculation is a reproducible finite test, separate from the kernel-checked result.
