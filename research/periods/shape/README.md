# Arithmetic progressions of binary period sets

For a length $n$ binary word, put 0, all its positive periods and $n$ in increasing order. Count distinct sets, even when many words have the same set. Call the result $a(n)$, with $a(0)=1$. [Eric Rowland's conjecture](https://oeis.org/A005434/internal) asks whether

$$a(n+1)-a(n)<a(n+13)-a(n+12)\qquad(n\ge1).$$

**[The proposed argument](Argument.md) covers all lengths.** The estimates and finite computations outside Lean still need independent review. This supplement gives a positive counting rule and splits the difference into terms suitable for estimating. It adds to [the marked-border recurrence](../README.md) in [PR 283431](https://github.com/lefttosolve2/open-math-agents/pull/283431).

* [Lean](Margin.lean) proves the exact formulas at every length. It verifies that two explicit bounds would imply the conjecture.
* [The asymptotic argument](Asymptotics.md) isolates a parity statistic that controls the individual signs. A [transfer to real series](Transfer.md) and [bounds on those series](sign/README.md) give a proposed proof of the inequality for all sufficiently large indices. The analytic estimates have not been formalized.
* [Discrete sign bounds](discrete/README.md) give a proposed proof for the signs of proper borders at every length from two onwards. A [second argument for the infinite range](beyond/README.md) uses a fifth moment and a count of lists with one long run. Both arguments give explicit bounds for Rowland's inequality. [The intermediate calculation](range/README.md) and [the window bounds](window/README.md) reach $n+13\ge 2^{24}$. The [six doublings to that point](bridge/README.md) and [one more doubling](near/README.md) lower the proposed cutoff to $2^{17}$. The [exact test](../compact/README.md) covers $n+13\le8192$. [Two finite comparisons](bands/README.md) join these ranges at [131,072](forest/README.md).
* [Starting points for eight sign bounds](uniform/README.md) include the sharp threshold 448 for both proper sums to exceed $\Phi(n/2)$ at every subsequent length. The proof combines the signed calculation for the smaller ranges with the general induction.
* The [signed expansion](Projection.md) has a Lean proof for arbitrary steps and lengths. The proof identifies the precise coefficient that must be positive, including the signs that remove equal neighbouring prefix choices.
* The [recurrence for marked lists](Marked.md) also has a Lean proof. It includes a bound on how much can be lost by omitting the higher steps in any one expansion. [Bounding the marks by their ranks](Ranks.md) reduces that loss to sums of binomial coefficients and handles weighted choices independently.
* The [fifth moment reduction](Tall.md) proves in Lean that sufficiently tall lists have at least $31/32$ of their gaps in a single run. The counting argument for all heights then reduces to explicit tests on numerical functions.
* The [table of steps 1 through 31](spectrum/README.md) gives the individual counts at each length through 8,192. It also gives a signed formula using independent prefix choices at an arbitrary step, and a faster way to generate the age table. A [second calculation](marks/README.md) extends the first fifteen columns through 16,384.
* The [quarter-length estimate](quarter/README.md) gives a proposed lower bound for $G_A(k)$ of $A(\lfloor(k-1)/4\rfloor)$ from $2^{28}$ and $49/48$ times this amount from $2^{29}$. For odd arguments from $2^{24}$ it gives a factor of $9/8$.
* [The numerical check](audit.py) tests both bounds and the original inequality through $n=2035$. The [Lean certificate](../README.md) proves the original inequality through $n=307$.

## Count using gaps

Replace a period set by its list of successive positive differences. For example the set $\{0,3,5,6\}$ gives $[3,2,1]$. It occurs for the binary word `010010`. In the following rule the empty list is legal. The length of a list means the sum of its entries.

Given a legal list $L$ of length $m$, one can put $p>0$ in front of $L$ exactly when at least one of these conditions holds.

1. $p>m$. We call this a free gap.
2. $p$ is a nonzero prefix sum of $L$. Also, writing $q$ for the first entry of $L$, either $p=q$ or $q$ does not divide $p$.

Thus the legal lists of length $n$ are in bijection with the period sets being counted. See [Foundation](Foundation.lean), [Chain](Chain.lean) and [Family](Family.lean).

## A partition into progressions

Read from the front until the first free gap $P$. Let $L$ be the remaining tail, of length $m$. Each gap before $P$ specifies how many entries of the list to its right it copies and sums. Keep those instructions and $L$ fixed, and vary $P=m+1+x$ for $x\ge0$.

[Twin](Twin.lean) proves that these changes preserve legality. [Frame](Frame.lean) proves that the new length has the form $s+dx$, with a fixed start $s$ and step $d\ge1$. For example $[3,2,1]$ has free gap 2 above $[1]$, then copies both entries. The resulting lists are $[3+x,2+x,1]$, with lengths $6+2x$.

Let $T_d(k)$ be the number of these progressions of step $d$ at length $k$, and $B_d(k)$ the number starting there. [Tracks](Tracks.lean) proves

$$a(k)=\sum_{d=1}^k T_d(k)\quad(k>0),\qquad T_d(k+d)=T_d(k)+B_d(k+d).$$

The first three contributions have particularly simple formulas, proved in [Seed](Seed.lean) and [Leading](Leading.lean).

| Step | What contributes one start | Starting length |
|---|---|---|
| 1 | a legal list $L$ of length $m$ | $2m+1$ |
| 2 | $L$ with any prefix sum $u$, including $0,m$ | $3m+2+u$ |
| 3 | the same kind of pair | $4m+3+2u$ |

In particular $T_1(k)=\sum_{0\le m<k/2} a(m)$.

## The estimates to prove

Use $k=n+13$, $w=a(\lfloor(n+12)/4\rfloor)$, and write

$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13).$$

We have

$$G_a(k)=X(n)+Y(n)+R(n),$$

where

* $X(n)$ is zero for odd $n$ and $a(n/2+6)-a(n/2)$ for even $n$.
* $Y(n)=\sum_{i=0}^{11}(-1)^i B_2(k-i)$.
* $R(n)=G_f(k)$ for $f(t)=\sum_{d=3}^t T_d(t)$.

[`Gaps.sufficient`](Margin.lean) reduces the conjecture to the two bounds in the table. It uses [a short finite certificate](Tiny.lean) for the first three indices. The observed minima are exact rational values on the indicated ranges.

| Lean hypothesis | Desired bound | Tested indices $n$ | Minimum on that interval | First $n$ |
|---|---|---:|---:|---:|
| `Lead` | $(X+Y)/w>4/5$ | 1 to 2,035 | $38/47$ | 47 |
| `Tail` | $R/w\ge-4/5$ | 4 to 2,035 | $-13/17$ | 27 |

At $n=3$ the second ratio would be $-1$. At $n=2035$ we have $X=0$, $Y=211,462,233$ and $R=13,751,930$, giving a gap of $225,214,163$.

## Reproduction

Use the [pinned repository](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) with `tools/oma.sh setup` complete. This directory is `research/periods/shape` on the research branch.

```sh
python3 verify.py --replay
python3 audit.py
python3 audit.py --regenerate
```

The first command checks the hash of the upstream statement, compiles 71 proof modules in an empty temporary directory and checks 501 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The `--replay` option also runs `leanchecker` on each module. The upstream statement is a problem declaration. The checked proof dependencies exclude its placeholder.

The second command checks the hash of [the previous length counts](../results.tsv), builds $T_1,T_2,T_3$ by summing starts, and compares both ways of computing the differences. It also generates all 141,203 gap lists through length 72 directly and compares counts, starts, heights and sums of border signs. Use `--direct 96` for a longer enumeration.

The third command rebuilds [starts.tsv](starts.tsv) with [starts.cpp](starts.cpp) and the earlier C++ recurrence. It uses a C++20 compiler and takes several minutes. Each row gives length $n$, $B_2(n)$ and $B_3(n)$. The last three columns, present through length 682, are $a(n)$, the sum of $(-1)^b$ over proper borders $b$ of the counted sets, and the total number of proper borders. To mark a period $u$ at length $m$ the recurrence marks border $m-u$.

For an independent count with no marked recurrence, run

```sh
c++ -O3 -std=c++20 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all census.cpp -o census
./census 500 > census.tsv
python3 audit.py --census census.tsv
```

[census.cpp](census.cpp) sorts the lists by length and number of gaps. It sums the proper border signs, their squares and their absolute values, taking the square or absolute value after summing within each list. For a free gap it counts an entire interval of new lengths in one operation and recurses only when a further gap can fit. The [full census](census.tsv) reaches 1,024. It accounts for 1,735,856,893,588 sets across lengths 0 through 1,024. All length counts agree with the earlier recurrence. The 683 overlapping rows of heights and proper border signs agree with the new marked calculation. To check the saved file use `python3 audit.py --census census.tsv`. Recomputing it at 1,024 took about 27 minutes on one core.
