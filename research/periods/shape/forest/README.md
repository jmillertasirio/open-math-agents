# A finite comparison for lengths 53,249 through 131,072

Let $A(k)$ count distinct period sets of binary words of length $k$. We want
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0.$$
Use the [progression decomposition](../README.md), in which $A(k)=\sum_d T_d(k)$ at positive lengths. This part of the argument keeps some of the **actual signed differences** at each length. The comparison [starting at $2^{17}$](../near/README.md) uses lower bounds coming from two positive sums instead.

## Which terms to keep

[Expansion](Expansion.md) proves an identity for series with independently chosen borders. It allows the same operation at a selected term of the expansion, even after several earlier choices. This produces a forest with one root for each outer step $d$ we wish to expand. Every leaf is evaluated in full, truncated with a bound for the remainder, or omitted with an upper bound on the loss. The available exact counts have a [fixed budget](../marks/README.md). As the target length increases, more expansions become useful before the length of a remaining list is small enough for these counts.

Use four plans, one each through 65,536, 81,920, 98,304 and 131,072. [plan.py](plan.py) takes the roots at steps 1 through 6 and 9 through 11. [Exact.cpp](Exact.cpp) adds all the exact pieces to give $E(k)$. [Cost.cpp](Cost.cpp) evaluates the bounds in the expansion for the remaining pieces. Use only the roots from 2 onwards for this last estimate when $k$ is even. The root at step one has no even coefficients, even for its separate branches.

The other steps enter through the following upper bounds on the loss, that is, the negative of their signed contribution.

* For each of seven and eight take the minimum of the [simultaneous](../bridge/Difference.md) and [subset](../near/Subsets.md) bounds. The latter has a second evaluation with the [refinement for forced lists](Forced.md).
* For each step from 12 through 31 take the minimum of the [ordered and signed bounds](../near/Comparison.md). At 12 the ordered bound separates inner steps from one through five and uses the ordered integral for the rest. The simultaneous bound is also available at 14.
* From 32 use the [larger-step estimate](../near/Subsets.md), taking the smaller of this and the bound $F_0(N,32)$ of [the step estimates](../bridge/Steps.md).

These are estimates at an **upper** length $N$. They require no lower length assumption from the main term of the larger comparison. The prefix maxima are looked up by rounding the integer cutoff up. The sum of all the bounds including the residual of the expansion is $U_\eta(N)$, where $\eta$ is the parity.

## Reading the result

Split the range into 352 cells $K<k\le N$. The width is 128 below 65,536 and 256 thereafter. [Compare.cpp](Compare.cpp) takes the least $E(k)$ in each cell separately at each parity. Thus
$$G_A(k)\ \ge\ \min_{\substack{K<j\le N\\j\equiv k\bmod 2}} E(j)-U_\eta(N).$$
For display, take one million times each quantity divided by the same positive lower approximation to $\Phi(K/8)$ from [the window bounds](../window/README.md). Round the minimum down and the total price up. The minimum column is `gain` and its location is `argmin`. The six intermediate columns in [margins.tsv](margins.tsv) are separate upward roundings. `other` combines steps 12 through 31 except 16. `total` is rounded once after adding the unrounded upper bounds. Only the last comparison `slack`, in integer millionths of the common scale, is needed.

All 704 lower bounds are positive. The smallest even margin is 38,225 millionths in the cell starting at 53,761. The smallest odd margin is 2,497,870 millionths in the cell starting at 53,249.

## Reproduction

Run from the parent `shape` directory, using Python 3.11 or later, GCC with OpenMP, C++20, 128-bit integers and extended precision `long double`. Keep all assertions enabled and use the [directed rounding options](../window/README.md) in the verifier. Saved files are for little-endian x86-64.

```sh
python3 -B forest/verify.py
python3 -B forest/verify.py --sample --sanitize
```

The first command checks the table structure, parity, continuity and inequalities. The second generates a small archive and runs a complete expansion with a smaller budget. [audit.py](audit.py) enumerates the residual terms directly on short gap lists and checks 1,080 differences against the [reference table](../spectrum/README.md). Supplying `--bridge work/bridge` to the sample also checks 18,432 individual step bounds against the reference.

For a full calculation, first generate the [shared bounds](../bridge/README.md), [refinements](../near/README.md) and [archive](../marks/README.md). With new output directories the commands are

```sh
python3 -B bridge/verify.py --run --jobs 4 --cache work --save work/bridge
python3 -B near/verify.py --run --jobs 4 --cache work --bridge work/bridge --save work/near
python3 -B marks/verify.py --run --jobs 4 --save work/marked
python3 -B forest/verify.py --run --jobs 4 --archive work/marked \
  --bridge work/bridge --near work/near --save work/forest
```

The last command checks the archive digests, makes links to the intermediate tables, generates the plans and runs the calculations. It requires all entries of the comparison to agree with the saved table. Keep the output directories for [the shorter lengths](../bands/README.md). The full calculations require substantial memory, storage and time.
