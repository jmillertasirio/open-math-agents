# Explicit bounds for binary period sets

The [gap rule](../README.md) assigns a single legal list to each period set. Write $A(m)$ for the number of lists of length $m$. A border is the length of a suffix of the list. Count the empty and full suffixes and assign each border $v$ a sign $(-1)^v$. Denote the sum of the signs for a list $L$ by $\sigma(L)$.

This directory gives three proposed results. They use mathematical arguments and finite computations with explicit rounding bounds. The [Lean proofs](../README.md) cover the combinatorial foundations and early steps. The estimates here still need mathematical review.

1. **Proper borders.** At every length $m\ge2$, the sum $H(m)$ of the signs of proper borders over all the lists is strictly between $0$ and $A(m)$. Equivalently, across the lists there are more even proper borders than odd proper borders, and the excess is less than the number of lists.
2. **Cumulative signs.** Both $C_+(N)=\sum_{|L|\le N}\sigma(L)$ and $C_-(N)=\sum_{|L|\le N}(1-\sigma(L))$ are nonnegative at every nonnegative integer. For $N\ge 2^{32}$ they are at least $0.938\Phi(N+2)$, where $\Phi(x)=\sum_{j\ge0}x^j/(j!\,2^{j(j-1)/2})$.
3. **Rowland's inequality.** For $k\ge2^{96}$ we get $G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0$. The original index is $n=k-13$. A [separate calculation](../range/README.md) extends the argument down to $k=2^{36}$. The [window estimate](../window/README.md) continues to $2^{24}$.

For comparison, the [exact test](../../compact/README.md) goes through $k=8192$. The [next comparison](../bridge/README.md) extends the estimates to smaller lengths. The [overview](../README.md) lists the remaining interval. The result on proper borders addresses a different inequality and covers all lengths in its statement.

## Reading the argument

* [The signed recurrence](../../compact/Weighted.md) gives the initial values through length 7,680, including moments through 3,840. The [small census](../census.tsv) also groups counts by the number of gaps.
* [Finite induction](Finite.md) bounds both cumulative sums on every integer through $2^{60}$. [Continuation](Tail.md) gives the estimate at larger lengths using [the positive real series](../sign/README.md). The estimate beyond $2^{60}$ subtracts at most $0.062$ from a normalized lower bound of one.
* [Proper borders](Proper.md) treats the pointwise problem. The contribution from a free first gap is exactly a smaller cumulative sum. The calculation bounds the rest by reversing the instructions that build the list. [An estimate with four switches](ProperTail.md) covers the infinite part. This section also supplies the projection rule used later to count the small steps.
* [Fourth moment](Fourth.md) controls the exceptional lists with many gaps. [An initial estimate](Effective.md) gives $G_A(k)>0$ for $k\ge2^{768}$. [The sharper estimate](Sharper.md) uses a longer moment calculation and lowers the cutoff to $2^{96}$. Its normalized upper costs are below $1.028$ and $1.413$ on the two ranges, compared with a main lower bound of $2.814$.

### A second continuation

[The fifth moment argument](../beyond/Height.md) separates lists with one very long run. With the finite estimates above and the [unsigned envelopes](../range/Envelope.md), it gives another [continuation of the cumulative signs](../beyond/Signs.md) with a lower multiplier of one from $2^{32}$. [The same calculation](../beyond/README.md) gives Rowland's inequality from $2^{96}$ and a pointwise lower bound for both proper sums at $n>2^{32}$. This route avoids the estimates on the real generating functions.

### Sharper sign bounds

[The uniform calculation](../uniform/README.md) feeds the improved cumulative estimates from the [bridge](../bridge/Charges.md) back into the induction here. It gives starting points for eight inequalities and a further check on the proper signs. In particular $H(n)>\Phi(n/2)$ holds from 448 onwards and fails at 447.

## Reproduction

Run these checks from this directory. Use Python 3.11 or later and GCC with extended binary precision and directed rounding for `long double`. The reference system was Linux on x86-64. Keep runtime assertions enabled.

```sh
python3 -B verify.py --only-files
python3 -B verify.py --sanitize
```

The first command checks the input digests, signs, progressions, [constant estimates](constants.py) and [price table](prices.tsv). The second also builds [Audit.cpp](Audit.cpp) and [Finite.cpp](Finite.cpp). The independent audit enumerates 4,878,249 lists, tests 254,900 projected instructions and compares the estimates with a direct enumeration of 58,007,090 coefficient lists. The induction rebuilds all 50 rows of [bounds.tsv](bounds.tsv). The full check including the one-mark input took about five and a half minutes on one core with runtime checks. Omit `--sanitize` to use the faster build.

A row of `bounds.tsv` applies to $2^{j-1}<N\le2^j$ where the first field is $2^j$. Each remaining field is an integer in millionths. The two cumulative lower bounds and the count upper bound use denominator $\Phi(N+2)$. The last two fields are lower bounds for $H(N)$ and $A(N)-H(N)$ divided by $\Phi(\lfloor(N-1)/2\rfloor+2)$. The smallest lower entries in the two cumulative columns are 1,113,897 and 2,032,318. The smallest entries in the two proper columns are 79,201 and 1,009,099. The code checks strict positivity before rounding.

To regenerate the [one-mark table](step2.tsv) from the original weighted output, use the following commands. The large run also reproduces [charge.tsv](../../compact/charge.tsv). The [signed recurrence note](../../compact/Weighted.md) gives memory and timing measurements.

```sh
g++ -std=c++20 -O3 -march=native -fopenmp ../../compact/weighted.cpp -o weighted
OMP_NUM_THREADS=6 ./weighted 7680 --borders borders.txt > charge-new.tsv
cmp charge-new.tsv ../../compact/charge.tsv
python3 -B step2.py borders.txt > step2-new.tsv
cmp step2-new.tsv step2.tsv
python3 -B verify.py --borders borders.txt
```

The separate real-series checks require MPFR and GMP. Run both modes as described in [the real-series instructions](../sign/README.md). The extended calculation supplies the moment bounds on $[2^{-124},1]$. The original run supplies the signed bounds and the estimates for large heights.
