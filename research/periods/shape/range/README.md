# The interval from $2^{36}$ to $2^{96}$

The proposed bound here is $G_A(k)>0$ throughout this interval. The index in [the original question](../../README.md) is $n=k-13$. The proof uses the [cumulative sign estimate](../beyond/Signs.md), which follows from the finite sign calculation and the unsigned envelopes here. A [discrete continuation](../beyond/README.md) extends the comparison to arbitrarily large indices. This part adds two calculations. It uses integer counts and integrals of the comparison function $\Phi$.

1. [Uniform cumulative envelopes](Envelope.md) give upper bounds for counts with specified prefix positions and for sums of relative border lengths. For example, $T(N)\le10\Phi(N)$ through $2^{96}$.
2. [The prices for individual forms](Prices.md) bound counts constrained by linear combinations of the length and prefix sums. Free choices give variables that can be integrated. When the length is fixed, one of those variables can instead be determined.
3. [The difference estimate](Differences.md) applies these bounds to the two main steps and to the errors. In the first interval the upper cost is $2.018341$ in units of $\Phi(k/8)$. For comparison, the lower estimate before the errors is $2.814$. All 60 intervals pass.

The argument is mathematical with computer-assisted estimates. It is separate from the [Lean proofs](../README.md) of the gap rule and the first progressions.

## Reproducing the calculations

Use Python 3.11 or later and GCC with an extended-precision binary `long double` and directed rounding. The reference system was Linux on x86-64. From this directory run

```sh
python3 -B verify.py --sanitize
```

This checks the [census](../census.tsv) digest and the two saved tables, runs the independent tests and regenerates both tables. It requires about 2 GB of memory and several minutes on one core. Omit `--sanitize` to skip the extra runtime checks. Use `--only-files` to check just the digests and the cost summary. Reproduce the signed inputs separately using [these instructions](../discrete/README.md).

* [Envelope.cpp](Envelope.cpp) produces [envelope.tsv](envelope.tsv) with 22 bounds for each of 97 powers of two. [audit.py](audit.py) checks these bounds through 1,024 using integer counts and partial sums of $\Phi$ with rational arithmetic. It also enumerates all 22,263 lists through length 48 to check the small height census.
* [profiles.py](profiles.py) enumerates the instructions for copying prefixes above a free gap. The audit checks the predicted lengths and slopes for 1,185,902 concrete examples, including tails with unequal gaps, and checks 193,912 arguments for the 316 pairs of coefficients occurring in the two-variable estimate.
* [prices.py](prices.py) produces [costs.tsv](costs.tsv) with integer and rational arithmetic. A row with first column $l$ applies to $2^l\le k\le2^{l+1}$. The remaining columns are upper bounds in millionths. The total is rounded only after summing and can therefore be slightly smaller than the sum of the rounded columns.
