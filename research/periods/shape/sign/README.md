# Rowland's inequality for large indices

**Proposed result for review.** The argument here gives $a(n+13)-a(n+12)>a(n+1)-a(n)$ for every sufficiently large $n$, for the binary period count [A005434](https://oeis.org/A005434). It uses estimates on paper and two computer-assisted bounds. The gap rule and the first progressions have Lean proofs. The estimates and the real-variable calculation have not been checked in Lean.

The full conjecture asks for **every** $n\ge1$. This asymptotic argument gives no explicit starting index. The [discrete estimates](../discrete/README.md) and the [intermediate intervals](../range/README.md) give a separate route to an explicit cutoff.

## Main estimate

Let $b(0)=1$ and $b(n)=\sum_{m<n/2}b(m)$ for $n>0$. Write $k=n+13$ and $G(k)=a(k)-a(k-1)-a(k-12)+a(k-13)$. The proposed bounds are

$$\liminf_{\substack{k\to\infty\\ k\ {\rm even}}}\frac{G(k)}{b(\lfloor k/4\rfloor)}\ge 1.776,\qquad
\liminf_{\substack{k\to\infty\\ k\ {\rm odd}}}\frac{G(k)}{b(\lfloor k/4\rfloor)}\ge 7.776.$$

The two parity classes involve different signed counts. A border contributes $+1$ for even length and $-1$ for odd length. On a single list of gaps the sum can have either sign. A central issue is to control its average, including the effect of copying a prefix rather than choosing a new free gap.

## Reading order

1. [Growth and differences](../Asymptotics.md) compares $a(n)$ with $b(n)$, separates the steps of the progressions and isolates the sum over proper borders.
2. [Transfer](../Transfer.md) describes the two leading terms by continuous functions of a logarithmic phase. The transforms defining them use all borders. A sum over free gaps links these two conventions.
3. [The finite calculation](Finite.md) normalizes by a product for binary partitions. It propagates signed sums, height moments and positive upper bounds through 17,248 intervals. It handles the infinitely many possible lengths at each real argument, including arbitrary repetitions.
4. [The height and small-argument estimates](Tail.md) bound lists of unusually large height, then sum the remaining change along each sequence of halvings. The final error allowance is 0.004 for each signed limit.

## Reproduction

From this directory run

```sh
python3 verify.py
```

The script compiles three C++20 programs with GCC. It needs Python 3.11 or later, the MPFR and GMP development files, an implementation of `long double` with at least 64 significand bits and extended exponent range, and working upward rounding with gradual underflow. The reference runs used Linux on x86-64. The calculation runs on a single core and needs a few gigabytes of memory. Allow about half an hour, depending on the computer.

* [Initial.cpp](Initial.cpp) enumerates the starting lists and the first crossings by prefix copies. It generates the three integer tables in a temporary directory. The script checks their digests and compares 67,598 rows of counts and the first two charge moments through length 517 with [an independent census](../census.tsv). It also checks all 30,893 marked profiles. At these lengths a second run after the crossing cannot fit.
* [Finite.cpp](Finite.cpp) checks the first table in [Tail.md](Tail.md). The row for depth 76 covers $[2^{-76},2^{-75}]$. The last two signed columns are lower bounds. Wide estimates in earlier rows of those two columns do not enter the final test.
* [Tall.cpp](Tall.cpp) checks the height bounds in (5) of that note on a separate grid of 304 cells. It uses the upper bound on the ordinary series from the preceding calculation.

The [octave summaries](octaves.tsv) and [height diagnostics](heights.tsv) contain the reference output with times removed. Decimal displays are approximate. The tests on internal enclosures certify lower bounds of $3/10$ and $13/10$ on the final octave. In the integer part the reference run counted 845,377,283 initial lists and 6,913,868,667 first crossings by prefix copies.

For repeated runs, execute `Initial.cpp` in a scratch directory and give that directory to `verify.py --tables PATH`. Use `--audit PATH` to check the integer tables alone or `--sanitize` for additional runtime checks. The two real-valued programs use MPFR and directed machine arithmetic. They rely on the compile options in the script, particularly `-frounding-math` and `-ffp-contract=off`. Do not enable fast math or disable assertions.

The explicit estimates also use a longer calculation on a different grid. Run

```sh
python3 verify.py --extended
```

Use the same optional `--tables PATH` and `--sanitize` switches. This mode checks just the additional unsigned moment bounds from [Section 6 of the sharper estimate](../discrete/Sharper.md). It covers 16,000 cells down to $2^{-124}$, and the comparison is on internal bounds. See [extended.tsv](extended.tsv) for the summaries without timings. The original run supplies the signed bounds and the height test.
