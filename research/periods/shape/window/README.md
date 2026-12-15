# A lower cutoff for Rowland’s inequality

**Proposed result.** For the number $A(k)$ of distinct binary period sets,
$$A(k)-A(k-1)-A(k-12)+A(k-13)>0\quad\text{throughout}\quad 2^{24}\le k\le2^{36}.$$

Together with the [previous interval](../range/README.md) and the [large-index estimate](../discrete/README.md), this gives a proposed proof for every $k=n+13\ge16{,}777{,}216$. The [exact test](../../compact/README.md) covers $k\le8192$. The [next comparison](../bridge/README.md) extends the estimates to smaller lengths. The [overview](../Argument.md) explains how the estimates join. This is a mathematical argument with finite calculations. The [Lean proofs](../README.md) establish the progression identities separately. The estimates here still need mathematical review.

## Why the cutoff changes

A start of a progression of step two contributes twelve consecutive alternating signs to the four-term difference. Keeping those signs through one more free gap isolates a main term depending on parity. In the remaining terms, counting every marked list as a possible loss can be far too expensive. Here the calculation retains both the spacing of the progressions and the sign of each short sum.

1. [Counting marked lists](Counts.md) bounds nonnegative counts using the initial runs, prefix positions, step and excess of a list.
2. [Moving cutoffs](Movement.md) controls the error in replacing the exact signed sum by the main term.
3. [Signed kernels](Kernels.md) evaluates six one-border patterns on a finite base, then bounds them at larger arguments. Two more recursions handle steps seven and eight.
4. [The comparison](Difference.md) puts the pieces together. The [table](costs.tsv) gives maximum losses below 2.792 for even arguments and 3.288 for odd arguments in units of $\Phi(k/8)$. The respective positive terms have coefficients 3.3 and 6.

## Reproducing the calculation

The commands use [Starts.cpp](../spectrum/README.md) to generate the age file from progression starts. [Ages.cpp](Ages.cpp) can be used with the same arguments for a second, slower count. The files agree byte for byte.

Use GCC with C++20, a 64-bit target with extended precision `long double`, OpenMP for the blocked calculation, and Python 3.11 or later. Run these commands here. The temporary files stay in the printed directory. Allow about 30 GiB of RAM for the blocked calculation. Its `--borders` output from a previous run at 8,192 can be reused.

```sh
set -eu
out=$(mktemp -d)
echo "$out"
g++ -std=c++20 -O3 -march=native -fopenmp ../../compact/compact.cpp -o "$out/compact"
OMP_NUM_THREADS=6 "$out/compact" 8192 --borders "$out/borders.txt" \
    --shape "$out/starts.tsv" >"$out/results.tsv"
cmp ../../compact/starts.tsv "$out/starts.tsv"
cmp ../../compact/results.tsv "$out/results.tsv"

g++ -std=c++20 -O3 ../spectrum/Starts.cpp -o "$out/ages"
"$out/ages" 1024 >"$out/ages.tsv"
python3 -B forms.py >"$out/forms.txt"
python3 -B check.py "$out/ages.tsv" "$out/borders.txt" "$out/forms.txt"

flags="-std=c++20 -O2 -fno-fast-math -frounding-math -ffp-contract=off -fno-associative-math"
flags="$flags -fsanitize=undefined -fno-sanitize-recover=undefined"
g++ $flags Check.cpp -o "$out/check"
g++ $flags Window.cpp -o "$out/window"
set -- ../census.tsv "$out/ages.tsv" "$out/borders.txt" "$out/forms.txt"
"$out/check" "$@"
"$out/window" "$@" >"$out/costs.tsv"
cmp costs.tsv "$out/costs.tsv"
```

[The earlier verifier](../discrete/verify.py) checks the signed input table used in the comparison. Its `--sanitize` option regenerates those bounds.

### Arithmetic and checks

* [Ages.cpp](Ages.cpp) visited 74,585,078,815 lists and recorded 189,308,663,117 forced outputs. The counts by length and height are checked against the [census](../census.tsv) after deducting free first gaps.
* [check.py](check.py) checks file digests, the 4,097 rows of single-border counts against the count, charge and height columns in the blocked results, and the signed estimates needed for the final comparison. It enumerates all 2,581,348 gap lists through length 128. This checks the step profiles through 31 and six signed decompositions at every argument from 0 through 128.
* [Check.cpp](Check.cpp) makes 1,306,953 comparisons. It recomputes the peaks of the signed displacement using suffix sums, checks counts and moments, enumerates pairs of excesses for the short sums, and reverses the order of the signed and periodic convolutions for a second check on the one-border kernels.
* [Window.cpp](Window.cpp) checks 3,072 cells. It uses [First.hpp](First.hpp) for the first 31 steps. The [quarter-length comparison](../quarter/README.md) shares this calculation. The proof uses positive sums and products rounded upward. For a lower bound it uses the corresponding operation on negated values, including in the series denominator. Subtractions in cumulative tables either remove exact known terms, use a lower bound for the subtrahend, or form the increments of a dominating cumulative sum as explained in [Counts.md](Counts.md). Signed peaks on the base are computed by integer arithmetic. The input check bounds the total number of marks by $2^{62}$, and the signed convolution combines offsets in 128 bits. The program requires assertions, checks the rounding mode and checks floating-point exceptions. The optimized and sanitizer builds produced identical output tables.
