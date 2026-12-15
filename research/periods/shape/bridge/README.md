# Rowland’s inequality from 262,144 to 16,777,216

Let $A(k)$ count the distinct sets of periods of length-$k$ binary words. The proposed result on this interval is
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0\qquad(2^{18}\le k\le 2^{24}).$$

The [next interval](../window/README.md) starts at $2^{24}$. The [preceding comparison](../near/README.md) starts at $2^{17}$. The [exact count](../../compact/README.md) verifies $14\le k\le8192$. The [overview](../Argument.md) explains how the estimates join. The [Lean results](../README.md) establish the underlying progression formulas. The estimates below are a mathematical argument with finite calculations and need separate review.

## Reading the comparison

For each doubling split the range into 256 equal intervals. Use the positive scale
$$\Phi(k/8),\qquad\Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}}.$$
The sign of a border of length $v$ is $(-1)^v$. Even and odd word lengths lead to two different main terms, one based on the sum of these signs and the other on its complement in the cumulative count. The table gives lower bounds on the main term and upper bounds on the possible loss, in units of the scale. A positive difference suffices.

| Range | Parity of $k$ | Main term at least | Loss at most | Difference at least |
|---|---|---:|---:|---:|
| $2^{18}$ to $2^{19}$ | Even | 6.777729 | 6.619423 | 0.158306 |
| $2^{18}$ to $2^{19}$ | Odd | 9.529749 | 7.230486 | 2.299263 |
| $2^{19}$ to $2^{24}$ | Even | 6.711564 | 4.334289 | 2.377275 |
| $2^{19}$ to $2^{24}$ | Odd | 9.506568 | 4.679675 | 4.826893 |

The [comparison](Difference.md) explains which terms are combined before bounding a loss. In particular the fifth step absorbs part of the fourth step. The inputs for the comparison are as follows.

1. [Steps](Steps.md) bounds counts of marked lists by the size of the first free gap and by the step. It uses the positions of the chosen prefixes and, for larger steps, a congruence on the last chosen prefix.
2. [Charges](Charges.md) bounds the two main terms from below. It keeps conditional sums of border signs when a length cutoff moves with one or two chosen borders.
3. [Shift](Shift.md) bounds the error in replacing a cutoff that depends on a border by a fixed cutoff. It sums several displacements with their signs before taking absolute values.
4. [Kernels](Kernels.md) bounds signed sums on arithmetic progressions. The [independent expansion](../spectrum/README.md) permits simultaneous choices of borders, with repetitions.
5. [Envelope](Envelope.md) treats the steps 7, 8, 16 and 32. For every subset of the chosen marks it keeps a bound on the loss as the argument moves. A first run can then be added to a list without discarding all cancellation on the older marks.

[charges.tsv](charges.tsv) gives lower bounds rounded down to millionths. [costs.tsv](costs.tsv) gives upper bounds rounded up to millionths. Its `total` is the maximum of the sum across the cells of a doubling. Individual columns can attain their maxima in different cells. The last field is a left endpoint for the total.

## Reproduction

Use Python 3.11 or later and GCC with C++20, OpenMP, 128-bit integers and extended precision `long double`. Run the following commands here. The first command takes seconds and needs no large input files.

```sh
python3 -B verify.py
out=$(mktemp -d)
echo "$out"
python3 -B verify.py --run --jobs 4 --cache "$out"
python3 -B verify.py --sanitize --jobs 4 --cache "$out"
```

[verify.py](verify.py) checks the saved output inequalities, regenerates six files of profiles and compares their SHA-256 digests. [audit.py](audit.py) checks the list rule against binary words through length 18. It checks the joint distributions used for the first four steps on 76,084 lists, makes 1,202,548 checks on progressions and displacements, and tests the subset estimates on small lists.

The longer commands build the estimates, compare both output tables byte for byte and check additional intermediate files against direct enumeration. The second build enables undefined-behavior checks. Each uses the same five inputs, regenerated if absent and checked by digest on every run.

| Cache file | Source | Contents |
|---|---|---|
| `fastAge.tsv` | [Starts](../spectrum/Starts.cpp) | Heights and initial runs through length 1,024 |
| `m8192.txt` | [Blocked count](../../compact/README.md) | One requested border through 4,096 |
| `wm7680.txt` | [Weighted count](../../compact/Weighted.md) | One requested border with sums of signs through 3,840 |
| `pairs4096.bin` | [Pairs](Pairs.cpp) | Two requested borders with sums of signs through 1,024 |
| `Cspec5376.bin` | [Histogram](Histogram.cpp) | Sums of weighted positions for pairs through 1,344 and triples through 672 |

Allow several hours for regeneration and about 30 GiB of RAM for the largest count. The optimized comparison with cached inputs took about 26 minutes using two threads for the parallel stages. To prepare the cache separately use `--inputs-only --cache "$out"`. To keep build files, logs and checkpoints add `--save "$out/build"` with a new directory for each build. The binary files use the local data layout. The recorded input digests use little-endian x86-64.

The numerical bounds use the [window arithmetic](../window/README.md). Positive sums, products and quotients are rounded upward. A lower bound for a subtrahend or a denominator uses the corresponding operation with the sign reversed. The programs check the rounding mode and floating-point exceptions. The small signed convolutions use integer counts. [Compare.cpp](Compare.cpp) uses a lower bound for the scale at each left endpoint and prices at the right endpoint. The verifier then compares the rounded integers for all six doublings and both parities.
