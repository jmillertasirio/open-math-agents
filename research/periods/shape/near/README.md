# Rowland’s inequality from 131,072 to 262,144

Let $A(k)$ be the number of distinct period sets of binary words of length $k$. The proposed conclusion here is
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13)>0\qquad(2^{17}\le k\le2^{18}).$$

Together with the [comparison from $2^{18}$](../bridge/README.md) and subsequent estimates, this gives a proposed proof for $k=n+13\ge131{,}072$. The [exact computation](../../compact/README.md) tests $14\le k\le8192$. The [short](../bands/README.md) and [longer](../forest/README.md) comparisons join those ranges at 131,072. The [Lean theorems](../README.md) establish the progression decomposition. The estimates and code here require independent mathematical review.

## The calculation

Each row of [costs.tsv](costs.tsv) records upper bounds rounded up to millionths. Split the interval into 256 closed cells of width 512. At the left endpoint $K$ use the positive scale
$$\Phi(K/8),\qquad\Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}}.$$
In these units the [main term](../bridge/Difference.md) has a lower bound depending only on parity. Bound the loss in each of thirteen contributions at the right endpoint. The table reports the **largest sum in a single cell**, with each column maximum available separately. The individual maxima need not occur together.

| Parity of $k$ | Main term at least | Loss at most | Difference at least | Left endpoint for the largest loss |
|---|---:|---:|---:|---:|
| Even | 6.860376 | 6.654669 | 0.205707 | 131,072 |
| Odd | 9.572472 | 7.792404 | 1.780068 | 131,072 |

For the relatively small inputs here, the possible losses in several steps are each large compared with the difference. Three facts enable the comparison.

* Enlarging a signed sum term by term can lose most of the cancellation. [Displacements](Displacements.md) keeps the signs when moving a length cutoff by a chosen border. It uses the alternating sums of two step counts as well as exact single-border counts.
* A second expansion of the gap list introduces another independent positive integer. [Signed cells](Layers.md) bounds the resulting sums cell by cell, grouping the terms that share both steps and the same coefficient of that integer. Short initial segments can be computed exactly.
* The [subset estimates](Subsets.md) track the marks that stay on an older list each time a run is added. A separate count by residues of the last chosen prefix bounds the larger steps.

[Comparison](Comparison.md) gives the precise choice of estimates, including an integral bound for several ordered prefixes. [Compare.cpp](Compare.cpp) uses these to form the two final sums.

## Reproduction

Run from this directory with Python 3.11 or later and GCC supporting C++20, OpenMP, 128-bit integers and extended precision `long double`. Keep assertions enabled. The numerical routines use [directed rounding](../window/README.md). File digests are for little-endian x86-64. The short command checks the saved margins, regenerates four sets of instructions, checks the ordered rank formula and tests the alternating identities against direct enumeration through length 100.

```sh
python3 -B verify.py
```

For a full calculation including the [preceding comparison](../bridge/README.md), run

```sh
out=$(mktemp -d)
echo "$out"
python3 -B verify.py --run --jobs 4 --cache "$out" --save "$out/check"
python3 -B verify.py --sanitize --jobs 4 --cache "$out" --save "$out/test"
```

Allow several hours and about 30 GiB of memory for the largest of the shared inputs. The second build enables undefined-behavior checks. The verifier checks the five shared inputs and the new histogram from [Axis.cpp](Axis.cpp) by digest. It compares the final tables byte for byte. The [independent audit](audit.py) also checks 18,904 signed cells and 2,940 prefix maxima by integer calculations on small lists.

To reuse a completed run of `../bridge/verify.py`, add `--bridge PATH` for its saved build directory and specify the same `--cache` as that run. Keep the cache and the saved directory together until testing is finished. Every `--save` directory must be new. The intermediate files are local to a build and use the compiler's data layout.
