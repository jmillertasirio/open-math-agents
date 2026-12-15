# Exact progression counts from the marked recurrence

Write $T_d(k)$ for the number of length-$k$ lists with step $d$. The [table](steps.tsv) gives the first fifteen columns through $k=16\,384$. Its first half agrees with [the preceding count](../spectrum/steps.tsv). In the second half the four-term difference of the **sum of these columns** is positive. The [extrema](extrema.tsv) use $A(\lfloor(k-1)/4\rfloor)$ as denominator, with lower and upper endpoints rounded outwards in millionths. Individual columns can have large negative differences.

The complete $A(k)$ sums all the steps, including those outside this table. We need a separate estimate of the omitted contributions before concluding that $G_A(k)>0$.

## Counting with ordered positions

Use the [progression formula](../spectrum/README.md). The older list has total $m$ and the first free gap is $P=m+y$, $y\ge1$. Take an ordered profile $(b_1,\ldots,b_s)$ at step $d$, with the multiplicity from [weights.py](../spectrum/weights.py). It uses distinct positive prefixes $0<x_1<\cdots<x_s\le m$. Its first output length is
$$z=(d+1)m+d+\sum_i b_i x_i.$$
All later outputs follow by adding $d$. The number of eligible older lists is the [marked count](../../compact/README.md) $C(m,S)$ with $S=(m-x_1,\ldots,m-x_s)$.

Here $2^s\le d$ and every suffix of $j$ weights sums to at least $2^j-1$. By summation over the successive increments of the $x_i$,
$$\sum_i b_i x_i\ge\sum_i 2^{s-i}x_i.$$
Also the latter sum is at most $(d-1)m$. Hence $z\ge2P(m,S)+d$ for the row budget
$$P(m,S)=m+\sum_i2^{s-i}x_i.$$
Thus the archive of budget 8192 suffices. The symbol $P(m,S)$ here is a cost function, distinct from the gap $P$.

[Lengths.cpp](Lengths.cpp) visits these tuples by increasing prefixes. The length and budget cuts apply even when the later prefixes have yet to be chosen. Through step fifteen there are at most three marks. When $x_1+x_2\le m$, the first two periods force their gcd $g$. If $g=1$ the count stays one over a whole interval of third positions. Insert two endpoints in a difference array with stride $b_3$. For larger $g$ the third period $x_3\le m-g$ forces $\gcd(g,x_3)$, and for the remaining $x_3$ we contract $g$ with $m-x_3$ retained. The last operation takes cumulative sums in each residue class modulo $d$.

The start counters use signed 64-bit storage with checks before positive additions. For the difference arrays, there are fewer than $2^{39}$ triples $(m,x_1,x_2)$ and at most 64 applicable profiles per triple of multiplicity at most 16. Each gives at most one interval. The final sums use signed 128-bit integers. Even summing the bounds of $2^{63}$ over all 64 workers, 15 strides and 16,384 lengths fits.

## Independent positions

Let $B_L$ denote all the borders of the list $L$, including zero and the full length. Define
$$F(C,a)=\sum_L X^{Cm}\prod_{i=1}^s\left(\sum_{v\in B_L}X^{-a_i v}\right),
\qquad 2\sum_i a_i<C.$$
[Hist.cpp](Hist.cpp) evaluates the coefficients through a specified degree $K$, for $s\le3$. It distributes indices onto distinct positive prefixes or zero, adding the weights of marks that coincide. For three marks it first evaluates the divisor sum below, with initial shift $(C-\sum a_i)m$. It shares each correction at a fixed tuple among the requested histograms.

If the largest requested border is $v$, the row budget is at most $2^s(m-v/2)$, by placing that border first. We can insert redundant endpoints and repeats before using this bound. For no marks take $v=0$. The exponent is at least $C(m-v/2)$, so $2^sK\le8192C$ is sufficient. This criterion is unchanged by simultaneously dilating the exponent and cutoff. All partial histogram increments are nonnegative. Each worker checks its 64-bit additions and the final sum uses 128 bits.

## More marks via a divisor sum

[Divide.cpp](Divide.cpp) uses the signed independent expansion for an entire step. Set $H(0)=A(m)$ and $H(p)=C(m,\{m-p\})$ for $1\le p\le m$. For a tuple of prefixes $x_i$ in $[0,m]$, first count all lists having period $\gcd(x_1,\ldots,x_s)$. These lists satisfy the requirements because multiples of a period are periods. The all-zero tuple has its own term $A(m)$.

Compute $\psi$ by inversion of $H(g)=\sum_{p\mid g}\psi(p)$ for positive $g$. With the common initial shift $(d+1)m+d$ suppressed, this first count for weights $a_i$ is
$$A(m)+\sum_{p=1}^m\psi(p)\left(\prod_i\sum_{j=0}^{\lfloor m/p\rfloor}X^{pja_i}-1\right).$$
Use sliding sums along progressions to multiply by each finite geometric sum. The subtraction removes the all-zero tuple at every divisor. For three factors `Hist.cpp` sometimes uses a direct sum over the small box instead. Its largest intermediate coefficient within the product is bounded by $(8192+1)^3<2^{40}$.

In fact $\psi(p)$ counts sets with period $p$ and no period properly dividing $p$. Among the periods dividing $g\le m$ there is a unique smallest one when $g$ is present. Two incomparable divisors are at most $m/2$, so the overlap rule forces their gcd. A multiple of a period is itself a period when within range. Thus the sets having period $g$ partition by the smallest divisor period, proving the inversion formula with nonnegative terms.

For the correction, expand back to ordered profiles. The correction for a fixed assignment is independent of the profile except for the required prefixes. If each positive prefix after the first satisfies $x_i+g\le m$ for the gcd $g$ of its predecessors, then the tuple forces its gcd. No correction is needed. Until the first failure a partial gcd one permits pruning the rest. A first failure also requires $x_i>m/2$. On the remaining tuples add the difference of the actual marked count and the initial gcd count, using the original multiplicity. The implementation checks the signed arithmetic in the divisor calculation and the nonnegative corrections.

## Storage and checks

[Export.cpp](Export.cpp) runs the same blocked recurrence as [compact.cpp](../../compact/compact.cpp). Before a block is released it writes its rows to three temporary files, separating orders zero through two, order three and the remaining orders. Each row has a byte width followed by the low bytes of its values in increasing length. The last file also gives the row index and length range. An eight-byte pad permits a final unaligned word read by copy. The reader validates the headers, widths, row boundaries and final offsets.

[Layout.hpp](Layout.hpp) and [Archive.hpp](Archive.hpp) use the row inequalities to enumerate legal pairs and triples. [Deep.hpp](Deep.hpp) reconstructs the deeper index by starting with the empty suffix and adding heads, one level at a time. If $K$ is the largest possible length for a suffix whose first two entries are $a,b$ (zero when absent), its children have heads from $a+b+1$ through $\lfloor(K-2)/3\rfloor$. These are consecutive in the next level. One offset per suffix suffices to add a head. The index arithmetic uses unsigned 32-bit residues with checks on the full index range.

Run from the `shape` directory with Python 3.11 or newer, g++ with C++20 and OpenMP, on a little-endian 64-bit Linux system. Keep assertions enabled.

```sh
python3 -B marks/verify.py
python3 -B marks/verify.py --sample --sanitize --jobs 2
python3 -B marks/verify.py --run --jobs 5 --save work/marked
```

The short check reads all the recorded totals and verifies the extrema. The sample creates an archive at 512, checks [the reader](Test.cpp) against the in-memory recurrence, reproduces the ordered counts using the signed series, and checks six other series directly from binary words. For steps 16 through 64 it compares all 50,176 entries through length 1024 to the [triangular calculation](../spectrum/Starts.cpp).

Use a new directory for a full run. The output includes the archive, its input for the bridge calculation, and the two compact tables, which must agree byte for byte. Use `--export` instead of `--run` to stop after creating and checking the archive. With `--run --archive work/marked` a separate new run can reuse the checked archive.
