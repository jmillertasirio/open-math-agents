# Binary words with prescribed borders

This directory contains the Lean reduction [#283431](https://github.com/lefttosolve2/open-math-agents/pull/283431) of [OEIS A005434](https://oeis.org/A005434) and two independent ways to test its bounds. The [Left to Solve problem](https://lefttosolve.com/p/oeis-a005434) asks whether

$$a(n+1)-a(n)<a(n+13)-a(n+12)\qquad(n\ge1),$$

where $a(k)$ counts distinct sets of periods of length-$k$ binary words. Two words with the same set count once.

**[A proposed computer-assisted proof](shape/Argument.md) now covers every index.** Independent review is needed, particularly for the estimates and the computations outside Lean. The recurrence and the implication from the two proposed bounds hold at all lengths. The finite certificate verifies the inequality and both bounds in Lean for every $1\le n\le307$. It also proves $a(320)=10\,419\,223$. A separate C++ experiment tests the three inequalities through $n=2035$ and gives $a(2048)=1\,850\,650\,044\,012$.

A [blocked calculation](compact/README.md) tests the original inequality and both sufficient conditions through $n=8179$. It gives $a(8192)=213\,685\,862\,646\,078\,382$ and a final gap of 2,406,400,498,252.

A [signed formula proved in Lean](shape/Projection.md) gives the exact count by independent prefix choices for any length. Each step $d$ uses at most $\lfloor\log_2 d\rfloor$ choices per term. The proof identifies the exact coefficient whose positivity is equivalent to the conjecture at a given index.

A [further Lean proof](shape/Marked.md) verifies the recurrence when any number of weighted choices are already present. It bounds the loss when a calculation stops early, given cumulative bounds for the discarded choices. A [bound using prefix ranks](shape/Ranks.md) reduces those cumulative bounds to sums of binomial coefficients.

A [new table](shape/spectrum/README.md) separates steps 1 through 31 at every length through 8,192. The ratio of the four-term difference to the quarter-length count has a unique minimum of $7890/7729$ at $k=280$ in this finite range. [Sharp.lean](Sharp.lean) and the certificate prove both extrema through $k=320$. The stronger inequality $48G_a(k)\ge49a(\lfloor(k-1)/4\rfloor)$ fails by exactly one at $k=280$, and Lean proves that this disproves the stronger universal claim.

A [weighted calculation](compact/Weighted.md) gives the sum of the signs of proper borders at every length through 7,680. It assigns a positive sign to an even length and a negative sign to an odd length. At each length from 2 to 7,680 the sum is strictly between zero and the number of period sets.

A [discrete argument for large indices](shape/beyond/README.md) gives a second route to Rowland's inequality for $k\ge2^{96}$. A [sharper estimate for proper borders](shape/uniform/README.md) gives the exact starting point for another bound. Let $H(k)$ count even proper borders minus odd proper borders over the distinct period sets. Then the proposed inequality
$$\Phi(k/2)<H(k)<a(k)-\Phi(k/2),\qquad \Phi(x)=\sum_{j\ge0}\frac{x^j}{j!\,2^{\binom j2}},$$
holds at every $k\ge448$ and fails at 447.

A [supplement on progressions](shape/README.md) gives a different exact formula in Lean and an independent count through length 1,024. A [proposed proof for sufficiently large indices](shape/sign/README.md) uses mathematical estimates and two finite calculations on intervals. The [discrete estimates](shape/discrete/README.md), [intermediate calculation](shape/range/README.md) and [window bounds](shape/window/README.md) reach $k=n+13\ge2^{24}$. The [next six doublings](shape/bridge/README.md) and [calculation from 131,072](shape/near/README.md) bring the proposed cutoff down to $2^{17}$. The [comparison from 8,193](shape/bands/README.md) and [comparison from 53,249](shape/forest/README.md) join the exact test to this bound. The analytic estimates are separate from the Lean certificates.

The [Lean reduction for the fifth moment](shape/Tall.md) replaces a counting estimate for long lists by numerical inequalities. It proves that when the square of the number of gaps is at least 64 times the length, one run contains at least $31/32$ of all gaps on any nonempty legal list.

The [first fifteen steps](shape/marks/README.md) have exact counts through $k=16{,}384$. Separately, the [quarter-length comparison](shape/quarter/README.md) proposes $48G_a(k)>49a(\lfloor(k-1)/4\rfloor)$ for every $k\ge2^{29}$, with a larger factor of $9/8$ at odd arguments from $2^{24}$. These bounds need mathematical review.

## How the reduction works

A border is a length at which the prefix agrees with the suffix. We include the empty and full borders. A period $p$ corresponds to border $k-p$, so the change of representation preserves the count. Let $F(k,B)$ count distinct border sets containing all the marks in $B$. In particular $a(k)=F(k,\varnothing)$.

[Count.lean](Count.lean) is the exact file submitted in the reduction. Its `border_count` and `grouped` give the following rules.

1. $F(0,\varnothing)=1$. Requiring the full length as a mark changes nothing.
2. For a largest proper mark $k-p\ge k/2$, contract a period. The count becomes $F(k-p,B\cup\{k-2p\})$ where $B$ contains the remaining marks.
3. If all the marks are strictly below $k/2$, group by longest proper border. In the nonoverlapping range sum $F(m,B)$ over $0\le m<k/2$ with every mark at most $m$. To that sum add
   $$\sum_{1\le d\le k/2} M(\lfloor k/(2d)\rfloor)\,F(k-d,B\cup\{k-2d\}),$$
   where $M$ denotes the summatory Möbius function.

The binary alphabet matters. In the nonoverlapping range the proof constructs a word with the chosen longest proper border by padding with a constant bit. The two possible bits cannot both force an unwanted shorter period. In the overlapping range Möbius inversion isolates the least period. The theorem `unique` shows that the rules determine the answers on valid inputs.

When $B$ is empty, set $T(k,d)=F(d+(k\bmod d),\{k\bmod d\})$. Repeated contraction gives this expression for the marked term. Its coefficient is 1 for $k/4<d\le k/2$, and is zero for $k/6<d\le k/4$. Thus `bands` proves $a(k)=D(k)+R(k)$ for $k>0$, where

$$D(k)=\sum_{0\le m<k/2}a(m)+\sum_{k/4<d\le k/2}T(k,d),$$

$$R(k)=\sum_{1\le d\le k/6}M(\lfloor k/(2d)\rfloor)T(k,d).$$

The two hypotheses compare the change in each part to the same count at a quarter of the later starting length. Their slacks add to twice the gap in the conjecture. No monotonicity of the individual summands is assumed.

## Reading the results

In [results.tsv](results.tsv) the row index is the **word length** $k$. The first length is 1 and $a(0)=1$. Starting at $k=14$, each row tests the conjecture at $n=k-13$. Write

$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13),\qquad w=a(\lfloor(k-1)/4\rfloor).$$

| Field | Meaning | Required sign | Smallest observed value | First $n$ |
|---|---|---|---:|---:|
| `delta` | $a(k)-a(k-1)$ | | | |
| `gap` | $G_a(k)$ | positive | 4 | 3 |
| `H1_slack` | $2G_D(k)-w$ | positive | 5 | 3 |
| `H2_slack` | $2G_R(k)+w$ | nonnegative | 0 | 5 |

At $n=2035$ the gap is 225,214,163. The two slacks are 297,916,769 and 152,511,557. The zero second slack at $n=5$ precludes strengthening that hypothesis to a strict inequality at all lengths.

## Rebuild the formal result

Use this branch's repository at base [4d614dff](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). The prepared project uses Lean 4.33.1. Run `tools/oma.sh setup` from the repository root if needed. The scripts use Python 3.11 or later with only its standard library. From this directory run

```sh
python3 verify.py --limit 0
python3 verify.py
python3 verify.py --limit 307 --jobs 2 --budget 4600
```

The first command checks the general results. The default is a shorter end-to-end example through $n=27$. The full example is CPU and memory intensive. Allow several hours on a workstation and at least 12 GiB per simultaneous checker for the largest groups, in addition to the operating system. Use `--jobs 1` to minimize concurrent memory, or reduce `--budget` to split heavier checks into more parts. Generated files stay in a temporary directory.

* [generate.py](generate.py) supplies untrusted candidate values, an index and a proposed decomposition of the checks. The full run has 105,256 states in 8,020 rows. It splits 1,669 segments into 167 groups with the stated budget.
* [Check.lean](Check.lean) checks every referenced mask, interval, weight and recurrence value by kernel arithmetic. A row stores counts in 48-bit fields. The indexing function can be arbitrary because the checker compares the stored key with the requested one.
* [Sound.lean](Sound.lean) proves the meaning of a successful check by induction. [Chunks.lean](Chunks.lean) supports splitting long rows. [Bands.lean](Bands.lean) checks both bounds for any function obeying the recurrence.
* [verify.py](verify.py) pins the [statement file](../../statements/oeis-a005434.lean) by its SHA-256 digest. Lean warns when compiling the upstream problem placeholder. The audit checks that the resulting theorems use only `propext`, `Classical.choice` and `Quot.sound`. The generated conclusions are `PeriodCertificate.Example320.result`, `.both` and `.last` for the original comparisons and the last count. The new conclusions `.sharp`, `.at267` and `.tooLarge` check the sharp bounds, the exceptional gap and the failure of the stronger conjecture. An end-to-end run audits 17 declarations.

## Reproduce the numerical experiment

From this directory with a C++17 compiler supporting 128-bit integers, run

```sh
python3 crosscheck.py --results results.tsv
g++ -std=c++17 -O3 count.cpp -o count
./count 2048 > rerun.tsv
cmp results.tsv rerun.tsv
```

The C++ run used about 51 minutes on one core and about 4 GiB here. It evaluated 238,196,645 memoized states. The shorter test recompiles the program, compares all 1,140 pairs of required marks against direct enumeration of binary words through length 17, compares the Python and C++ counts and bands through length 269, and recomputes the displayed differences for the entire file. The longer tail is experimental. To compare the first 654 entries as well, save the [OEIS table](https://oeis.org/A005434/b005434.txt) separately and pass its path to `crosscheck.py` with `--oeis`.

The SHA-256 of `results.tsv` is `87f3a1b5e2f8e27520abbd1c7300c70e996584d0d177d5e95a3218f833eeb61a`.
