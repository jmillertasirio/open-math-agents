# The comparison at lengths 8,193 through 53,248

Let $A(k)$ be the number of distinct period sets of binary words of length $k$. We want a positive lower bound for
$$G_A(k)=A(k)-A(k-1)-A(k-12)+A(k-13).$$

Between [the direct calculation](../../compact/README.md) and [the comparison from 53,249](../forest/README.md), the possible losses are large enough to require a closer look at the individual terms. Here we keep the lengths in each arithmetic progression. For example, replacing a marked border by a bound that is off by one can reverse a sign. Keeping its exact residue can avoid this problem, even when the border length itself is known only approximately.

## 1. Generating the terms

Use the [gap list decomposition](../README.md) $A(k)=\sum T_d(k)$ at positive $k$, and write $G_d=G_{T_d}$. In the [independent expansion](../spectrum/README.md) each row of step $d$ has a signed multiplicity and a list of weights $a$ of sum $d-1$. With $F$ and $Q$ as in [the expansion rule](../forest/Expansion.md), the contribution before the multiplicity is
$$ [X^k]\,Q_{(d)} F(2d,a).$$
The marks are labelled. They can repeat and either endpoint is allowed. Call the step of a nonempty list in this $F$ its **inner step** $e$.

[diagram.py](diagram.py) generates nine sets of instructions for right endpoints $K$ of 16,384, 20,480, 24,576, 28,672, 32,768, 36,864, 40,960, 49,152 and 53,248. At each supported term it takes a whole histogram or expands with the specified cutoff. The leaf calculations use the [marked archive](../marks/README.md). [Exact.cpp](../forest/Exact.cpp) adds the exact pieces by outer step. [Loss.cpp](Loss.cpp) prices the omitted pieces with the running negative maximum and prefix ranks of [the expansion rule](../forest/Expansion.md). The usual comparison at one parity of a cell uses a common upper length $n$ but the exact pieces are evaluated **at each integer**.

## 2. Steps one through fifteen

At $k\le16384$ these fifteen contributions are [computed in full](../marks/README.md). For larger lengths use the following procedure.

For $d=1,\ldots,6,9,\ldots,15$ the exact part is reduced by two upper bounds. The first includes all omitted terms below the root and any whole rows omitted at the root. The second includes only remainders at root cutoffs. The latter can sometimes be made much smaller by using [the cap on the inner free gap](../ceiling/README.md). The minimum positive root cutoff $D$ suffices in that test. A root row evaluated in full contributes no remainder. Every row of the cap estimate is nonnegative, so it is safe to allow extra rows. Use only the smaller bound for this group. At even $k$ discard step one including its charges, since all its series have only odd powers.

At seven take the full histogram when $K\le28672$. Otherwise use the empty and $e=1$ terms exactly, bounding the loss on $e\ge2$ by [the forced estimate](../forest/Forced.md).

Through 49,152 use a refinement for step eight. Step eight has just the row $(1,2,4)$ of multiplicity one. Compute all terms at $e=2$. The four-mark term is
$$Q_{(8,32)}F(64,(1,2,4,16)).$$
Use a lower bound for this term from [the residue calculation](../blocks/README.md). Take all the other terms at $e=2$ exactly. Through 32,768 the empty and $e=1$ contributions are also exact. Reduce this combined lower bound by the estimate for $e\ge3$ alone. Above 32,768 use [the bound with the second step reserved](../forest/Forced.md), reducing the result by any negative part of our lower bound on $e=2$. To check this last rule, let $Y$ be the full contribution and $Z$ the part at $e=2$. At the requested argument the reserved estimate $U$ guarantees either $Y\ge -U$ or $Y-Z\ge -U$, since only the final forced estimate can exclude this part. If $Z\ge B$, both possibilities give $Y\ge -U+\min(0,B)$.

From 49,153 use only the whole loss estimate for step eight. At both seven and eight we may always take the better of the calculated lower bound and the negative of an upper price on the **whole** loss from the signed subset estimates. Every empty contribution with unit multiplicity here and below equals $[X^k]Q_{(d)}$.

## 3. Steps sixteen through sixty-four

First bound each **signed group**, meaning all rows of a fixed $d$ and fixed number $s$ of weights, with multiplicities.

* For the groups selected by `candidate` in [diagram.py](diagram.py) use the exact histograms with up to three marks. They fit the archive budget. In particular at steps 32 through 64 this takes up to three marks through 36,864 and up to two through 49,152. For the rest use the negative of [the signed upper price](../ceiling/README.md).
* The [residue jobs](../blocks/jobs.txt) supply additional lower bounds for whole groups. All rows in each such group have coefficient one. The program requires their full list of weights to match and compares each job against the [height bounds](../blocks/README.md).
* Through 49,152, at powers 16 and 32 the group with the largest possible $s$ has exactly the row $(1,2,4,\ldots,d/2)$ with multiplicity one. Treat inner step one by [the expansion rule](../forest/Expansion.md). Each subset $U$ of the labelled weights put on the full border leaves the complementary weights $b$ with path $(d,w)$, $w=2d-\sum_{i\in U}a_i$. There are no new marks from this free inner step. Thus the remaining series is $F(2w,b)$. Use the exact histograms through three marks, and the residue calculation for the rest. Add the empty term and subtract the [upper price on all forced lists](../forest/Forced.md). This gives another lower bound for the whole group.

Take the greatest available lower bound within each group and add over $s$. At selected lengths and steps we also run [Divide.cpp](../marks/Divide.cpp) for a complete step. Use its value in place of the lower bound and require that our bound had the correct direction at every overlap. The direct steps are listed in `DIRECT` in [verify.py](verify.py). These cover steps 16 through 27 to length 16,384, steps 28 through 31 and 33 through 47 to 18,432 and steps 49 through 63 to 12,288. Write $x_d$ for the result, which satisfies $G_d(k)\ge x_d$. Add $x_d$ directly for $16\le d\le31$.

## 4. Combining the rest

For a selected $L$, let $o_d\ge0$ bound the loss for step $d$ from lists with **outer** first free gap $P>L$. Use $O$ for such a bound on all $d\ge256$ combined. Take $c$ at least the number of lists with $P\le L$ at lengths $k-1$ and $k-12$ combined. The [capped calculations](../ceiling/README.md) give these three bounds. Then
$$\sum_{d\ge32}G_d(k)
  \ge \sum_{d=32}^{64}\max(x_d,-o_d)-\sum_{d=65}^{255}o_d-O-c.$$
Indeed, use the $x_d$ alternative on its chosen steps in full. On every other step, the parts with $P>L$ have been covered and the possible negative contributions with $P\le L$ are a subset of those paid for by $c$. This argument works for every choice of steps. We may take the best such bound across $L$ at each $k$. When $256(L+1)>n$ use $O=0$.

## 5. Saved comparisons

[collect.py](collect.py) performs the final additions and comparisons with integers. The upper prices have already been rounded up to integers. For each parity at each of 672 cells, [bounds.tsv](bounds.tsv) records the smallest computed lower bound (`units`) and where it occurs (`argmin`). Its `cap` is the selected $L$. The signed component columns are all in millionths of the common positive scale
$$ \left\lfloor\sum_{j=0}^{23}\frac{(K_0/8)^j}{j!\,2^{\binom j2}}\right\rfloor,$$
where $K_0$ is one less than the first length of the cell. The column `margin` rounds down after summation. The strict comparison uses the unscaled integer itself.

All 1,344 comparisons are strict. For each plan the following are the smallest margins in millionths, with the length at which each occurs. These are lower bounds. The actual minimum of the original difference need not be at one of these lengths.

| Last length | Even margin | At length | Odd margin | At length |
| ---: | ---: | ---: | ---: | ---: |
| 16,384 | 1,305,805 | 8,296 | 4,210,170 | 8,197 |
| 20,480 | 89,242 | 18,436 | 893,200 | 16,387 |
| 24,576 | 1,227,371 | 20,776 | 2,826,492 | 20,737 |
| 28,672 | 298,360 | 24,586 | 2,211,066 | 24,577 |
| 32,768 | 629,452 | 28,696 | 2,828,830 | 28,681 |
| 36,864 | 412,666 | 32,776 | 2,617,541 | 32,791 |
| 40,960 | 253,516 | 38,926 | 2,608,540 | 38,941 |
| 49,152 | 309,616 | 40,966 | 2,746,485 | 40,981 |
| 53,248 | 372,204 | 49,156 | 2,938,047 | 49,171 |

The smallest unscaled integer lower bound is 468,105,049,143. There are 33,384 histogram requests after merging identical keys and keeping the greatest requested length. Of these, 1,258 are already available from the longer interval.

## Reproduction

The short check uses Python 3.11 or later. It checks the saved arithmetic and rebuilds all nine plans. [test_plans.py](test_plans.py) restores every omitted branch directly on gap lists through length 128. This checks 72,064 step counts including the separate first inner steps.

```sh
python3 -B bands/verify.py
```

For a full run start in `shape` with [the archive and longer comparison](../forest/README.md) in `work/marked` and `work/forest`, respectively. Keep the same GCC and system conventions. The following commands additionally require the [residue](../blocks/README.md) and [cap](../ceiling/README.md) calculations.

```sh
python3 -B blocks/verify.py --jobs 4 --save work/blocks
python3 -B ceiling/verify.py --jobs 4 --forest work/forest --save work/ceiling
python3 -B bands/verify.py --jobs 4 --save work/bands --archive work/marked \
  --forest work/forest --blocks work/blocks --ceiling work/ceiling
```

These commands require substantial time and storage. Use `--only` with the names shown by `--help` to run stages separately. The plan stage takes a new directory, the later stages reuse it. The last stage checks the complete step columns against the triangular calculation through length 1,024 and all available [earlier step counts](../spectrum/README.md). It then reconstructs the entire comparison and checks agreement with the saved file.
