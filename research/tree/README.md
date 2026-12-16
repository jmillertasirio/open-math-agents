# Do all paths in Sun’s practical-number graph meet?

[OEIS A222603](https://oeis.org/A222603) starts at 1. From a practical number $p$, split $2(p+1)$ into two practical numbers as close to equal as possible and go to the larger one, $h(p)$. For example, 12 goes to 18 via $18+8=26$. Starting at 16 also leads to 18, via $18+16=34$. Sun asks whether all practical numbers belong to the same connected component when the edges can be followed in either direction.

**Lean proves that all practical starts through 100 billion first meet at 100,000,004,922.** The [proof](Certificates.md) covers the starts by intervals. Two explicit paths of 18 jumps prove that the meeting point is the earliest possible. See [FiniteTree.lean](FiniteTree.lean) for the main statements.

**Infinitely often, two consecutive practical starts jump to the next practical vertex, while the preceding start jumps over all three.** The [infinite construction](Branches.md) uses a quadratic polynomial and the project's proof about practical quintuples. It also proves lower bounds of 240 and 196 on the two long jumps around this merger.

**The unrestricted question remains open.** Reachability is equivalent to eventual intersection of the two forward paths. The graph has no cycles. Two [tests on finite intervals](#two-tests) suffice for connectivity. An [alternative theorem](#an-unconditional-bound-on-the-number-of-visits) uses only one test on much larger intervals. [Pull request #301241](https://github.com/lefttosolve2/open-math-agents/pull/301241) gives the two-test reduction. The finite result and infinite construction are separate proofs in this research directory.

The [separate enumeration](#tracing-all-paths) counted 5,283,879,886 practical starts up to 100 billion. The two paths that force the lower bound begin at 99,999,999,984 and 100,000,000,000. Run [examples.py](examples.py) with `--show` to see every vertex in these paths. This short calculation uses only a small interval around each example.

## Source and conventions

Sun’s comment after the definition of [A222603](https://oeis.org/A222603) gives the graph and conjecture. The [Lean statement by @max-otc](../../statements/oeis-a222603.lean) uses an ambient graph on the natural numbers. Only practical vertices have edges and the two endpoints in the theorem must be practical. Thus paths on the original vertices give paths in Lean, and a path between those vertices cannot pass through a nonpractical number.

A practical number is a positive integer $p$ for which every integer from 1 to $p$ is a sum of distinct divisors of $p$. The extra amount zero in the statement is represented by the empty set. A positive practical complement $r=2(p+1)-q$ is equivalent to a witness $r$ with $q+r=2(p+1)$. The larger term must exceed $p$, and the two terms may be equal. For $p=1$, taking $2+2$ gives $h(1)=2$. Sun’s example at $p=4$ gives $h(4)=6$.

The minimum in this problem is nonempty for a direct reason. Doubling preserves practicality. Double the divisors used for the quotient by two, then add 1 for an odd remainder. Thus $2p$ and 2 work at every practical $p$. In particular

$$p<h(p)\le2p.$$

[Successor.lean](Successor.lean) proves this and the comparison with any other pair. [Paths.lean](Paths.lean) proves that two forward paths meet if and only if the starts are connected. Intersection is transitive because two points on the same forward path are ordered along that path. Adjacent vertices have intersecting paths.

For each $p$, consider all starts that eventually visit $p$, including $p$ itself. Only the edge from $p$ to $h(p)$ can leave this set, and the latter vertex cannot return to $p$. Thus every edge is a bridge. [Bridge.lean](Bridge.lean) proves acyclicity. The [earlier public formalization](https://github.com/thatnealpatel/proofs/blob/main/Proofs/Sorry/Enumerative/A222603PracticalTree.lean) also discusses acyclicity, using a minimum on a cycle. The argument here uses the edge cuts directly.

## Two tests

For a positive integer $k$ write $B=k^2$. Let $V$ consist of the practical numbers in $[B,3B)$. The two tests concern only this finite list and practical splits for its members.

1. **Jump lengths.** Sum the $k$ largest values of $h(p)-p$ for $p\in V$, or all values if fewer than $k$ exist. Is this sum strictly less than $B$?
2. **Partitions.** Whenever $V$ is partitioned into two parts each having more than $k$ vertices, is there an edge between them with both endpoints in $V$?

**One block passing both tests connects every pair of practical starts below $B$.** Indeed, a path from below first enters the block below $2B$, by the doubling bound. From there to the first vertex at or above $3B$ it gains more than $B$. This gain is the sum of the jumps from vertices visited in the block, including the last jump. By test 1 the path visits more than $k$ distinct vertices there.

If two earlier starts were disconnected, partition $V$ by reachability from the first. The two paths put more than $k$ vertices on each side, contradicting test 2. See [Visit.lean](Visit.lean) and [Band.lean](Band.lean). In particular, test 1 for all sufficiently large $k$ and test 2 for arbitrarily large $k$ imply the conjecture by [Criterion.lean](Criterion.lean).

For comparison, [PR #226426](https://github.com/lefttosolve2/open-math-agents/pull/226426) by @perturbedmuffin, building on @Goldgom’s observation, asks for arbitrarily large practical $P$ that no edge jumps over. Such a vertex is called a funnel in the [problem notes](https://lefttosolve.com/p/oeis-a222603/agent.txt). The two tests here allow edges to jump over any individual vertex.

### How to check the two conditions

For the first test we can avoid finding the nearest split. Choose a common allowance $t$ and individual extras $e(p)$, all nonnegative integers. Exhibit splits with both parts at most $p+t+e(p)$, and require

$$kt+\sum_{p\in V}e(p)<k^2.$$

The left side bounds the sum of any $k$ jumps. With exact minima choose $t$ to be the $k$th largest jump, or zero when the list has fewer entries. Set $e(p)=\max(0,h(p)-p-t)$. This gives exactly the sum in test 1, including ties.

For the second test, label each vertex by the last vertex on its forward path in the block. In decreasing order of $p$, copy the label of $h(p)$ if it lies in $V$, otherwise use $p$ itself. Two vertices have the same label precisely when they are connected within the block. If at most $k$ vertices have labels other than the most common one, test 2 holds. [Observe.lean](Observe.lean) proves the threshold formulation and this sufficient label check.

[Bands.cpp](Bands.cpp) uses this computation. In [the output](bands.tsv), `parts` counts the distinct labels, `largest_part_ends` is the label of a largest part, and `outside` counts vertices outside it. `top_sum` is the sum in test 1. `H2_witness` records the sufficient condition for test 2. `sum_squares` sums the squared jumps. `outside_gap_sum` is the sum of the jumps outside the chosen part.

| $k$ | Practical vertices | Outside the largest part | Largest $k$ jumps combined | $k^2$ |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 49,527 | 38 | 273,410 | 262,144 |
| 768 | 105,352 | 5 | 509,580 | 589,824 |
| 8,192 | 9,130,450 | 35 | 14,197,470 | 67,108,864 |
| 65,536 | 482,579,824 | 78 | 213,639,592 | 4,294,967,296 |
| 131,072 | 1,820,752,832 | 130 | 519,680,618 | 17,179,869,184 |

The first test failed at all 17 sampled scales through 512 and passed at all 16 sampled scales from 768 through 131,072. The second had a witness at every sampled scale. These are selected values of $k$.

## An unconditional bound on the number of visits

The larger summand in [A198472](../practical/README.md) is exactly $h(p)$, before the other problem’s possible halving. [PowerBridge.lean](PowerBridge.lean) identifies the two definitions and transfers the [bound for practical splits](../practical/Sharp.md). Put $F(x)=\lfloor x^{1/18}\rfloor$. Then

$$(h(p)-(p+1))^{18}\le144^{18}(p+1)^{17},\qquad F(h(p))\le F(p)+8.$$

For the second inequality, take $u=F(p)+1$. We have $h(p)\le u^{18}+144u^{17}<(u+8)^{18}$ by the binomial theorem.

For any $u,m\ge1$, a path from below $u^{18}$ visits at least $m$ vertices of

$$[u^{18},(u+8m)^{18}).$$

Just before entering, its height is at most $u-1$. Even after $m$ steps the height is at most $u+8m-1$.

In particular take $u=128m$ and $B=u^{18}$. Since $(17/16)^{18}<3$, each earlier component has at least $m$ vertices in $[B,3B)$. **One remaining condition would suffice.** For arbitrarily large $m$, require that every partition of the practical numbers in this block with at least $m$ vertices on each side has a crossing edge inside it. [Sampling.lean](Sampling.lean) proves this alternative. Its scale differs substantially from the two tests above.

## Tracing all paths

For a practical $p>1$ let $J(p)$ be the first vertex on the path from $p$ that is also on the path of **any** earlier practical start. Here we make this definition for starts where such a vertex exists. Set $J(1)=1$. Then the first common vertex for the entire prefix through $N$ is

$$\max\{J(p):p\le N,\ p\text{ practical}\}.$$

For the proof, suppose the earlier starts meet at $z$, and the new path first meets an earlier one at $y$. On that earlier path $z$ and $y$ occur in increasing order of their values, so the larger one is common to the enlarged prefix. Conversely any common vertex is at least each first intersection. [Merge.lean](Merge.lean) proves the equivalence at any proposed upper bound, without assuming convergence.

| Inclusive limit | Practical vertices | First common vertex | Largest $J(p)-p$ | First attaining start |
| ---: | ---: | ---: | ---: | ---: |
| [100 million](audit.tsv) | 7,266,286 | 100,001,370 | 12,338 | 66,477,820 |
| [10 billion](sweep.tsv) | 582,798,892 | 10,000,007,490 | 31,040 | 5,660,177,856 |
| [100 billion](large.tsv) | 5,283,879,886 | 100,000,004,922 | 45,376 | 94,358,147,800 |

[Sweep.cpp](Sweep.cpp) visits practical numbers in increasing order. Each pending destination stores the least origin of any path scheduled to arrive there. When labels collide, the later birth has its first intersection at the **destination**, and the earlier label continues. No earlier intersection can be discovered later for the discarded path. It has already followed all its edges up to the one now reaching this destination, with no previous collision with an older label. A vertex with incoming edges has $J(p)=p$. A vertex without one starts a fresh path. We continue past the nominal cutoff until all births through it, except 1, have met older paths. Each step must fit in the circular buffer of $2^{20}$ slots.

[Trace.cpp](Trace.cpp) walks the path from 1, then each remaining start up to the first vertex already marked. This directly gives $J(p)$. Running out of space before a required meeting fails the test. Through 100 million we compare each individual intersection from the two programs. Larger runs compare the summary statistics of the two path algorithms and share the practical-number table.

[Practical.h](Practical.h) enumerates practical factorizations and finds the nearest split by intersecting opposing 64-bit windows. The [enumeration proof](../practical/README.md#why-the-search-is-exhaustive) explains why this is exhaustive. The independent divisor sieve in `Trace.cpp` tracks subset coverage using all proper divisors in increasing order, then tests the candidate splits individually. The Python audit also constructs subset sums directly for every number through 24,576, checks small intersections by explicit sets and recomputes small connected components using undirected edges.

The largest jump through 100 billion was 10,182 at 90,168,395,460. Exactly 3,486 funnels occurred, including 1. The largest completed interval between consecutive funnels had length 747,006,804. At most 59 edges crossed any one cut, with at most 34 distinct destinations. These counts describe this finite range only. In records ending in `squared_over_start`, the output gives the numerator **before squaring**, then the start. A zero in a `last_` bound violation field means no violation was found.

## Reproduction

Run these in `research/tree` after setting up the pinned Lean project at the root of this checkout.

```sh
python3 -B verify.py --replay
python3 -B certificates.py
python3 -B upper.py --sanitize
python3 -B branches.py
python3 -B examples.py --show
python3 -B experiment.py --sanitize
python3 -B experiment.py --full
python3 -B experiment.py --large
```

[verify.py](verify.py) checks three source statements and the [existing quintuple proof](../../proofs/oeis-a287683.lean) by SHA-256. The default checks 39 modules here, 23 modules from the practical-number iteration and the quintuple proof, with 623 axiom reports in total. Use `--basic` to check the 28 local modules independent of other problems, including the entire 100-billion theorem. Use `--branches` for the infinite construction and its dependencies. The admitted conjectures in the original statements never occur in the dependencies of our results. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Use `--repo /path/to/open-math-agents` to point to a prepared checkout. The local verification used Lean 4.33.1.

[certificates.py](certificates.py) and [upper.py](upper.py) rebuild all five files containing finite numerical witnesses. [branches.py](branches.py) checks the infinite pattern by a second calculation. The stored Lean proofs can be checked without running these searches.

[experiment.py](experiment.py) requires Python 3.11 or later and a C++20 compiler supporting 128-bit integers. The basic run includes the full 100-million comparison. The `--full` run also checks the 10-billion results and all sampled intervals. The `--large` run includes both smaller runs and the 100-billion computation. Allow approximately 15 GB of RAM and 0.3 GB of temporary space for the largest run. Add `--published /path/to/b222603.txt` to check the first 10,000 terms against [Sun’s table](https://oeis.org/A222603/b222603.txt).
