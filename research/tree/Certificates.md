# A common vertex for every practical start through 100 billion

Put $N=100{,}000{,}000{,}000$ and $T=N+4922$. The theorem [first_common](FiniteTree.lean) says that $T$ is the **least** vertex visited by every forward path starting at a practical $p\le N$. The two inequalities use quite different certificates. Both reduce to operations on natural numbers checked by the Lean kernel.

The [full enumeration](README.md#tracing-all-paths) counted 5,283,879,886 starts. The formal proof can skip that enumeration. It uses short lists of witnesses near the upper end of the interval.

## Why no earlier vertex works

The starts $N$ and $N-16$ have disjoint forward paths for 18 vertices each. The next vertex on each path is $T$. Here are the two paths with $N$ subtracted from every entry.

```text
  0  300  480  576 1346 1670 1934 2032 2060 2860 2924 3290 4060 4280 4360 4436 4874 4910 4922
-16  470  542 1024 1520 1634 1696 1838 2416 2570 2942 3014 3460 3728 3796 4202 4288 4460 4922
```

At every step from $p$ to $q$, the verifier proves practicality of $q$ and $2(p+1)-q$ and rejects every smaller choice above $p$. Every practical number above 1 is even, since representing 2 requires the divisor 2. For the even candidates $p+2j<q$, a digit selects a member of the proposed split and a divisor that proves its failure. [Skip.lean](Skip.lean) derives the exact minimum. [Trail.lean](Trail.lean) proves that the lists contain every earlier visited vertex. [Hundred.lean](Hundred.lean) supplies the data.

A second instance in [Delay.lean](Delay.lean) proves that 94,358,147,800 and 94,358,147,772 first meet at 94,358,193,176 after 130 and 151 jumps. This independently verifies the two paths. Maximality of the observed delay in the [table](large.tsv) remains a result of enumeration.

## Why all starts reach T

Induct downwards from $N$, which has the first path above. At $p<N$ it is enough to give **any** two practical numbers at most $N$ summing to $2(p+1)$. Then $p<h(p)\le N$, and induction applies. Any exceptional $p$ can instead carry its own path to $T$. [Border.lean](Border.lean) proves this induction.

For $2p\le N$ use the pair $(2p,2)$. For the remaining even $p<N$ write

$$k=(N-p)/2-1,\qquad 0\le k<N/4.$$

A convenient witness is a pair of nonnegative offsets $a+b=k$ for which both

$$u=N-4a,\qquad v=N-2-4b$$

are practical. Indeed, $u+v=2(p+1)$. [Offset.lean](Offset.lean) proves this bound and provides a way to concatenate whole intervals of certificates.

### One row for each remainder

Suppose $14{,}596{,}608\le k<N/4$. Write

$$k=47616+r+65536\ell,\qquad 0\le r<65536,\qquad \ell\ge222.$$

For each $r$ the proof gives a $j\le222$ making $v$ practical at $b=r+65536j$. This single choice works for **every** allowed $\ell$ in the row. Take $a=47616+65536(\ell-j)$. The other summand is then

$$u=2^{18}\big(381469-(\ell-j)\big).$$

The factor in parentheses lies between 1 and 381469. For $1\le s\le 2^{19}$, the product $2^{18}s$ is practical. To represent an amount, divide it by $s$, use the binary divisors of $2^{18}$ for the remainder and use $s$ times binary divisors for the quotient. All divisors used for the remainder are smaller than $s$. [Column.lean](Column.lean) proves the argument, and [Outer.lean](Outer.lean) checks 65,536 rows.

### Smaller intervals

Now write $k=a_0+r+Mq$, where $a_0$ is the remainder of $N/4$ modulo $M$ and $0\le r<M$. A bit mask marks indices $i$ where $u$ has been proved practical for $a=a_0+Mi$. For each $r$, choose shifts $j$ with $v$ practical for $b=r+Mj$. A bit at $i$ shifted by $j$ covers $q=i+j$. The union of the shifted masks must contain every bit in $[L,U)$. The result covers all $k$ in $[a_0+ML,a_0+MU)$.

| $M$ | $[L,U)$ | Interval of $k$ | Marked first summands | Shifts across all rows |
| ---: | ---: | ---: | ---: | ---: |
| 1024 | $[450,14254)$ | $[461312,14596608)$ | 10084 | 7154 |
| 128 | $[400,3604)$ | $[51200,461312)$ | 1964 | 1116 |
| 32 | $[450,1600)$ | $[14400,51200)$ | 707 | 332 |
| 8 | $[460,1800)$ | $[3680,14400)$ | 590 | 120 |
| 1 | $[1226,3680)$ | $[1226,3680)$ | 591 | 36 |

[Mark.lean](Mark.lean) and [Grid.lean](Grid.lean) justify the bit operations. In particular, a failed positive test contributes no bits. [Middle.lean](Middle.lean) checks the data.

### The last 1,226 positions

There are 1,105 more split witnesses, 101 proofs that the start is nonpractical, and 20 exceptions with certified paths to $T$. The paths share suffixes and use just 70 distinct steps. [Endpoints.lean](Endpoints.lean) checks all three types. Splits are sufficient on their own, even if the argument never decides whether the start is practical.

## What the digits mean

**Positive tests.** Let $m$ have distinct-divisor sums covering $[0,A]$. Start with $m=A=1$. For a base $r>0$ with $r\le A+1$ and $r\nmid m$, form $m r^e$. Its new coverage is $A(1+r+\cdots+r^e)$. To add a layer, combine the old sums from $m$ with $r$ times the sums from the preceding layer. The first set of divisors contains no multiples of $r$. The bound on $r$ prevents gaps between consecutive translates. See [DivisorCover.lean](DivisorCover.lean) and [Powers.lean](Powers.lean).

The [compact test](Compact.lean) stops early when the remaining multiplier can be used as one last layer. It checks the exact product and enough coverage. The base may be composite. Codes are read from the least significant byte. Values 1 through 31 specify a power of 2, and 33 through 63 specify a power of 3 after subtracting 32. Values 64 through 255 select odd bases $5,7,\ldots,387$ with exponent one. A zero byte inside a nonzero code introduces a longer entry with an exponent byte and two base bytes.

**Negative tests.** For a candidate $n=ab$ with $a>0$, compute $t=\sigma(a)+1$. [PairSum.lean](PairSum.lean) bounds the divisor sum by checking pairs only up to $\lfloor\sqrt a\rfloor$. If

$$t<b,\qquad \gcd\big(b,(\min(t,\lfloor\sqrt b\rfloor))!\big)=1,$$

then every divisor of $n$ at most $t$ divides $a$. Indeed a nontrivial common divisor with $b$ would either be within the tested range, or have a smaller complementary factor there. It cannot equal $b$ because $t<b$. Thus even the sum of all available divisors is too small to represent $t$. See [Rough.lean](Rough.lean) and [Failure.lean](Failure.lean).

## Reproduce the proof

Run these commands from this directory with a prepared project as described in the [main instructions](README.md#reproduction).

```sh
python3 -B verify.py --basic --replay
python3 -B certificates.py
python3 -B upper.py --sanitize
```

The first command checks the stored Lean proofs, including these finite results. The other commands independently regenerate the five files containing numerical witnesses and compare them with the saved versions. The scripts also accept `--out DIR` to write fresh copies. The upper-bound generator uses [Window.cpp](Window.cpp) to find candidate summands within 60 million of $N$. Only the certificates that the kernel accepts matter for the theorem.
