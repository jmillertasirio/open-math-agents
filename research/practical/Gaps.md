# Large gaps and the two branches of Sun’s iteration

In [A198472](https://oeis.org/A198472) write $q(n)$ for the larger term of the closest practical split of $2(n+1)$. The next state $a(n)$ is $q(n)/2$ when $4\mid q(n)$, and $q(n)$ otherwise. Call $q(n)-n$ the gap. It measures the distance to the larger summand before deciding whether to halve.

## Results

1. **Even starts with either outcome.** Fix $k\ge2$ and $H\ge0$. In every sufficiently large interval $(N,2N]$ there are two even starts with gap exactly $3^k+1$. One rises, the other halves. In both examples $q(a(n))-a(n)>H$. This is [prescribed](Prescribed.lean).
2. **Gaps on the rising residue class.** For any $H$, every sufficiently large $(N,2N]$ contains a practical $p\equiv6\bmod12$ with $q(p)-p>H$. The construction places $p$ within $O_H(\sqrt N)$ of $N$. One can also take $H$ of order $\log N/\log\log N$ if one uses the whole interval. See [GapStarts.lean](GapStarts.lean) and [GapRate.lean](GapRate.lean).
3. **Long rises in one orbit.** If an orbit from $m\in[4,N]$ reaches $3N/2$, then it has made many actual long rises by the first crossing. Write $V=\lfloor N^{1/18}\rfloor$. For every threshold $h\ge4$ satisfying the size condition below, at least $V/1\,160$ rises have length at least $h+2$. This allows intervening halvings. See [Travel.lean](Travel.lean).
4. **A least counterexample.** If the conjecture fails, its least counterexample $N$ has to cross $3N/2$ during a single initial run of strict rises. All the counts in part 3 apply to that same run. See [Passage.lean](Passage.lean).

Part 1 gives examples somewhere in each interval. Part 3 concerns rises along the same trajectory. None of the statements determines the branch after the first step in part 1, or proves convergence. A [separate construction](Runs.md) forces two exact rises, then a split gap of at least 1,586.

Here are four smaller illustrations, all with $k=2$ and next gap over 200. The [tests](test_gaps.py) enumerate the divisors of every integer through 68,000 and check each earlier candidate for the minimum.

| Start $n$ | $q(n)$ | $a(n)$ | $q(a(n))$ | $a(a(n))$ | Branches |
| ---: | ---: | ---: | ---: | ---: | --- |
| 18,440 | 18,450 | 18,450 | 18,774 | 18,774 | rise, rise |
| 33,128 | 33,138 | 33,138 | 33,536 | 16,768 | rise, halve |
| 33,470 | 33,480 | 16,740 | 16,952 | 8,476 | halve, halve |
| 33,974 | 33,984 | 16,992 | 17,298 | 17,298 | halve, rise |

## Excluding practical numbers by small divisors

Let $L(r)=r(1+\lfloor\log_2 r\rfloor)+1$ for $r\ge1$, and let $M(r)$ be the least common multiple of $1,\ldots,L(r)$. For $1\le d\le r$ the sum of all divisors of $d$ satisfies

$$
\sigma(d)=\sum_{j\mid d}d/j
\le \sum_{j=1}^r\lfloor r/j\rfloor < L(r).
$$

Each block $2^i\le j<2^{i+1}$ contributes at most $r$. This proves the strict inequality.

Suppose $x\ge L(r)$ and $|x-T|\le r$. If every divisor of $x$ up to $L(r)$ divides $T$ and $x\ne T$, each of those divisors divides $|x-T|$. Their sum is less than $L(r)$. No larger divisor can be used to make $L(r)$, so $x$ is not practical. This is [rigid](DivisorGap.lean).

In particular, at a multiple $T$ of $M(r)$ the only possible practical number in $[T-r,T+r]$ above the cutoff is $T$ itself. For a more flexible version, write $C$ for $M(r)$ stripped of all factors of three. Let $h=3^k$ and suppose $hC\mid T$. If $h\nmid x$, any divisor $j$ of $x$ up to $L(r)$ has its power of three dividing $h$ and its remaining part dividing $C$. Thus $j\mid T$. The same argument excludes $x$. As practical numbers above 1 are even, **every practical number in this interval is a multiple of $2h$** when $T-r\ge L(r)+2$. See [Isolated.lean](Isolated.lean).

## Prescribing the gap and the first branch

Use $h=3^k$ with $k\ge2$, $U=2h$, $r=U+H$, and $C,M=M(r)$ as above. A sufficient threshold in [Neighbors.lean](Neighbors.lean) is

$$N\ge (UM^2)^2+2(L(r)+r+2).$$

Choose $R=C2^e$ and $A=3^b$ with the least nonnegative exponents giving

$$
N<(UR)^2\le4N,\qquad N<(UA)^2\le9N.
$$

We have $2^e>C$, $b>0$ and $\gcd(R,A)=1$. Both $UR$ and $UA$ are practical. Indeed $UA=2\cdot3^{k+b}$ and $UR$ is obtained from $2^{e+1}3^k$ by multiplying by $C$. The [multiplier rule](Split.md#context) says that a practical $m$ remains practical on multiplication by any integer in $[1,2m]$. Consequently every positive multiple of either base up to $2N$ is practical. See [Seeds.lean](Seeds.lean) and [Centers.lean](Centers.lean).

For either sign $\epsilon\in\{1,-1\}$ choose
$$
X=URt,\qquad Rt\equiv-\epsilon\pmod A,\qquad N+U<X\le2N-U.
$$

This is possible because the spacing $URA$ is at most $6N/U\le N/3$ and $U^2\le N$. Then $Y=X+\epsilon U$ is a multiple of $UA$. The two numbers $X,Y$ are practical. They are neighbours since $hC\mid X$ and the entire interval of radius $r$ around $X$ contains only multiples of $U$ as practical numbers.

The even start $n=(X+Y)/2-1$ therefore has $q(n)=\max(X,Y)=n+1+h$. We have $4\mid X$ and $Y\equiv2\bmod4$. Thus the plus sign gives a rise to $Y$ and the minus sign gives a halving to $X/2$.

For the plus sign, $p=Y$ is a multiple of 3 within $U$ of $X$. If $q(p)\le p+H$, both summands of $2(p+1)$ would lie within $r$ of $X$, and hence both would be divisible by 3. This is impossible. For the minus sign, $p=X/2$ is itself a multiple of $hC$. The same exclusion argument applies around $X/2$ since the threshold ensures $X/2-r\ge L(r)+2$. This proves the asserted next gap on both branches.

The program [gaps.py](gaps.py) returns product certificates for both endpoints. It checks exclusions using the actual divisor sums at the small offsets. The test suite separately checks each skipped candidate for several of the large examples by directly finding a missing subset sum. These examples become large quickly. Even $k=2,H=10$ uses an 826-bit $N$ at the sufficient threshold. Use `--show` to print the starts in hexadecimal.

```sh
python3 -B gaps.py 2 10
python3 -B gaps.py 3 100
python3 -B -m unittest test_gaps test_construct
```

## Finding large gaps on practical inputs

For the second result let $r=H+6$, $M=M(r)$ and $C$ again be its part coprime to three. Take $N\ge144M^2$ and $S$ the smallest power of three with $S^2>N$. Then $S^2\le9N$ and $4SC\le N$. Put

$$
t=\lfloor N/(2SC)\rfloor+1,\qquad p=2S(Ct+v)
$$

where $1\le v\le C$ and $Sv\equiv3\pmod C$. Consequently

$$
N<p\le N+4SC\le2N,\qquad (p-N)^2\le144NM^2.
$$

The multiplier $Ct+v$ is at most $4S$, making $p$ practical. Also $3\mid p$, $C\mid p-6$ and $4\mid C$, giving $p\equiv6\bmod12$. Now $T=p-6$ is a multiple of $3C$. The exclusion argument with $h=3$ shows that every practical number within $r$ of $T$ is divisible by 3. No split of $2(p+1)$ can lie there, so $q(p)>p+H$.

[Modulus.lean](Modulus.lean) uses the Mathlib bound on Chebyshev's function $\psi$ to give
$$
\log M(r)=\psi(L(r))\le(\log4+4)L(r)\le 8(\log2)L(r).
$$

In particular $2^{16L(H+6)+8}\le N$ suffices. For $\ell=\lfloor\log_2 N\rfloor\ge328$ define
$$
b(N)=\left\lfloor\frac{\ell}{32(1+\lfloor\log_2\ell\rfloor)}\right\rfloor.
$$
With $H=\max(0,b(N)-6)$, [GapRate.lean](GapRate.lean) proves there is such a $p$ with $q(p)-p+6>b(N)$.

## Counting unavoidable long rises

Fix $h\ge4$, $D=M(h)$ and $D^2\le N$. For example whenever $\lfloor\log_2 N\rfloor\ge328$, [admissible](Passage.lean) allows any $h\in[4,b(N)]$. Define $B(x)=D\lfloor x/D\rfloor$.

If $x\ge4$ and $B(a(x))>B(x)$ then $a(x)>x$, so $a(x)$ is practical and congruent to 6 modulo 12. The positive multiple $T=B(a(x))$ of $D$ is divisible by 4. It cannot equal $a(x)$. By the small-divisor exclusion at $T$, this means $a(x)\ge T+h+1$. Since $x<T$, the rise is of size at least $h+2$.

Write $V=\lfloor N^{1/18}\rfloor$. For $x<2N$ the [power estimate](Sharp.md) implies

$$
V\max(a(x)-x,0)\le 144\cdot2N+V\le289 N.
$$

Here $x+1\le2N$ and $V\le N^{1/18}$. Also $VD\le N$ since $D^2\le N$. It follows from [Blocks.lean](Blocks.lean) that
$$
VB(a(x))\le VB(x)+290N\,\mathbf{1}_{a(x)\ge x+h+2}.
$$

Sum up to the first visit to $y\ge3N/2$, starting at $4\le m\le N$. The final block is greater than $y-D$ while the initial one is at most $N$. Since $4D\le D^2\le N$, the increase in block value is at least $N/4$. If $c$ counts the indicated long rises, we get $V\le1\,160c$ even if there were also decreases along the way.

An unbounded orbit would therefore make arbitrarily many rises above each fixed threshold. For a least counterexample $N$, the [verified base range](README.md#two-questions-sufficient-for-the-orbit-conjecture) gives $N\ge633$. It could never drop below $N$. At any $x$ before the first crossing of $3N/2$, a halving gives at most $2x/3<N$ by the [one-step bound](Scales.lean). Consequently there must be a crossing after at most $N$ steps of strict increase. The long rises required by the counting argument would all have to occur in that initial run.
