# Practical numbers and the orbit in A198472

[Sun's conjecture](https://oeis.org/A198472) asks whether every integer starting at 4 or higher eventually visits 4. A positive integer is [practical](https://oeis.org/A005153) when one can make every amount from 1 through that integer from distinct divisors. For instance 6 has divisors 1, 2, 3 and 6. To make 5 take 2 and 3.

Split $2(n+1)$ into two practical numbers as close to equal as possible. Call the larger one $q(n)$. If it is divisible by 4, halve it. Otherwise keep it. The resulting number is $a(n)$. For example at 20 the middle is 21 and the first eligible split is 24 and 18, giving 12. The orbit runs

$$20\to12\to18\to10\to8\to6\to4.$$

**Uniform bound.** Every positive even number $2z$ has two practical summands within $144\,z^{17/18}$ of $z$. This gives $q(n)=n+1+O(n^{17/18})$. The [proof and algorithm](Sharp.md) use a rational approximation to follow an exact modular inverse near the desired split. [Sharp.lean](Sharp.lean) proves the theorem. An [earlier proof](Split.md) with exponent $23/24$ introduces the quadratic inverse. The [constructor](construct.py) compares the two methods and returns a pair with certificates for both summands.

**Growth and halvings.** For $H(n)=\lfloor n^{1/18}\rfloor$, an orbit from $n$ stays below $(H(n)+9t+1)^{18}$ after $t$ steps. If its values never drop below $n>0$, it can have at most $243t/H(n)$ halvings in those steps. These estimates are proved in [Drift.lean](Drift.lean), [Sparse.lean](Sparse.lean) and [Obstruction.lean](Obstruction.lean).

**Exact gaps.** Fix $k\ge2$ and a desired distance $H$. Every sufficiently large interval $(N,2N]$ contains even starts with **both** possible outcomes at gap $q(n)-n=3^k+1$. In both examples the next gap exceeds $H$. The [proof and examples](Gaps.md) also give a lower bound on how many long rises an escaping orbit would need. [Prescribed.lean](Prescribed.lean) and [Passage.lean](Passage.lean) give the formal statements.

**Two consecutive rises.** Infinitely many even starts have $n\to n+6\to n+18$, followed by a split gap of at least 1,586 before the next halving test. For the first two steps, 36 gives the small example $36\to42\to54$. The [infinite family](Runs.md) uses three practical numbers at unequal spacings. [LongGap.lean](LongGap.lean) certifies the lower bound using small divisors.

**Orbit results.** The [Lean proofs](Barrier.lean) establish the conjecture through 632 and reduce the general case to two questions about finite intervals. The bound $3q(n)\le4n$ holds for every $n\ge633$. The [separate computation](results.tsv) verifies the orbit conjecture and both interval tests through ten billion. Neither interval test has a general proof here. The [upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/300347) contains the finite base case and reduction. The power bound and its consequences are additional research on this branch.

## Source and conventions

I checked the [Lean statement](../../statements/oeis-a198472.lean) by Sudharsan Rajendiran against the definition, comment and example of A198472. It uses finite sets of positive divisors and requires positivity explicitly. The inequality $x>n$ allows equality of the two summands. The other inequality $x<2(n+1)$ follows from positivity of the complement and avoids issues with subtraction of natural numbers. The set must be nonempty because the infimum of the empty set of naturals is 0 in Lean. The construction below supplies witnesses. Any practical integer greater than 1 is even because 2 has to be representable. Thus Sun's two branches exhaust the possibilities here. His $b(1)=m$ corresponds to zero applications at $m$. In particular starting at 4 succeeds immediately, even though the next two values are 6 and 4.

[Melfi's theorem](https://doi.org/10.1006/jnth.1996.0012) already ensures a practical split for every positive even integer. The extra issue here is a lower bound on **both** summands. Another contributor's [proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/257667) asks for at least 4 on both sides for even $n>4$, then for descent after a rise. The arguments here start from the definitions in the statement.

## Constructing a pair

Call $m>0$ ready when its divisors cover all sums below $2m$, including zero. This is equivalent to practicality. To make the extra sums, add $m$ to a sum below $m$, which cannot already use $m$.

If $1\le r\le 2m$ and $m$ is ready then $mr$ is ready. Write a target below $2mr$ as $rj+i$ with $i<r$ and $j<2m$. Represent $j$ using divisors of $m$ and scale them all by $r$. Represent $i$ using unscaled divisors of $m$. Every divisor in the first group is at least $r$ and every one in the second is at most $i$. All divide $mr$. There is no coprimality condition on $m,r$.

Take $z=n+1\ge16$, choose the largest power $A$ of 2 with $A^2\le z$, and the largest power $B$ of 3 below $A$. Thus $3\le B<A<3B$. Take $v$ in $[1,A]$ with $Bv\equiv z\pmod A$. This is possible by coprimality, using $A$ for the zero residue. Then

$$z=Au+Bv,\qquad 0<u<4A,\quad 0<v\le A<3B.$$

Indeed $Bv<A^2\le z<4A^2$. Repeated use of the scaling rule, starting from 1, makes $2A$ and $2B$ ready. One more use gives a split $2Au+2Bv=2z$ into practical summands, each at least $2B$. Small inputs are handled separately.

More precisely [Pair.lean](Pair.lean) gives summands $x,y$ with $x^2>z$ and $9y^2>z$ when $z\ge16$. For $7\le z<16$ use $A=2$, $B=3$ in the same construction. Then $Bv\le6<z$ and $u<8$. For $z=6$ use $6+6$. Thus at **every** $n\ge5$ both summands can be made at least 4. This proves the first hypothesis of [the other proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/257667) without the evenness restriction. At $n=4$ use $6+4$. Taking the minimum now gives $n<q(n)<2n$. The complete argument from the definition of practical numbers is in [Scale.lean](Scale.lean), [Pair.lean](Pair.lean) and [Balance.lean](Balance.lean).

## A bound for a single step

Here is a way of centering the same construction. Suppose $2A,2B$ are ready with $A,B>1$ coprime and
$$AB<z,\qquad z+AB\le8\min(A^2,B^2).$$
Let $t=\lfloor(z-AB)/(2B)\rfloor$. Among $t+1,\ldots,t+A$ there is a $v$ satisfying $Bv\equiv z\pmod A$. Then $2Bv$ lies between $z-AB$ and $z+AB$, as does $2Au=2z-2Bv$. Both numbers are positive. Since $u\le4A$ and $v\le4B$ the split is practical. This proves $q(n)\le n+1+AB$ at $z=n+1$.

To get $3q(n)\le4n$ for $n\ge633$, [Scales.lean](Scales.lean) uses the following choices. Each row meets the preceding conditions and $3AB+3\le n$.

| $n$ | $A$ | $B$ |
| ---: | ---: | ---: |
| 633 to 1,357 | 15 | 14 |
| 1,358 to 2,779 | 21 | 20 |
| 2,780 to 5,347 | 33 | 28 |
| 5,348 to 6,077 | 40 | 33 |

From 6,078 onward choose
$$
A\in\{32,44,52\}\,2^i,\qquad
B\in\{45,63,81,105\}\,3^j,
\qquad 3D^2+3\le n<6D^2\quad(D=A,B).
$$
For $A$ the three initial intervals cover $3075\le n<12300$. For higher inputs divide by four rounding down, make a choice, then double the denominator. The same reasoning works for $B$ on $6078\le n<54702$ and division by nine. All prime factors of $B$ are among $3,5,7$, while $A$ is coprime to 105. Each base gives a ready number after multiplication by two. These inequalities give $3AB+3\le n$ by comparison with the larger square, and $n+1+AB\le8D^2$ for either $D$.

## Two questions sufficient for the orbit conjecture

For $n\ge4$ a halving gives an even integer at least 4 and strictly below $n$. In the other branch $q(n)\equiv6\pmod{12}$. Indeed it is even and greater than 4. Representing 4 requires at least one of 3 or 4 among its divisors. The branch excludes 4, so 3 must divide it.

Let $P$ consist of practical integers at least 633 congruent to 6 modulo 12. A split at $x$ means two practical numbers with sum $2(x+1)$. The two questions are independent of the orbit.

1. **Close splits.** For every $x\in P$, can both summands be made at most $x+4\lfloor\sqrt{x}\rfloor$?
2. **Endpoints.** Given $p\in P$, can one choose $p\le b\le3p/2$ such that every $x\in P\cap[p,b]$ with $b<x+4\lfloor\sqrt{x}\rfloor$ has a split with both summands at most $b$?

Assume both statements. For $n\ge633$ either there is an immediate halving or $p=a(n)=q(n)\in P$. Choose the endpoint $b$ for $p$. For **every** $x\in P\cap[p,b]$ we have $q(x)\le b$, using the first bound away from the endpoint and the second near it. Also
$$2b\le3p\le4n.$$
Equality $3p=4n$ is impossible since $p\equiv2\pmod4$. Thus $b<2n$. Any further rise stays in this finite interval and increases the value strictly. At the first halving the result is at most $b/2<n$. This handles an arbitrary number of consecutive rises. [Barrier.lean](Barrier.lean) proves both this implication and the final induction down to 4.

For $5\le n\le632$, [Step.lean](Step.lean) and [Caps.lean](Caps.lean) use a finite version. For each row below and each $x$ either in $[l,h]$ or in $[l,b)$ with $x\equiv6\pmod{12}$ and $x\ne222$, exhibit a split below $b$ on both sides. We may exclude 222 from the second class because its divisors up to 13 sum to only 12. It is still tested as a starting value.

| $[l,h]$ | $b$ | $[l,h]$ | $b$ |
| --- | ---: | --- | ---: |
| 5–6 | 10 | 59–82 | 90 |
| 7–8 | 14 | 83–118 | 138 |
| 9–10 | 18 | 119–218 | 234 |
| 11–18 | 22 | 219–398 | 426 |
| 19–32 | 38 | 399–632 | 738 |
| 33–58 | 66 | | |

The checker tries 78 and multiples $mr$ with $1\le r\le2m$ for $m$ among $6,8,12,16,18,20,28,30,54,66$. The extra number $78=6\cdot13$ works because all remainders through 12 can be made from the divisors of 6. Every row satisfies $b\le2l$. As above, its rises stay below $b$ and the first halving lands below the initial value. The kernel checks the finite predicates with `decide +kernel`.

## Computational results

The [Left to Solve notes](https://lefttosolve.com/p/oeis-a198472/agent.txt) record @ilpoli's earlier search through 800 million and @brennanmceachran's exact description of increasing runs. [Split.md](Split.md) discusses the latter contributor's earlier asymptotic bound.

[Orbit.cpp](Orbit.cpp) checked the stronger statement that **the first halving lands below the start** for each integer from 5 to 10,000,000,000, inclusive. This implies eventual arrival at 4 by strong induction since a landing is at least 4. The code checks the first two steps from 4 separately. No cutoff is imposed at the largest starting value during a trajectory. The table extends one million beyond it. An exhausted table or a run reaching 256 rises would fail the check.

| Observation | Value | First start attaining it |
| --- | ---: | ---: |
| Most consecutive rises before the first halving | 22 | 2,333,134,072 |
| Largest $q(n)-n$ | 7,640 | 9,918,400,488 |
| Largest increase over a full run | 11,100 | 9,656,672,538 |
| Largest value visited before the halving | 10,000,002,366 | 9,999,999,942 |

For the longest example the first halving gives 1,166,570,200. The [results](results.tsv) include the full example and the distribution of the rise counts. Fields headed `P` in the orbit section include all practical starts congruent to 6 modulo 12 from 6 onward. The last section uses the cutoff 633 in the questions above.

The two questions were tested on 131,373,186 inputs. For close splits the greatest value of $(q(x)-x)^2/x$ was $12100/1122$. The check compares the integer difference directly with $4\lfloor\sqrt{x}\rfloor$. For the endpoint question we verified a stronger common bound on the entire interval. Sweep the closed intervals $[x,q(x)]$ for $x\in P$ in order of their left endpoints. While the next left endpoint is at most the current right endpoint, extend the latter to the larger right endpoint. If a component starts at $s$ and ends at $b$, every $p$ in that component has $q(x)\le b$ for each $x\in P\cap[p,b]$. It suffices to check $2b\le3s$ once. There were 1,945,767 components. The greatest ratio $b/s$ was $1280/1110$. The last component required checking 16 extra starts beyond the limit and ended at 10,000,000,880.

### Why the search is exhaustive

For a positive integer with increasing distinct prime divisors, let $m$ run over prefixes of its prime factorization including the full powers of the primes already taken. The next prime $p$ must be at most $1+\sigma(m)$, where $\sigma(m)$ is the sum of all divisors of $m$. Otherwise $\sigma(m)+1$ is too large for the divisors of $m$ and smaller than every other divisor. This proves necessity. For sufficiency, start with 1. If the divisors of $m$ cover the sums $0$ through $\sigma(m)$, the disjoint layers $p^i d$ for $d\mid m$ and $0\le i\le e$ cover all sums through $\sigma(mp^e)$. Each new layer has spacing $p^i$ and the preceding layers cover at least $p^i-1$ by the prime bound. This proves the criterion used to generate the table. At every node the code checks that the prime sieve covers every possible next prime.

Store a bit at index $i$ for a practical $2i$. Starting with $i=\lfloor n/2\rfloor+1$ and $j=n+1-i$, intersect the 64 bits increasing from $i$ with the 64 decreasing from $j$. The first common bit supplies the nearest pair. Positive practical numbers other than 1 are even, and a split using 1 in this even sum would require the other summand to be 1. Thus no eligible pair is skipped for $n\ge1$.

[Audit.cpp](Audit.cpp) independently examines every divisor in increasing order, tracking the interval of representable sums. If the next divisor exceeds the previous upper endpoint by more than one, later divisors cannot fill the gap. Otherwise extend the endpoint by this divisor. For $N$ it suffices to reach $N-1$ using proper divisors. The audit agrees with direct subset sums through 2,048, checks all even classifications through 101,000,000 against the prime enumeration and compares every nearest pair through 100,000,000 by a scalar search. See [the smaller results](audit.tsv). The first 10,000 outputs also agree with [Sun's table](https://oeis.org/A198472/b198472.txt).

## Reproduction

From this directory in a checkout of this branch, use a repository with the pinned Lean project set up. [verify.py](verify.py) checks the SHA-256 of the original statement, builds in a temporary directory and checks 207 axiom reports across 47 modules. The reference statement contains the open conjecture. No theorem here uses that admission. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The local run used Lean 4.33.1.

```sh
python3 -B verify.py --replay
python3 -B -m unittest test_construct test_gaps test_runs
python3 -B runs.py 0 --gap
python3 -B construct.py 21
python3 -B gaps.py 2 10
python3 -B experiment.py --sanitize
python3 -B experiment.py --jobs 2 --full
```

Use `--repo /path/to/open-math-agents` if the prepared repository is elsewhere. The numerical tests need Python 3.11 or later, GCC with C++20 and OpenMP, about 0.5 GB of temporary space and about 1.5 GB of RAM for the large run. To also check the OEIS data, add `--published /path/to/b198472.txt` to either invocation of [experiment.py](experiment.py). The numerical tables are separate from the Lean proofs.
