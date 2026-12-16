# Infinitely many mergers that another path skips

For **infinitely many** integers $Q$, the only practical numbers in the 50 positions from $Q-26$ through $Q+23$ are

$$Q-26,\quad Q-14,\quad Q-2,\quad Q.$$

Their next vertices in [Sun’s graph](https://oeis.org/A222603) satisfy

$$h(Q-26)\ge Q+214,\qquad h(Q-14)=h(Q-2)=Q,\qquad h(Q)\ge Q+196.$$

Thus two consecutive practical starts merge immediately. The start just before them skips both of those vertices and the vertex they share. This gives infinitely many vertices with at least two incoming edges. The construction leaves open whether the path that skipped the merger eventually meets the others.

[InfiniteBranches.lean](InfiniteBranches.lean) proves both the statement above every cutoff and the infinitude of the set of such $Q$.

## The choice of offsets

The two splits that must be available are

$$Q+(Q-26)=2((Q-14)+1),\qquad Q+(Q-2)=2((Q-2)+1).$$

The first split has a potential closer competitor using $Q-2$ and $Q-24$. Excluding $Q-24$ matters even though it is smaller than the starting point. The proof checks the complement as well as the candidate at each distance.

Set $Q=(m-1)(5m-2)$. Subtracting 2, 14 and 26 gives three more factorizations, with first factors $m$, $m+1$ and $m-3$. This lets us use four members of the same family of practical quintuples.

## Input from the quintuple theorem

The [existing project proof of A287683](../../proofs/oeis-a287683.lean) credits Astra/GPT for the argument and Opus/Claude for its formalization. It develops a construction from [Melfi’s 1999 paper](https://www.bdim.eu/item?fmt=pdf&id=BUMI_1999_8_2B_3_723_0#page=12). We use its actual sequence of exponents and the proved lemmas about their factors.

Write $m=3^{e_n}$, with $e_n$ given by the product of `Rec67.Iv` and the first component of `Rec67.seq n`. [Exponents.lean](Exponents.lean) verifies

$$e_{n+1}=e_n(1+180(e_n-1)),\qquad e_n\ge1000+n,$$

and the practicality of $2(m-3),2(m-1),2m,2(m+1)$. No general conjecture about simultaneous practical values is required.

## Exchanging a factor

We need a way to change the small divisors of a practical number.

**Lemma.** Suppose $aR$ and $b$ are practical, $a$ and $b$ are each coprime to $R$, and $\sigma(a)\le\sigma(b)$. Then $bR$ is practical. Here $\sigma$ is the sum of positive divisors.

To see this, first suppose $Mr$ is practical and $r>1$. There is a divisor $g>1$ of $r$ with $g\le\sigma(M)+1$. If $r$ itself is small enough we can take it. Otherwise $\sigma(M)+1$ is representable, and some divisor in the representation must fail to divide $M$. Its gcd with $r$ gives $g$.

Now take the largest divisor $d$ of $R$ for which $bd$ is practical, starting with $d=1$. If $d<R$, apply the preceding observation to $M=ad$ and $r=R/d$. We obtain

$$1<g\le\sigma(ad)+1=\sigma(a)\sigma(d)+1\le\sigma(bd)+1.$$

The practical multiplication lemma makes $bdg$ practical, contradicting maximality. This proves the claim. [Exchange.lean](Exchange.lean) contains both arguments.

## Four practical values of the quadratic

Take every index

$$n=10000+b\cdot10000!,\qquad b=0,1,2,\ldots.$$

The modular calculation below gives the remainders of $m$ modulo $128,832,8,12,72,252$ as $105,809,1,9,9,81$, respectively. Apply the exchange lemma in the first, third and fourth rows.

| Value | Factorization | $R$ | Replace $a$ by $b$ | Final multiplier |
| --- | --- | --- | --- | --- |
| $Q$ | $(m-1)(5m-2)$ | $(m-1)/8$ | $16\to104$ | $(5m-2)/13$ |
| $Q-2$ | $m(5m-7)$ | $m$ | keep 2 | $(5m-7)/2$ |
| $Q-14$ | $(m+1)(5m-12)$ | $(m+1)/2$ | $4\to6$ | $(5m-12)/3$ |
| $Q-26$ | $(m-3)(5m+8)$ | $(m-3)/6$ | $12\to42$ | $(5m+8)/7$ |

In each exchange row $aR$ is one of the practical inputs. For example, in the first row $R$ is 13 modulo 16 and 101 modulo 104, so both coprimality checks hold. The last multiplier is positive and at most $bR+1$. In the second row the divisors $m$ and $2m$ already give $\sigma(2m)\ge3m$, enough to allow the indicated multiplier. [QuadraticFamily.lean](QuadraticFamily.lean) proves all four rows.

## A finite calculation valid at every chosen index

For each $1\le i\le10000$, multiplication by 3 on the residues modulo $i$ enters a cycle after at most $i$ steps. Its period $d$ lies between 1 and $i$. We need $e_n$ only modulo $d$, since the exponent is already large enough to be on the cycle. The recurrence for $e_n$ also acts deterministically on the $d$ residues. After 10000 steps its period divides $10000!$. Hence $3^{e_n}$ has the same remainder modulo $i$ at every chosen index. [Cycles.lean](Cycles.lean) gives this argument without a coprimality requirement on 3 and $i$.

For a single calculation let $M$ be the least common multiple of 1 through 10000. Reduce the exponent recurrence modulo $M$, keeping representatives in $[M,2M)$. Then use modular squaring to find a representative of $m$. The proof checks the bound on the exponent size used for this calculation. See [ModularPowers.lean](ModularPowers.lean) and [ExampleResidue.lean](ExampleResidue.lean).

The remaining exclusions use only small divisors. For a candidate $x$, an amount $t\le10000$ with

$$\sum_{1\le d\le t,\ d\mid x}d<t\le x$$

makes $x$ nonpractical. No divisor greater than $t$ can occur in a representation of $t$. This test excludes 46 of the 50 positions. It also excludes at least one summand of every closer split at distances 1 through 239 from $Q-26$, 1 through 13 from $Q-14$, and 1 through 195 from $Q$. For $Q-2$, the only possibly closer value is odd and greater than 1.

[Obstruction.lean](Obstruction.lean) proves the test and [PatternChecks.lean](PatternChecks.lean) contains the numerical witnesses. The bounds 240 and 196 on the two long jumps are lower bounds. The next unexcluded candidates need not be practical.

## Checking the argument

```sh
python3 -B verify.py --branches --replay
python3 -B branches.py
```

The first command checks the Lean proof and its dependencies, including the project proof at the pinned revision. The second runs a separate modular calculation. It finds the two cycles for each modulus individually, checks the small factors, and reconstructs the exclusions for the interval and all 447 proposed distances.
