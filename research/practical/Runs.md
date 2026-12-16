# Two consecutive rises and a large gap

In [A198472](https://oeis.org/A198472), $q(n)$ is the larger term of the closest practical split of $2(n+1)$. The next state $a(n)$ is $q(n)$ if $4\nmid q(n)$ and $q(n)/2$ otherwise.

**Theorem.** Infinitely many $n\equiv12\pmod{24}$ satisfy

$$n\ \longrightarrow\ n+6\ \longrightarrow\ n+18,\qquad q(n+18)-(n+18)\ge1586.$$

The first two arrows specify the exact minima and the resulting states. The last inequality concerns the split before the halving test. It leaves the next branch open. See [TwoSteps.lean](TwoSteps.lean) and [LongGap.lean](LongGap.lean) for the formal statements. The [other gap construction](Gaps.md) allows an arbitrary lower bound after one step.

## Why these offsets work

For example, $36\to42\to54$. The splits are $32+42=74$ and $32+54=86$. They use the same lower summand.

More generally, take $p\ge40$ with $p\equiv18\pmod{24}$ and $p+2$ divisible by neither 5 nor 7. Require just three practical numbers

$$p-10,\qquad p,\qquad p+12.$$

Every practical number at least 4 has residue $0,4,6$ or $8$ modulo 12. Representing 2 forces evenness and representing 4 forces a divisor 3 or 4. Near the first midpoint $p-5$ the residues exclude every pair closer than $(p-10,p)$. Near $p+1$ the same test leaves only $(p,p+2)$ closer than $(p-10,p+12)$. But the only divisors of $p+2$ up to 8 are $1,2,4$. They sum to 7. This rules out the last competitor. Both winning upper terms are 2 modulo 4, so both are kept in full.

## Constructing the three practical numbers

For each $k\ge0$ take

$$x=9^{3^k},\qquad T=x^{35},\qquad p=(T+1)(17T-12),\qquad n=p-6.$$

The first $n$ already has 226 bits. This quadratic was chosen to make three factorizations work together. At $T=1,-1,0$ its values for $p$ are respectively $10,0,-12$. We get

$$p-10=(T-1)(17T+22),\qquad p=(T+1)(17T-12),\qquad p+12=T(17T+5).$$

We use the [multiplication rule](Scale.lean). A practical $m$ stays practical on multiplication by any integer from 1 through $2m$. The three starting products $T-1$, $3(T+1)$ and $2T$ are practical by the argument below.

Modulo 9240, $T$ starts at 3609, then stays at 4929 by cubing. These two residues give all the conditions on $p$ above and ensure that the multipliers in this table are integers.

| Start | Append in order | Result |
| --- | --- | --- |
| $T-1$ | $5$, then $(17T+22)/5$ | $p-10$ |
| $3(T+1)$ | $(17T-12)/3$ | $p$ |
| $2T$ | $11$, then $(17T+5)/22$ | $p+12$ |

Each factor is positive and at most twice the product so far. See [Triple.lean](Triple.lean).

### Why both signs survive cubing

The general idea of using cyclotomic factors for simultaneous practical numbers appears in [Melfi’s 1999 paper](https://www.bdim.eu/item?fmt=pdf&id=BUMI_1999_8_2B_3_723_0#page=12). The unequal offsets needed here lead to the following construction.

Starting with 1, one multiplication by 2 and repeated multiplications by 3 give $2T$. For the two sides [Initial.lean](Initial.lean) verifies these initial chains by multiplication alone.

```text
9^35 - 1
2 2 2 11 11 61 71 547 1093 2664097031 374857981681

3(9^35 + 1)
2 3 5 5 29 1181 16493 28596961 32839661 94373861
```

For $y=x$ or $-x$, put $F(u)=u^2+u+1$. Replacing $y$ by $y^3$ multiplies $|y^{35}-1|$ by $F(y^{35})$. This is too big for one multiplication step. Split it into

$$R=F(y^7)\Phi_{15}(y),\qquad S=\Phi_{105}(y).$$

[Two polynomial identities](Cyclotomic.lean) give $RS=F(y^{35})$ and $R F(y)=F(y^7)F(y^5)$. For $|u|\ge9$ we have $u^2/2\le F(u)\le2u^2$. Thus $x^{22}/8\le R\le8x^{22}$, in particular $x^{21}\le R\le x^{23}$.

Our current product is $m=c|y^{35}-1|$ for $c=1$ or 3, so $2m\ge x^{35}$. First $R\le2m$. Then

$$RS\le2x^{70}\le x^{35}R^2\le2mR^2,$$

so $S\le2mR$. Both multiplications are allowed. This proves the induction for $T-1$ and $3(T+1)$ simultaneously. See [Cofactor.lean](Cofactor.lean) and [Family.lean](Family.lean).

## How a finite check gives infinitely many long gaps

Set $z=p+12$, $R=12961$ and $k_0=24970$. We test the pairs

$$(z+d,\ z+2-d)\qquad (1\le d\le1585).$$

For each candidate pair the calculation finds one side and an integer $j\le R$ for which the sum of **all** divisors of that side up to $j$ is less than $j$. A larger divisor cannot help represent $j$. Since the candidates exceed $R$, the pair is impossible.

The actual $z$ at this index would be far too large to write down. Only residues modulo $1,\ldots,R$ are needed.

1. Compute $T$ by starting at $9^{35}$ and cubing $k_0$ times, reducing throughout modulo $M=\operatorname{lcm}(1,\ldots,R)$.
2. Use $M+(T(17T+5)\bmod M)$ in place of $z$. Adding $M$ keeps all subtractions positive.
3. Starting at $j=1$, test the two divisor sums until one side fails. [Scan.lean](Scan.lean) proves this test sound. The Lean kernel evaluates the test for all 1,585 pairs in [LongGap.lean](LongGap.lean).

Modulo any $1\le i\le R$, cubing on the $i$ residues enters a cycle by step $i$. Its length is at most $i$, hence divides $R!$. Thus every index $k_0+bR!$ for $b\ge0$ repeats all the needed residues. The corresponding starts grow without bound. [Periodic.lean](Periodic.lean) and [After.lean](After.lean) give this argument for general cutoffs.

## Independent checks

[The Python checker](runs.py) verifies the products and excludes skipped pairs by subset sums through 8. For the longer gap it works one divisor at a time, finding a cycle modulo each divisor. The largest missing sum it uses is 12,961. At gap 1,586 this particular test is inconclusive. The exact third gap remains unknown.

```sh
python3 -B runs.py 0 --show --gap
python3 -B -m unittest test_runs
```

The positional argument controls the example for the first two steps. Its bit length roughly triples with each increment. The optional gap test always uses index 24,970. Do not expand that index as the positional argument. See [the main instructions](README.md#reproduction) for the full Lean replay.
