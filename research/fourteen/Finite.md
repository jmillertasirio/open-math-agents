# Checking the 79 exceptions

All the computations here use nonnegative indices and positive practical summands. The first 100 billion inputs were checked by two C++ programs. They share no code. The exact table through the original cutoff of 100 million can also be verified entirely in Lean.

## Finite Lean certificates

[certificates.py](certificates.py) generates [Evidence.lean](Evidence.lean). It visits divisors in ascending order and maintains the largest initial interval of subset sums. If the current interval is $[0,v]$, the next divisor $d$ extends it to $[0,v+d]$ exactly when $d\le v+1$. Otherwise no subsequent divisor can fill the gap at $v+1$. A practical number is detected as soon as the interval reaches the number. This calculation proposes the table. Its correctness is not needed by the Lean kernel.

[Listed.lean](Listed.lean) proves the two directions separately.

* For each listed $n$ and each $k$ with $U(k)<n$, the certificate supplies an integer $g\le p=n-U(k)$ for which the sum of **all** divisors of $p$ at most $g$ is less than $g$. No subset sums to $g$. There are 1584 such certificates. The list termination test checks that no further $k$ can work.
* For the 106799 unlisted positive integers through 106878, 49 triples $(a,b,c)$ suffice. Put $z=2^a3^b$ and $m=zc$. The checks include $a\ge1$, $c\ge1$, $c\le \sigma(z)+1$ and $\gcd(z,c)=1$. Thus $m$ is practical and $\sigma(m)=\sigma(z)\sigma(c)$. The kernel marks positive multiples $mj$ with $j\le\sigma(m)+1$, along with the practical number 1. It shifts the resulting bits by $U(k)$ for $0\le k<134$. The union of the hits and the listed positions covers every positive position through 106878. Soundness only needs every marked position to be valid.

The result is **exact_table**. It includes the end points. In [Assembly.lean](Assembly.lean), **exact_through** extends the result to $10^8$ using the [earlier proof](../../proofs/oeis-a373617.R1.H1.lean).

## Two searches through 100 billion

### Increasing prime powers

[Sweep.cpp](Sweep.cpp) generates practical integers up to a given inclusive bound by adjoining increasing prime powers. Begin at $m=1$, $\sigma=1$. The next prime $p$ must exceed the previous prime and satisfy $p\le\sigma+1$. Append each $p^a$ within the bound, updating the weight to $\sigma(1+p+\cdots+p^a)$.

Sufficiency follows by multiplying first by $p$ and then by further copies of $p$. For necessity, if the next prime exceeds $\sigma(m)+1$, every divisor outside the previous prime-power product is at least that prime. The old divisors cannot sum to $\sigma(m)+1$. Unique factorization gives each practical integer once. The prime sieve is long enough because $\sigma(m)+1\le 50m$ in this range by the harmonic sum bound, so a prime that can still be adjoined satisfies $p^2\le 50N$.

The bit at position $j$ represents $2j$. For $n=2t+h$, $h=0,1$, the only possible indices for an even practical summand have $k\equiv h\pmod2$. The test reads the bit for $t-\lfloor U(k)/2\rfloor$. The sole odd practical summand 1 is considered separately. Each word skips all further shifts once its valid positions are covered.

| Inclusive limit | Practical integers including 1 | Exceptions |
| ---: | ---: | ---: |
| $10^8$ | 7266286 | 79 |
| $10^9$ | 64782731 | 79 |
| $10^{10}$ | 582798892 | 79 |
| $10^{11}$ | 5283879886 | 79 |

Through $10^{11}$ exactly five inputs need the practical summand 1. Among all the other represented inputs the largest least index with an even practical summand is 1834 for even inputs and 1709 for odd inputs. The first occurrences are 25810839862 and 64428505913.

### Divisor sums in intervals

[Cover.cpp](Cover.cpp) uses a separate calculation of sorted divisors. Among numbers through 524288 it finds 53742 practical seeds, including 1. For each seed $m$ it marks the multiples $mt$ with $1\le t\le\sigma(m)+1$. This is a sufficient subset of the practical numbers.

The program handles intervals of $2^{26}$ consecutive inputs. It stores one bit per integer in reverse order, with overlap sufficient for all indices through 2048. The shifts come from $U(0)=0$ and $U(k+1)-U(k)=12k+1$. This method does not split by parity. All 1514 uncovered inputs receive a direct test of successive $n-U(k)$ by sorted divisors until a representation is found or the index has passed the input.

Both methods wrote the same 79 lines, including the same order, as the [OEIS b-file](https://oeis.org/A373617/b373617.txt) retrieved on 17 December 2026. The SHA-256 of the two-column output with LF line endings is

```text
272e06b616304c564f7366759b679d82d3456ec1ba5d07bc7d5a1ba0a99519a5
```

These two searches are computational evidence above $10^8$. They do not supply a kernel proof for that extension.

## Checking an individual witness

The search in [witness.py](witness.py) returns $(a,b,c,q,k)$ with $p=2^a3^bcq$ and $n=p+U(k)$. [Witness.lean](Witness.lean) proves that the stated bounds and one gcd calculation suffice for a certificate. The base can also be 1. [Samples.lean](Samples.lean) checks twelve examples.

For a smooth modulus $z$, the search solves $U(x)\equiv n\bmod z$ by Newton iteration. The derivative $12x-5$ is invertible. If $h$ is the correction, the new error is congruent to $6h^2$. Thus each step increases precision at both 2 and 3. A root modulo $c$ coprime to $z$ can be combined with this solution. In each resulting class the last index below $K$ minimizes the positive summand. These choices affect the speed of finding a certificate. The certificate checker only uses the displayed integers.

With the default search parameters every positive input through 106878 outside the list produces a witness. Beyond the tested range, a failed search under a chosen limit is inconclusive.
