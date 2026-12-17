# Finite verification

The indices are nonnegative. The practical summand must be positive. In particular $1=1+U(0)$ works.

## The exact table in Lean

[certificates.py](certificates.py) produces [Evidence.lean](Evidence.lean). The proof in [Listed.lean](Listed.lean) checks both directions.

* Each proposed exception $n$ has a list of gaps. For every $k$ with $U(k)<n$ write $p=n-U(k)$. The corresponding gap $g$ satisfies $g\le p$ and the sum of **all** divisors of $p$ at most $g$ is below $g$. A sum using any larger divisor would already overshoot. Lean checks the end of each list using monotonicity of $U$. There are 1,230 gap witnesses in the 68 rows.
* For the other 105,644 positive inputs up to 105,712 the certificates use 49 quadruples $(a,b,c,e)$. Set $z=2^a3^b$ and $w=\sigma(z)$. If $a\ge1$ and $1\le c\le w+1$, then $zc^e q$ is a chain product for $1\le q\le c^e w+1$. Mark these products along with 1, shift by all $U(k)$ for $0\le k<154$, and combine with the 68 marked exceptions. Lean checks every positive position through 105,712. For instance $1\,358=2^2\cdot5^2\cdot13+U(4)$ and $5\,011=2^3\cdot5^2\cdot25+U(2)$.
* For the larger initial range we use a similar construction with $e=1$ on residue classes modulo powers of two. A bit position $i$ in class $r$ modulo $f$ means $fi+r$. Use only $k$ satisfying $U(k)\equiv r\bmod f$ and shift the bits representing multiples of $f$ by $\lfloor U(k)/f\rfloor$. Each marked position has a chain even when the seed list is incomplete.

| Inclusive input range | $f$ | Number of seeds |
| --- | ---: | ---: |
| 105,713 through 1,048,575 | 1 | 178 |
| 1,048,576 through 100,000,000 | 16 | 427 |
| 100,000,000 through 540,016,640 | 256 | 183 |
| 540,016,640 through 2,592,000,000 | 512 | 324 |

The intervals touch or overlap. **exact_through** establishes the equivalence between nonrepresentation and membership in the list through the last endpoint. See [Proof.md](Proof.md) for the further infinite progressions.

## Two exhaustive searches through 100 billion

These are computational checks. Their results are independent of the Lean certificates.

### Increasing prime powers

[Sweep.cpp](Sweep.cpp) extends the number 1 by prime powers in increasing order of primes. At product $m$, the next prime must be at most $\min(\lfloor N/m\rfloor,\sigma(m)+1)$. A power's divisor sum is accumulated by the update $s\gets ps+1$. The program verifies uniqueness of every marked number, the count of marked positions and that no prime range leaves its sieve. The choice of sieve size follows from $\sigma(m)/m\le 1+\log m<27$ for these inputs.

One bit represents each even summand. The program treats the practical number 1 separately and uses the parity pattern $0,1,1,0$ of $U(k)$ to select shifts. It checked 50 billion inputs of each parity against the 5,283,879,886 practical numbers including 1. For even summands the largest least working index encountered was 2,135 at 84,738,721,304 for an even input and 1,733 at 49,362,527,359 for an odd input. Input 1 was the only success needing summand 1.

### Divisors in order

[Cover.cpp](Cover.cpp) uses 53,742 practical seeds at most 524,288. For each integer, iterate its divisors in increasing order. If sums through $s$ are possible, the next divisor $d\le s+1$ extends the interval through $s+d$. A gap persists because all subsequent divisors are larger. For a seed $m$ the program marks all needed multiples $mj$ with $1\le j\le \sigma(m)+1$.

The search scans intervals of $2^{26}$ consecutive values with overlap sufficient for $0\le k\le2048$. It generates shifts from $U(0)=0$ and $U(k+1)-U(k)=9k+1$. For the 1,599 positions that remain after those shifts, it tests the positive candidates $n-U(k)$ by sorted divisors until a representation is found or the indices are exhausted.

Both programs wrote exactly the same 68 lines as the [OEIS b-file](https://oeis.org/A373615/b373615.txt). The SHA-256 digest of each output was `5793408bd3088c36219cc9a06d12165919e4abb5b71b47801189478fa4ac0641`.

[Census.cpp](Census.cpp) independently counts the seven-prime classes. It evaluates $U(2u)$ at every residue $u$ for each prime and counts the number of preimages. Scanning one joint period gives 30,228,601 classes with a simple root at a small prime. Of the remainder, 3,738,714 have a repeated root at a small prime and at least one larger split. Another 1,862,490 have two larger splits. This leaves the same 1,352,340 classes counted by [Count.lean](Count.lean).

## Finding one witness

[witness.py](witness.py) searches both index parities. The derivatives of $18x^2-7x$ and $18x^2+11x+1$ are units modulo powers of 2 and 3. Newton iteration leaves a quadratic error $18h^2$ for a correction $h$, so it lifts even from an arbitrary starting residue. Combine each smooth solution with a root modulo a coprime $c^e$. In each compatible index class, the largest $k$ with $U(k)<n$ minimizes the positive quotient. The final check only uses the product, the two size inequalities and the input signs. The search includes the summand 1.

The default search succeeded on all 105,644 representable inputs through 105,712. It also generated [13 examples](Samples.lean), including $10^{999}+105712$, for the soundness theorem in [Witness.lean](Witness.lean). A search failure on a new input is inconclusive.
