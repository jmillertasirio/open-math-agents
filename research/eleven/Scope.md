# Scope of the 11-gonal problem

[OEIS A373615](https://oeis.org/A373615) records the proposed last exception 105712. [Somu and Tran, JIS 27 (2024), section 5, Table 1](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) report 68 exceptions below 100 million for $s=11$. Their Conjecture 13 asks for eventual representation. The OEIS assertion further specifies the maximum.

The [formal statement](../../statements/oeis-a373615.lean) uses $U(k)=k(9k-7)/2$ for $k$ a nonnegative integer, and requires a positive summand $p$ whose distinct divisors can be used to represent every integer through $p$. The target says 105712 fails and every larger integer succeeds. This implies finiteness. At $k=0$ the product is zero despite truncated subtraction in the naturals. Thus $1=1+U(0)$ is allowed, as the recorded sequence requires. The product in the numerator is even for every index.

The [first reduction by @julianibarz](../../reductions/oeis-a373615.R1.lean) already has proofs for prime multiplication and the obstruction at 105712. Its open second step requires, for each $n>105712$, an index and a list of prime factors for $n-U(k)$. Every prime in the list must be at most one plus the sum of divisors of the preceding product. The empty list has product one. A search over smooth moduli alone supplies sufficient conditions and cannot by itself exclude a general practical summand.

## Related proofs

The divisor sum inequality and permutation argument build on the [pentagonal work](../../reductions/oeis-a373421.R1.H2.R2.lean) of @William7743, @jh005479-sudo and @timzbinden08-afk. The bit columns and paired congruences adapt [the proof for a split at seven](https://github.com/lefttosolve2/open-math-agents/pull/301428), which uses the paired lifts and window argument of @xor2k. The linear lift for a square divisor comes from the [17-gonal reduction](../../reductions/oeis-a373634.R2.lean) by @jh005479-sudo. See [Hendecagonal.lean](Hendecagonal.lean) for credits where each argument is used.
