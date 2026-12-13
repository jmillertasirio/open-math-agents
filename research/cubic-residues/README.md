# Counting cubic residues

For a positive integer k, write C(k) for the number of distinct cubes in ℤ/kℤ, including 0. [OEIS A123365](https://oeis.org/A123365) asks whether

    3 C(k) = k + 2  ⇔  k = 1 or k is a prime congruent to 1 modulo 6.

The [Left to Solve statement](https://lefttosolve.com/p/oeis-a123365) uses the same definition of C. The conjecture in full remains open here.

## Results

| Scope | Conclusion | Where to check |
|---|---|---|
| Every k with at most three distinct prime divisors | The equivalence holds without bounds on k or its exponents. | [Classify.lean](Classify.lean), `atMostThree` |
| Every k through 10²⁴ inclusive | The equivalence holds for any number of prime factors. | [Range.lean](Range.lean), `through10_24` |
| Odd k > 1 with all prime divisors 2 modulo 3 | Any exception has at least 22,385 distinct primes and k > 10²³⁵²⁷¹. | [Support.lean](Support.lean), `inertMinimum` |
| Even k with all prime divisors 2 modulo 3 | Any exception has at least twelve distinct primes and k > 10²⁹. | [Twelve.lean](Twelve.lean), `twelve`, and [Support.lean](Support.lean), `inertMinimum` |
| One prime p congruent to 1 modulo 3 times a nontrivial cofactor b supported on primes 2 modulo 3 | A solution needs at least three distinct prime divisors of b. Every one is 5 modulo 6 and occurs at least twice. | [Chain.lean](Chain.lean), `mixedMinimum` |

The results in this table are Lean theorems. The two equivalences include the condition 1 ≤ k on the left so they also work at zero.

**Further numerical evidence.** A separate C++ search through 10³⁶ found no counterexample. The larger bound relies on ordinary code. See [results36.txt](results36.txt) for the counters, with timings removed.

## How to reproduce the Lean results

The base of this branch is [4d614dff](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). Use the repository's prepared Lean 4.33.1 project. From the repository root, run `tools/oma.sh setup` if needed. Then run

```bash
cd research/cubic-residues
python3 verify.py --jobs 4
```

The default is one certificate file at a time. On a low-memory machine, use that default. For the prime factor results alone use `python3 verify.py --support-only`. Once the project dependencies are installed, verification runs offline.

[verify.py](verify.py) checks the SHA-256 digests of the five project input files after newline normalization and rebuilds them in a fresh temporary directory. Three submissions must each use the name `OMA.solution`. The script renames that single declaration in temporary copies to import all three together. It then checks every result and audits the final theorems for axioms other than `propext`, `Classical.choice` and `Quot.sound`. The upstream statement has a placeholder proof which Lean warns about. The audited proofs do not depend on it. The numerical certificates use `decide +kernel`.

## Proof outline

The original [reduction](../../reductions/oeis-a123365.R1.lean) separates the case where every prime factor is 2 modulo 3 from the mixed equation

    (p + 2) C(b) = p b + 2.

Here p is prime and 1 modulo 3. All primes dividing b are 2 modulo 3. We call the latter primes inert. [Classify.lean](Classify.lean) specializes the argument to a single input so we can impose a bound on k or on its number of primes.

### Two inert primes in the mixed equation

The [merged reduction #217275](https://github.com/lefttosolve2/open-math-agents/pull/217275) and its ancestors supply the local counts and reduce the possibilities for b = qᵉrᶠ, with q < r, to three cases. These are the three proof files submitted upstream.

* [EvenHigher.lean](EvenHigher.lean) ([#281577](https://github.com/lefttosolve2/open-math-agents/pull/281577)) handles even exponents with f ≥ 6. A positive integer discrepancy is 4 modulo 6. The recurrence bounds it above, while a congruence modulo r + 1 gives an incompatible lower bound.
* [EvenSquare.lean](EvenSquare.lean) ([#281691](https://github.com/lefttosolve2/open-math-agents/pull/281691)) handles f = 2. When both exponents are 2, dividing q − 1 and r − 1 by their gcd gives two integers h and Z with 0 < hZ < 12. Congruences leave h = 5 or 11 and Z = 1. Both fail a size inequality.
* [OddPair.lean](OddPair.lean) ([#281980](https://github.com/lefttosolve2/open-math-agents/pull/281980)) handles odd exponents. The correction (p + 2)(q + r − 1) − 2qr is at least 7, forcing r > 3q. The resulting bounds exclude exponents at least 9. Inverses of the local cube counts give integer constraints for the four remaining pairs.

[Chain.lean](Chain.lean) combines all three proofs with the merged reductions. These cases have no finite cutoff on the primes.

### Products over inert primes

The prime power recurrence, also discussed in [#274888](https://github.com/lefttosolve2/open-math-agents/pull/274888), gives

    (q² + q + 1) C(qᵉ) = qᵉ⁺² + E,
    E = q + 1, q² + q, q² + 1  for e = 0, 1, 2 modulo 3, respectively.

Consequently q²/(q² + q + 1) is a lower bound on the local density. [Density.lean](Density.lean) retains enough of the correction at the least prime to show that an inert exception has product of lower bounds strictly below 1/3. All odd prime divisors occur at least twice. The weight increases with q, so [Comparison.lean](Comparison.lean) exchanges the prime divisors for smaller candidates. [PrimeRange.lean](PrimeRange.lean) proves that the tally in [SieveCost.lean](SieveCost.lean) includes every eligible prime. It uses integer products for both the density and size comparisons. The odd case requires at least 235,272 decimal digits.

### Excluding exactly eleven primes

Suppose an even exception has exactly ten odd primes besides 2. The increasing weights force each odd prime below 140. Replacing the largest by 140 and the remaining nine by the smallest eligible primes already pushes the lower density above 1/3. This leaves a pool of 17 primes.

[Intervals.lean](Intervals.lean) checks every ten-element subset of that pool. It starts with the minimum local exponents and treats all larger exponents as possible. At each step the local weight is a lower bound and the density at the current minimum exponent is an upper bound. The product has to satisfy

    1 < 3 C(k)/k ≤ 1 + 2/10²⁹.

When the bounds overlap this interval, the search fixes one exponent at its minimum or increases that minimum. The depth limit is a limit on the proof search. Reaching it returns failure, so the result applies to arbitrarily large exponents. [IntervalProof.lean](IntervalProof.lean) proves the search sound, [FixedSupport.lean](FixedSupport.lean) connects its products to the cube counts and [Twelve.lean](Twelve.lean) proves the bound on the primes.

### Explicit upper bound and a modular test

[EffectiveReduction.lean](EffectiveReduction.lean) proves two results that apply without a size cutoff. Its project submission is [#282883](https://github.com/lefttosolve2/open-math-agents/pull/282883), an alternative reduction of the all-inert case. The reduction uses a weaker, self-contained lower bound of eleven primes. The proof above improves this to twelve.

**Effective finiteness.** Let p be either 1 or a prime that is 1 modulo 3. Let b have t distinct prime divisors, all 2 modulo 3. The theorem `OMA.CubeThreshold.effective` shows that

    (p + 2) C(b) = p b + 2  implies  b ≤ (((p + 2)t + 2) 2^t)^(9^t).

This is a finite bound for fixed p and t. In general it is too large for a direct search. It makes the finiteness observation in [#274888](https://github.com/lefttosolve2/open-math-agents/pull/274888) explicit and also treats fixed p in the mixed case.

For each qᵉ exactly dividing b, record q and qᵉ separately. At threshold L, approximate each local density by its exact value if qᵉ < L, by q²/(q² + q + 1) if q < L ≤ qᵉ, and by 1 otherwise. Multiplication changes the density by at most t/L. The resulting fraction X/Y cannot equal p/(p + 2). At p = 1, the denominator is prime to three. Otherwise the numerator is prime to p. The resulting integer gap gives L ≤ ((p + 2)t + 2)Y for any recorded entry L. Now Y is at most 2^t times the square of the product of all strictly smaller entries. Removing one largest entry at a time gives the bound.

**The first nonzero ternary digit.** For the all-inert case p = 1 let s count exponents congruent to 2 modulo 6 and w count those congruent to 5 modulo 6. The theorem `nextDigit` proves that in a solution,

    b + 2 ≡ (−1)^w · 3^(s+1)  modulo 3^(s+2).

In particular the exponent of 3 in b + 2 is exactly s + 1. The two open steps separate the two signs. For b > 1 congruent to 1 modulo 3, `modularTest` gives an equivalent test without division, using E from the prime power formula above,

    3 ∏ (qᵉ⁺² + E) ≡ 2 ∏ (q² + q + 1)  modulo b.

The equivalence follows because an inert prime cannot divide r² + r + 1 for any integer r. Thus the product of denominators can be cancelled modulo b. The resulting congruence on 3 C(b), together with b modulo 3 and C(b) ≤ b, forces equality.

### Exhaustive check of smaller moduli

[Bounds.lean](Bounds.lean) and [Coverage.lean](Coverage.lean) prove that every mixed exception with k ≤ N ≤ 10²⁴ makes [Search.lean](Search.lean) return true. The proof checks the loop limits and every reason for skipping a branch.

For the remaining cofactor y, keep the equation A C(y) = B y + 2. Initially A = p + 2 and B = p. If t primes remain and the smallest one is q, then

    B < A,    A/(A − B) − 2 < q < t A/(A − B).

The lower bound follows from the prime power estimate after moving all other factors to the coefficients. The upper bound uses q y + q ≤ q C(y) + t y, proved by induction. Each prime occurs with exponent at least two and none has exponent 1 modulo 3. For a chosen qᵉ, replace A by A C(qᵉ) and B by B qᵉ. When just one prime r remains, set x = ⌊A/(A − B)⌋. The [quotient lemma](../../reductions/oeis-a123365.R1.H2.R1.H1.R1.H1.R1.lean) gives r = x − 1 for exponent two and r = x for larger exponents. Only one can be 5 modulo 6. Also r divides A − 2.

Files [A](BlockA.lean), [B](BlockB.lean), [C](BlockC.lean) and [D](BlockD.lean) use separate kernel computations to control memory. [Range.lean](Range.lean) joins consecutive intervals using a proved concatenation lemma. False positives from the small-factor sieve can only make a negative certificate harder to obtain.

## Separate numerical run through 10³⁶

```bash
python3 test_mixed.py
g++ -std=c++20 -O3 -pthread -Wall -Wextra -Wconversion -o mixed mixed.cpp
./mixed 36 4 | sed -E 's/ seconds=[^ ]+//' | diff -u results36.txt -
```

[mixed.cpp](mixed.cpp) implements the same interval search, adding the even inert case with A = 3 C(2ᵉ) and B = 2ᵉ for every possible e ≥ 1. The odd inert case already exceeds this range. The run used the weaker bound of ten odd primes in the even case. The later theorem raises that minimum to eleven. The mixed case has at least three.

A sieve to at least ⌊(N/175)^(1/4)⌋ covers each nonfinal odd prime q. The two largest odd primes contribute at least q⁴ and the others contribute at least 7·5² in the mixed case and 2·5¹⁶ in the even case. The program checks the bound on p separately. The last value r may exceed the sieve and is tested even if composite. A product of squares of the least possible remaining primes supplies an additional size cutoff. All search arithmetic uses integers. There are fewer than 28 odd factors, A ≤ 3B, and 3·28·10³⁶ fits in 128 unsigned bits. Tests against a remaining size budget bound products before they are formed.

The run examined 33,450,207,802 final-prime positions, of which 139,714 passed the congruence and size tests. The remaining 155,871 equations all failed. [test_mixed.py](test_mixed.py) compares search statistics with an arbitrary-precision implementation on five smaller ranges, checks the even case through 10³⁶, compares local counts with direct cubing and constructs 65 positive test cases.
