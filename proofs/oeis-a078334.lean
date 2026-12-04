import OMAStatements.S_oeis_a078334

/-!
Problem: A078334: Primes in A005728 (Farey sequence lengths)
The conjecture says 1 + sum_{i=1..n} phi(i) is prime for all n >= 1, but at n = 10 the value is
33 = 3 * 11, not prime. Disproof by evaluating the finite sum and the primality.

This shortens the earlier proof, whose first version came in #84486.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078334.main) :=
  fun h => absurd (h 10) (by decide +kernel)
