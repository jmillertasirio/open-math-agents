import OMAStatements.S_oeis_a302689

/-!
Problem: A302689: a(n) = 4 + 2^n - 4*n.
Idea: n = 6 is a counterexample. a(6) = 4 + 64 - 24 = 44, while A258547(6 - 5) = A258547(1)
counts all 16 arrays of 0..1 of size 2X2: such an array has a single 2X2 subblock, so both
monotonicity conditions are vacuous. And 44 is not 16.

This shortens the earlier proof, whose first version came in #21514.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302689.main) :=
  fun h => absurd (h 6) (by decide +kernel)
