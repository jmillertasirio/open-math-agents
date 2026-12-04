import OMAStatements.S_oeis_a376466

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #60901.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376466.main) :=
  fun h => absurd (h.2 5 Nat.prime_five (le_refl 5) 2 1) (by decide +kernel)
