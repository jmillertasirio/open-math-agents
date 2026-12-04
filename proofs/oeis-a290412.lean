import OMAStatements.S_oeis_a290412

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26841.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290412.main) :=
  fun h => absurd (h.2 8) (by decide +kernel)
