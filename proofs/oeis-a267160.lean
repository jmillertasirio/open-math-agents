import OMAStatements.S_oeis_a267160

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26541.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267160.main) :=
  fun h => absurd (h.1 12) (by decide +kernel)
