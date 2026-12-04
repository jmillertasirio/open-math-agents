import OMAStatements.S_oeis_a286772

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #30528.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286772.main) :=
  fun h => absurd (h.1 6) (by decide +kernel)
