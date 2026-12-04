import OMAStatements.S_oeis_a366561

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #21977.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a366561.main) :=
  fun h => absurd (h 4 2) (by decide +kernel)
