import OMAStatements.S_oeis_a333874

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #70919.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333874.main) :=
  fun h => absurd (h 232158949) (by decide +kernel)
