import OMAStatements.S_oeis_a344186

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #103869.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344186.main) :=
  fun h => absurd (h 5 2 1) (by decide +kernel)
