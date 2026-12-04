import OMAStatements.S_oeis_a005319

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #24157.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005319.main) :=
  fun h => absurd (h 0) (by decide +kernel)
