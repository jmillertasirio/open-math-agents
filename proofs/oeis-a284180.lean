import OMAStatements.S_oeis_a284180

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26830.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284180.main) :=
  fun h => absurd (h.2 5) (by decide +kernel)
