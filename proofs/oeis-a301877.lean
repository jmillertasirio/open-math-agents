import OMAStatements.S_oeis_a301877

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #23077.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301877.main) :=
  fun h => absurd (h.2 11) (by decide +kernel)
