import OMAStatements.S_oeis_a298023

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #31238.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298023.main) :=
  fun h => absurd (h.2 8 (by norm_num)) (by decide +kernel)
