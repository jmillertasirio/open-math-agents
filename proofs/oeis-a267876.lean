import OMAStatements.S_oeis_a267876

/-!
The recurrence clause already fails at `n = 5`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #23080.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267876.main) :=
  fun h => absurd (h.1 5 (by norm_num)) (by decide +kernel)
