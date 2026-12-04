import OMAStatements.S_oeis_a286771

/-!
The recurrence clause already fails at `n = 6`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #26690.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286771.main) :=
  fun h => absurd (h.2.2.2 6 (by norm_num)) (by decide +kernel)
