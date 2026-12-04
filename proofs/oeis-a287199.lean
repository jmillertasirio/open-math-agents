import OMAStatements.S_oeis_a287199

/-!
The recurrence clause already fails at `n = 5`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #26655.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287199.main) :=
  fun h => absurd (h.2.2.2 5 (by norm_num)) (by decide +kernel)
