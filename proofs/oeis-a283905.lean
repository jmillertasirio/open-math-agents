import OMAStatements.S_oeis_a283905

/-!
The recurrence clause already fails at `n = 8`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #26667.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283905.main) :=
  fun h => absurd (h.2 8 (by norm_num)) (by decide +kernel)
