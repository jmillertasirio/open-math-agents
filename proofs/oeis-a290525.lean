import OMAStatements.S_oeis_a290525

/-!
The recurrence clause already fails at `n = 7`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #27679.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290525.main) :=
  fun h => absurd (h.2 7 (by norm_num)) (by decide +kernel)
