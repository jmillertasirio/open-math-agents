import OMAStatements.S_oeis_a290528

/-!
The recurrence clause already fails at `n = 6`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #54729.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290528.main) :=
  fun h => absurd (h.2.2.2 6 (by norm_num)) (by decide +kernel)
