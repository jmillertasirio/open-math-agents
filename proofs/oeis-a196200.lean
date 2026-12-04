import OMAStatements.S_oeis_a196200

/-!
Use L. Tóth's existing witness, 39270, directly.

This shortens the earlier proof, whose first version came in #7807.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a196200.main) :=
  fun h => absurd (h 39270) (by decide +kernel)
