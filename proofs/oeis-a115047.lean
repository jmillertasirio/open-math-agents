import OMAStatements.S_oeis_a115047

/-!
# A115047: the divisibility claim fails at p = 3

Here `b 0 = 1`, so `3` does not divide `b (3 - 3)`.

Source: https://oeis.org/A115047

This shortens the earlier proof, whose first version came in #26910.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115047.main) :=
  fun h => absurd (h 3) (by decide +kernel)
