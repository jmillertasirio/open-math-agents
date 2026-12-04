import OMAStatements.S_oeis_a357958

/-!
Disproof of the product version of the A357958 congruences: the second congruence fails for
p = 3 and r = 2, since 3^9 does not divide u(9) - u(3) (the 3-adic valuation is 8).

This shortens the earlier proof, whose first version came in #29031.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357958.main) :=
  fun h => absurd (h.2 3 2) (by decide +kernel)
