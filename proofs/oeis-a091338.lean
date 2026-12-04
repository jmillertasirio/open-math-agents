import OMAStatements.S_oeis_a091338

/-!
The last clause fails at n = 0: a(16) = (3/2)^4 = 1 while -a(4) = -(3/2)^2 = -1.

This shortens the earlier proof, whose first version came in #14323.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091338.main) :=
  fun h => absurd (h.2.2.2.2.2.2.2 0) (by decide +kernel)
