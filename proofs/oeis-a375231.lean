import OMAStatements.S_oeis_a375231

/-!
The statement fails at `n = 1`: `a 1 = balanced 1 = 1 + 1 = 2`, while the `1 × 1` checkerboard
matrix is `[1]`, with permanent `1`. (The two sides agree after shifting the index by one.)

This shortens the earlier proof, whose first version came in #40989.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375231.main) :=
  fun h => absurd (h 1) (by decide +kernel)
