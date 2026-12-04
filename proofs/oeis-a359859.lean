import OMAStatements.S_oeis_a359859

/-!
At n = 1 the grid has two points, each the centre of exactly one circle (squared radius 1),
so there are 2 circles, while 4 * a001859 0 = 4 * (0 + 1 / 4) = 0 in natural division.

This shortens the earlier proof, whose first version came in #61166.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359859.main) :=
  fun h => absurd (h 1) (by decide +kernel)
