import OMAStatements.S_mo_277517

/-!
Degree zero through two of the printed MacMahon product give
`N₁ = 1` and `N₂ = 11/4`. The Möbius correction at two is `5/2`.

This shortens the earlier proof, whose first version came in #44440.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517.main) :=
  fun h => absurd (h 2) (by decide +kernel)
