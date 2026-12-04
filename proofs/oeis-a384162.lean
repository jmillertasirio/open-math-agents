import OMAStatements.S_oeis_a384162

/-!
# OEIS A384162: the stated identity fails at `n = 2`

Over a two-letter alphabet the words of length `2` are `00, 01, 10, 11`. Their run-length
products are `2, 1, 1, 2`, so `markedWords 2 = 6`.

On the other side `companion 1 = U(4)` at index `1`, i.e. `4`, so `2 · companion 1 = 8 ≠ 6`.

This shortens the earlier proof, whose first version came in #30388.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384162.main) :=
  fun h => absurd (h 2) (by decide +kernel)
