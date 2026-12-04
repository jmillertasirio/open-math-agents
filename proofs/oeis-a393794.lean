import OMAStatements.S_oeis_a393794

/-!
Repeating the digit block 1089 twice gives 10891089, whose reversal is
nine times as large. Appending a zero therefore gives a second fixed point.

This shortens the earlier proof, whose first version came in #7726.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393794.main) :=
  fun h => absurd (h 5 (by decide) 108910890) (by decide +kernel)
