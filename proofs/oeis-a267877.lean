import OMAStatements.S_oeis_a267877

/-!
The recurrence fails at `n = 5`, as the statement's documentation and #22362 say. The kernel evaluates it from the
Rule 233 definition.

This shortens the earlier proof, whose first version came in #23078.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267877.main) :=
  fun h => absurd (h.1 5) (by decide +kernel)
