import OMAStatements.S_mo_503437

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #30356.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503437.main) :=
  fun h => absurd (h 19104014532625) (by decide +kernel)
