import OMAStatements.S_mo_387042

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #27618.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387042.main) :=
  fun h => absurd (h 1875 1125 375) (by decide +kernel)
