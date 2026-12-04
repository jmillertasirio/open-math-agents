import OMAStatements.S_mo_315409

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #173187.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315409.main) :=
  fun h => absurd (h.2.2 6 3) (by decide +kernel)
