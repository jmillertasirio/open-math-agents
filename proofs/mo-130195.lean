import OMAStatements.S_mo_130195

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #60218.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130195.main) :=
  fun h => absurd (h 1 1) (by decide +kernel)
