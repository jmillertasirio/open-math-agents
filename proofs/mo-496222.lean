import OMAStatements.S_mo_496222

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #31863.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496222.main) :=
  fun h => absurd (h.1 20 5) (by decide +kernel)
