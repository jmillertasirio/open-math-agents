import OMAStatements.S_oeis_a321321

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #58389.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321.main) :=
  fun h => absurd (h 87) (by simp only [OMA.S_oeis_a321321.IsTerm]; decide +kernel)
