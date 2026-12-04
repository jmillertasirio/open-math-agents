import OMAStatements.S_oeis_a301708

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #46221.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) :=
  fun h => by simpa [OMA.S_oeis_a301708.a] using h 0
