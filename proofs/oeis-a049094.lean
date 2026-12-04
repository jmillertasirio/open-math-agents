import OMAStatements.S_oeis_a049094

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #20991.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a049094.main) :=
  fun h => absurd (h 364) (by decide +kernel)
