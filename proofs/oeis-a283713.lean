import OMAStatements.S_oeis_a283713

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26565.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283713.main) :=
  fun h => absurd (h.2 6) (by decide +kernel)
