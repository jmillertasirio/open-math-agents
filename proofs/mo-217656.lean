import OMAStatements.S_mo_217656

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #9964.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217656.main) :=
  fun h => absurd (h 3 2) (by simp only [OMA.S_mo_217656.hasExchangeFamily]; decide +kernel)
