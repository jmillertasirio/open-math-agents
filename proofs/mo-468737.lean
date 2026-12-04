import OMAStatements.S_mo_468737

/-!
A finite computation, which the kernel evaluates.

This shortens the earlier proof, whose first version came in #85724.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468737.main :=
  by decide +kernel
