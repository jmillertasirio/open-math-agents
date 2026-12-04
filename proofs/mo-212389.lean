import OMAStatements.S_mo_212389

/-!
A finite computation, which the kernel evaluates.

This shortens the earlier proof, whose first version came in #79702.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212389.main :=
  by decide +kernel
