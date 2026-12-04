import OMAStatements.S_oeis_a082994

/-!
The reverse of 288 is 882. Their product is 504², while 16² < 288 < 17².

This shortens the earlier proof, whose first version came in #6759.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082994.main) :=
  fun h => absurd (h 288) (by decide +kernel)
