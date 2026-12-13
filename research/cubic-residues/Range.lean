import Coverage
import BlockA
import BlockB
import BlockC
import BlockD

namespace CubicResidues
namespace Check

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

private theorem row_of_block {N t : ℕ} (h : block N t 1 10000=false) : row N t=false := h

theorem row3 : row (10^24) 3 = false :=
  row_of_block (@parts (10^24) 3 1 240 9760
    (@parts (10^24) 3 1 155 85
      (@parts (10^24) 3 1 104 51
        (@parts (10^24) 3 1 71 33
          (@parts (10^24) 3 1 45 26
            (@parts (10^24) 3 1 29 16
              block3_00
              block3_01)
            (@parts (10^24) 3 46 10 16
              block3_02
              (@parts (10^24) 3 56 7 9
                block3_03
                block3_04)))
          (@parts (10^24) 3 72 23 10
            (@parts (10^24) 3 72 5 18
              block3_05
              (@parts (10^24) 3 77 10 8
                block3_06
                block3_07))
            (@parts (10^24) 3 95 5 5
              block3_08
              (@parts (10^24) 3 100 2 3
                block3_09
                block3_10))))
        (@parts (10^24) 3 105 21 30
          (@parts (10^24) 3 105 10 11
            (@parts (10^24) 3 105 5 5
              block3_11
              block3_12)
            (@parts (10^24) 3 115 6 5
              block3_13
              (@parts (10^24) 3 121 2 3
                block3_14
                block3_15)))
          (@parts (10^24) 3 126 16 14
            (@parts (10^24) 3 126 5 11
              block3_16
              (@parts (10^24) 3 131 6 5
                block3_17
                block3_18))
            (@parts (10^24) 3 142 4 10
              block3_19
              (@parts (10^24) 3 146 5 5
                block3_20
                block3_21)))))
      (@parts (10^24) 3 156 52 33
        (@parts (10^24) 3 156 22 30
          (@parts (10^24) 3 156 12 10
            (@parts (10^24) 3 156 9 3
              block3_22
              block3_23)
            (@parts (10^24) 3 168 4 6
              block3_24
              (@parts (10^24) 3 172 3 3
                block3_25
                block3_26)))
          (@parts (10^24) 3 178 14 16
            (@parts (10^24) 3 178 4 10
              block3_27
              (@parts (10^24) 3 182 5 5
                block3_28
                block3_29))
            (@parts (10^24) 3 192 8 8
              block3_30
              (@parts (10^24) 3 200 5 3
                block3_31
                block3_32))))
        (@parts (10^24) 3 208 12 21
          (@parts (10^24) 3 208 7 5
            (@parts (10^24) 3 208 5 2
              block3_33
              block3_34)
            (@parts (10^24) 3 215 1 4
              block3_35
              (@parts (10^24) 3 216 1 3
                block3_36
                block3_37)))
          (@parts (10^24) 3 220 13 8
            (@parts (10^24) 3 220 1 12
              block3_38
              (@parts (10^24) 3 221 9 3
                block3_39
                block3_40))
            (@parts (10^24) 3 233 4 4
              block3_41
              (@parts (10^24) 3 237 1 3
                block3_42
                block3_43))))))
    (@parts (10^24) 3 241 50 9710
      (@parts (10^24) 3 241 25 25
        (@parts (10^24) 3 241 7 18
          (@parts (10^24) 3 241 2 5
            (@parts (10^24) 3 241 1 1
              block3_44
              block3_45)
            (@parts (10^24) 3 243 2 3
              block3_46
              (@parts (10^24) 3 245 2 1
                block3_47
                block3_48)))
          (@parts (10^24) 3 248 10 8
            (@parts (10^24) 3 248 7 3
              block3_49
              (@parts (10^24) 3 255 2 1
                block3_50
                block3_51))
            (@parts (10^24) 3 258 3 5
              block3_52
              (@parts (10^24) 3 261 2 3
                block3_53
                block3_54))))
        (@parts (10^24) 3 266 11 14
          (@parts (10^24) 3 266 4 7
            (@parts (10^24) 3 266 2 2
              block3_55
              block3_56)
            (@parts (10^24) 3 270 1 6
              block3_57
              (@parts (10^24) 3 271 5 1
                block3_58
                block3_59)))
          (@parts (10^24) 3 277 6 8
            (@parts (10^24) 3 277 1 5
              block3_60
              (@parts (10^24) 3 278 4 1
                block3_61
                block3_62))
            (@parts (10^24) 3 283 4 4
              block3_63
              (@parts (10^24) 3 287 3 1
                block3_64
                block3_65)))))
      (@parts (10^24) 3 291 22 9688
        (@parts (10^24) 3 291 7 15
          (@parts (10^24) 3 291 2 5
            (@parts (10^24) 3 291 1 1
              block3_66
              block3_67)
            (@parts (10^24) 3 293 3 2
              block3_68
              (@parts (10^24) 3 296 1 1
                block3_69
                block3_70)))
          (@parts (10^24) 3 298 12 3
            (@parts (10^24) 3 298 2 10
              block3_71
              (@parts (10^24) 3 300 5 5
                block3_72
                block3_73))
            (@parts (10^24) 3 310 1 2
              block3_74
              (@parts (10^24) 3 311 1 1
                block3_75
                block3_76))))
        (@parts (10^24) 3 313 35 9653
          (@parts (10^24) 3 313 20 15
            (@parts (10^24) 3 313 9 11
              block3_77
              (@parts (10^24) 3 322 9 2
                block3_78
                block3_79))
            (@parts (10^24) 3 333 3 12
              block3_80
              (@parts (10^24) 3 336 6 6
                block3_81
                block3_82)))
          (@parts (10^24) 3 348 27 9626
            (@parts (10^24) 3 348 8 19
              block3_83
              (@parts (10^24) 3 356 7 12
                block3_84
                block3_85))
            (@parts (10^24) 3 375 10 9616
              block3_86
              (@parts (10^24) 3 385 27 9589
                block3_87
                block3_88)))))))

theorem row4 : row (10^24) 4 = false :=
  row_of_block (@parts (10^24) 4 1 22 9978
    (@parts (10^24) 4 1 12 10
      (@parts (10^24) 4 1 6 6
        (@parts (10^24) 4 1 4 2
          block4_00
          block4_01)
        (@parts (10^24) 4 7 4 2
          block4_02
          (@parts (10^24) 4 11 1 1
            block4_03
            block4_04)))
      (@parts (10^24) 4 13 4 6
        (@parts (10^24) 4 13 3 1
          block4_05
          block4_06)
        (@parts (10^24) 4 17 1 5
          block4_07
          (@parts (10^24) 4 18 3 2
            block4_08
            block4_09))))
    (@parts (10^24) 4 23 9 9969
      (@parts (10^24) 4 23 3 6
        (@parts (10^24) 4 23 2 1
          block4_10
          block4_11)
        (@parts (10^24) 4 26 1 5
          block4_12
          (@parts (10^24) 4 27 3 2
            block4_13
            block4_14)))
      (@parts (10^24) 4 32 3 9966
        (@parts (10^24) 4 32 1 2
          block4_15
          block4_16)
        (@parts (10^24) 4 35 2 9964
          block4_17
          (@parts (10^24) 4 37 3 9961
            block4_18
            block4_19)))))

theorem row5 : row (10^24) 5 = false :=
  row_of_block (@parts (10^24) 5 1 2 9998
    (@parts (10^24) 5 1 1 1
      block5_00
      block5_01)
    (@parts (10^24) 5 3 2 9996
      block5_02
      (@parts (10^24) 5 5 2 9994
        block5_03
        block5_04)))

theorem row6 : row (10^24) 6 = false :=
  row_of_block block6_00

/-- For seven or more distinct primes in the inert cofactor
the initial size filter leaves very few possibilities. -/
theorem rest : scan (fun t => decide (7*5^(2*t) ≤ 10^24)) (row (10^24)) 16 7 = false := by
  decide +kernel

theorem verified : possible (10^24) = false := by
  unfold possible
  rw [scan, row3, Bool.false_or, scan, row4, Bool.false_or, scan, row5, Bool.false_or,
    scan, row6, Bool.false_or, rest]
  simp only [Bool.and_false]

end Check

open OMA.S_oeis_a123365 (cubes)

/-- A123365 holds at every modulus from zero through 10^24, inclusive. -/
theorem through10_24 (k : ℕ) (bound : k ≤ 10^24) :
    (1 ≤ k ∧ 3*cubes k=k+2) ↔ k=1 ∨ k.Prime ∧ k%6=1 :=
  fromCertificate le_rfl Check.verified k bound

#print axioms Check.verified
#print axioms through10_24

end CubicResidues
