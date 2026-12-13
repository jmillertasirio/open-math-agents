import Search

/-!
Kernel certificates for disjoint ranges of j, with p = 6*j+1.
Each list of intervals is combined with the proved append lemma.
-/

namespace CubicResidues.Check
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem block3_00 : block (10^24) 3 1 29 = false := by decide +kernel

theorem block3_01 : block (10^24) 3 30 16 = false := by decide +kernel

theorem block3_02 : block (10^24) 3 46 10 = false := by decide +kernel

theorem block3_03 : block (10^24) 3 56 7 = false := by decide +kernel

theorem block3_04 : block (10^24) 3 63 9 = false := by decide +kernel

theorem block3_05 : block (10^24) 3 72 5 = false := by decide +kernel

theorem block3_06 : block (10^24) 3 77 10 = false := by decide +kernel

theorem block3_07 : block (10^24) 3 87 8 = false := by decide +kernel

theorem block3_08 : block (10^24) 3 95 5 = false := by decide +kernel

theorem block3_09 : block (10^24) 3 100 2 = false := by decide +kernel

theorem block3_10 : block (10^24) 3 102 3 = false := by decide +kernel

theorem block3_11 : block (10^24) 3 105 5 = false := by decide +kernel

theorem block3_12 : block (10^24) 3 110 5 = false := by decide +kernel

theorem block3_13 : block (10^24) 3 115 6 = false := by decide +kernel

theorem block3_14 : block (10^24) 3 121 2 = false := by decide +kernel

theorem block3_15 : block (10^24) 3 123 3 = false := by decide +kernel

theorem block3_16 : block (10^24) 3 126 5 = false := by decide +kernel

theorem block3_17 : block (10^24) 3 131 6 = false := by decide +kernel

theorem block3_18 : block (10^24) 3 137 5 = false := by decide +kernel

theorem block3_19 : block (10^24) 3 142 4 = false := by decide +kernel

theorem block3_20 : block (10^24) 3 146 5 = false := by decide +kernel

theorem block3_21 : block (10^24) 3 151 5 = false := by decide +kernel

theorem block3_22 : block (10^24) 3 156 9 = false := by decide +kernel

theorem block3_23 : block (10^24) 3 165 3 = false := by decide +kernel

theorem block3_24 : block (10^24) 3 168 4 = false := by decide +kernel

theorem block3_25 : block (10^24) 3 172 3 = false := by decide +kernel

theorem block3_26 : block (10^24) 3 175 3 = false := by decide +kernel

theorem block3_27 : block (10^24) 3 178 4 = false := by decide +kernel

theorem block3_28 : block (10^24) 3 182 5 = false := by decide +kernel

end CubicResidues.Check
