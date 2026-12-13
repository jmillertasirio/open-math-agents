import Search

/-!
Kernel certificates for disjoint ranges of j, with p = 6*j+1.
Each list of intervals is combined with the proved append lemma.
-/

namespace CubicResidues.Check
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem block3_87 : block (10^24) 3 385 27 = false := by decide +kernel

theorem block3_88 : block (10^24) 3 412 9589 = false := by decide +kernel

theorem block4_00 : block (10^24) 4 1 4 = false := by decide +kernel

theorem block4_01 : block (10^24) 4 5 2 = false := by decide +kernel

theorem block4_02 : block (10^24) 4 7 4 = false := by decide +kernel

theorem block4_03 : block (10^24) 4 11 1 = false := by decide +kernel

theorem block4_04 : block (10^24) 4 12 1 = false := by decide +kernel

theorem block4_05 : block (10^24) 4 13 3 = false := by decide +kernel

theorem block4_06 : block (10^24) 4 16 1 = false := by decide +kernel

theorem block4_07 : block (10^24) 4 17 1 = false := by decide +kernel

theorem block4_08 : block (10^24) 4 18 3 = false := by decide +kernel

theorem block4_09 : block (10^24) 4 21 2 = false := by decide +kernel

theorem block4_10 : block (10^24) 4 23 2 = false := by decide +kernel

theorem block4_11 : block (10^24) 4 25 1 = false := by decide +kernel

theorem block4_12 : block (10^24) 4 26 1 = false := by decide +kernel

theorem block4_13 : block (10^24) 4 27 3 = false := by decide +kernel

theorem block4_14 : block (10^24) 4 30 2 = false := by decide +kernel

theorem block4_15 : block (10^24) 4 32 1 = false := by decide +kernel

theorem block4_16 : block (10^24) 4 33 2 = false := by decide +kernel

theorem block4_17 : block (10^24) 4 35 2 = false := by decide +kernel

theorem block4_18 : block (10^24) 4 37 3 = false := by decide +kernel

theorem block4_19 : block (10^24) 4 40 9961 = false := by decide +kernel

theorem block5_00 : block (10^24) 5 1 1 = false := by decide +kernel

theorem block5_01 : block (10^24) 5 2 1 = false := by decide +kernel

theorem block5_02 : block (10^24) 5 3 2 = false := by decide +kernel

theorem block5_03 : block (10^24) 5 5 2 = false := by decide +kernel

theorem block5_04 : block (10^24) 5 7 9994 = false := by decide +kernel

theorem block6_00 : block (10^24) 6 1 10000 = false := by decide +kernel

end CubicResidues.Check
