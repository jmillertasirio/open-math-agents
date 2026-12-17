import Maximum
import Table

open OMA.S_oeis_a373421

/-- Every entry, including the upper bound, for the original definitions. -/
theorem verify_table (n : ℕ) : (0 < n ∧ ¬IsRepresentable n) ↔
    n ∈ ([10,15,22,27,103,114,186,244,494,619,1154,1854,2671] : List ℕ) := by
  exact PentagonalTable.complete verify_maximum n

/-- In particular the number of positive exceptions is exactly thirteen. -/
theorem count_exceptions :
    {n : ℕ | 0 < n ∧ ¬IsRepresentable n}.ncard = 13 := by
  let S := ([10,15,22,27,103,114,186,244,494,619,1154,1854,2671] : List ℕ).toFinset
  have h : {n : ℕ | 0 < n ∧ ¬IsRepresentable n} = (S : Set ℕ) := by
    ext n
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, S] using verify_table n
  rw [h,Set.ncard_coe_finset]
  decide +kernel
