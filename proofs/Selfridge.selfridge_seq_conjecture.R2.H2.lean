import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R2
import Mathlib

/-!
This is the implication from the sufficient condition discussed in
FormalConjectures.Wikipedia.Selfridge. It needs only a lower bound for
the count at index 5, so we exhibit two elements of the prime factor set.
-/

private theorem two_factors : 1 < Selfridge.fermatFactors 5 := by
  have hf : Nat.fermatNumber 5 = 641 * 6700417 := by norm_num [Nat.fermatNumber]
  unfold Selfridge.fermatFactors
  rw [hf]
  apply Finset.one_lt_card.mpr
  refine ⟨641, ?_, 6700417, ?_, by decide⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_mul_right _ _, by decide⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_mul_left _ _, by decide⟩

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R2.H2 := by
  rintro ⟨n, hle, hp⟩ hmono
  have hone : Selfridge.fermatFactors n = 1 := by
    simp [Selfridge.fermatFactors, hp]
  exact (not_lt_of_ge (hmono hle)) (hone.symm ▸ two_factors)
