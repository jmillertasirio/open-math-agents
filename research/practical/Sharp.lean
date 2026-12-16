import Alignment

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

lemma power_error {z B Q m : ℕ} (qp : 0 < Q) (lo : 2*B^2 ≤ z)
    (hi : B^2 ≤ 2^38*Q^18) (hm : m = 64*B^2/Q) :
    m^18 ≤ 144^18*z^17 := by
  have le : Q*m ≤ 64*B^2 := by rw [hm]; exact Nat.mul_div_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < Q^18)
  calc
    Q^18*m^18 = (Q*m)^18 := (mul_pow _ _ _).symm
    _ ≤ (64*B^2)^18 := Nat.pow_le_pow_left le _
    _ = 64^18*B^2*(B^2)^17 := by rw [mul_pow,pow_succ' (B^2) 17,mul_assoc]
    _ ≤ 64^18*(2^38*Q^18)*(B^2)^17 := by gcongr
    _ = Q^18*((64^18*2^21)*(2*B^2)^17) := by ring
    _ ≤ Q^18*(144^18*z^17) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left lo _))

/-- Every positive even integer 2z has two practical summands within
144 z^(17/18) of z. All exponents in the statement are integers. -/
theorem practical_power {z : ℕ} (hz : 0 < z) :
    ∃ m, Near z m ∧ m^18 ≤ 144^18*z^17 := by
  by_cases small : z ≤ 144^18
  · exact ⟨z,near_trivial hz,by rw [pow_succ' z 17]; exact Nat.mul_le_mul_right _ small⟩
  obtain ⟨B,Q,W,lo,hi,f⟩ := scale (lt_of_not_ge small)
  exact ⟨_,via_criterion hz f,power_error f.kp lo hi rfl⟩

end Refined

theorem q_sharp (n : ℕ) : (q n - (n+1))^18 ≤ 144^18*(n+1)^17 := by
  obtain ⟨m,near,le⟩ := Refined.practical_power (Nat.succ_pos n)
  exact (Nat.pow_le_pow_left near.q_bound _).trans le

end PracticalOrbit
