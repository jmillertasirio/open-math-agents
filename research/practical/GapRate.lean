import GapStarts

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- Exact exponential threshold for finding a prescribed separation. -/
theorem at_scale {H N : ℕ} (hn : 2^(16*cutoff (H+6)+8) ≤ N) :
    ∃ p, N < p ∧ p ≤ 2*N ∧ 633 ≤ p ∧ IsPractical p ∧ p%12 = 6 ∧ p+H < q p := by
  have size : 144*(Nat.lcmUpto (cutoff (H+6)))^2 ≤ N := calc
    _ ≤ 2^8*(2^(8*cutoff (H+6)))^2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (lcm_bound _) _)
    _ = 2^(16*cutoff (H+6)+8) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ N := hn
  obtain ⟨p,lo,hi,_,lb,px,mo,dist⟩ := gaps_in_intervals size
  exact ⟨p,lo,hi,lb,px,mo,dist⟩

/-- A lower bound of logarithmic order divided by a second logarithm
for the largest q(p)-p on practical p = 6 mod 12 in each dyadic interval. -/
theorem log_gap {N : ℕ} (hn : 328 ≤ Nat.log 2 N) :
    ∃ p, N < p ∧ p ≤ 2*N ∧ 633 ≤ p ∧ IsPractical p ∧ p%12 = 6 ∧
      Nat.log 2 N / (32*(Nat.log 2 (Nat.log 2 N)+1)) < q p - p + 6 := by
  let l := Nat.log 2 N
  let b := Nat.log 2 l+1
  let h := l/(32*b)
  have hp : N ≠ 0 := by intro e; simp [e] at hn
  have hb : 1 ≤ b := by unfold b; omega
  by_cases small : h < 6
  · have base : 2^(16*cutoff (0+6)+8) ≤ N := by
      have : 16*cutoff (0+6)+8 ≤ l :=
        le_trans (by decide : 16*cutoff (0+6)+8 ≤ 328) hn
      exact (Nat.pow_le_pow_right (by decide) this).trans (Nat.pow_log_le_self _ hp)
    obtain ⟨p,lo,hi,lb,px,mo,dist⟩ := at_scale base
    exact ⟨p,lo,hi,lb,px,mo,by change h < _; omega⟩
  have hl : h ≤ l := Nat.div_le_self _ _
  have prod : 32*b*h ≤ l := Nat.mul_div_le _ _
  have bound : 16*cutoff (h-6+6)+8 ≤ l := by
    rw [Nat.sub_add_cancel (by omega : 6 ≤ h)]
    have a : Nat.log 2 h + 1 ≤ b := Nat.add_le_add_right (Nat.log_mono_right hl) _
    have u := Nat.mul_le_mul_right h a
    rw [mul_assoc] at prod
    unfold cutoff
    change 328 ≤ l at hn
    omega
  have big : 2^(16*cutoff (h-6+6)+8) ≤ N :=
    (Nat.pow_le_pow_right (by decide) bound).trans (Nat.pow_log_le_self _ hp)
  obtain ⟨p,lo,hi,lb,px,mo,dist⟩ := at_scale big
  exact ⟨p,lo,hi,lb,px,mo,by change h < _; omega⟩

end Gaps

end PracticalOrbit
