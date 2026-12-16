import Modulus

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- In a short interval, produce a practical number which is 6 mod R
and divisible by 3. A large power of 3 supplies practicality. -/
theorem locate {R N : ℕ} (hr : 1 < R) (co : Nat.Coprime 3 R) (hn : 144*R^2 ≤ N) :
    ∃ p : ℕ, N < p ∧ p ≤ 2*N ∧ (p-N)^2 ≤ 144*N*R^2 ∧
      IsPractical p ∧ 3 ∣ p ∧ R ∣ p-6 := by
  have nr : 1 ≤ R^2 := Nat.one_le_pow _ _ (by omega)
  have np : 0 < N := by omega
  let k := Nat.log 9 N + 1
  let S := 3^k
  have sp : 0 < S := by unfold S; positivity
  have four : S^2 = 9^k := by unfold S; rw [← pow_mul, mul_comm k, pow_mul]; rfl
  have ss : N < S^2 := four.symm ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 9) N
  have up : S^2 ≤ 9*N := by
    rw [four]
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ np.ne')
  have err : (4*S*R)^2 ≤ 144*N*R^2 := calc
    (4*S*R)^2 = 16*S^2*R^2 := by ring
    _ ≤ 16*(9*N)*R^2 := by gcongr
    _ = 144*N*R^2 := by ring
  have small : 4*S*R ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine err.trans ?_
    rw [show 144*N*R^2 = N*(144*R^2) by ring, sq N]
    exact Nat.mul_le_mul_left _ hn
  let t := N/(2*S*R) + 1
  have l : N < 2*S*R*t := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*S*R)).mp (Nat.lt_succ_self _)
  have u : 2*S*R*t ≤ N + 2*S*R := by
    unfold t
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨v,hv,vr,cv⟩ := residue hr (co.pow_left k) 3
  let y := R*t+v
  let p := 2*S*y
  have ep : p = 2*S*R*t + 2*S*v := by unfold p y; ring
  have low : N < p := by omega
  have hi : p ≤ N + 4*S*R := by
    have := Nat.mul_le_mul_left (2*S) vr
    rw [show 4*S*R = 2*(2*S*R) by ring]
    omega
  have yp : 0 < y := by unfold y; omega
  have ys : y ≤ 4*S := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*S)
    rw [show 2*S*(4*S) = 8*S^2 by ring]
    change p ≤ _
    omega
  have r := ready_extend (ready_three_pow k) yp ys
  have div : 3 ∣ S := dvd_pow_self 3 (by unfold k; omega)
  refine ⟨p,low,by omega,(Nat.pow_le_pow_left (by omega : p-N ≤ 4*S*R) 2).trans err,
    ready_iff.mp (by rw [show p = 2*(3^k*y) by unfold p S; ring]; exact r),
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _,?_⟩
  have cm : p ≡ 6 [MOD R] := by
    have z : 2*S*R*t ≡ 0 [MOD R] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [ep, mul_assoc 2 S v]
    exact z.add (cv.mul_left 2)
  exact (Nat.modEq_iff_dvd' (by omega : 6 ≤ p)).mp cm.symm

/-- For every prescribed H, even among practical p congruent to 6 mod 12
there is an example with q(p)-p > H in every sufficiently large (N,2N].
For fixed H the witness is within a constant times sqrt(N) of N. -/
theorem gaps_in_intervals {H N : ℕ}
    (hn : 144*(Nat.lcmUpto (cutoff (H+6)))^2 ≤ N) :
    ∃ p : ℕ, N < p ∧ p ≤ 2*N ∧ (p-N)^2 ≤ 144*N*(Nat.lcmUpto (cutoff (H+6)))^2 ∧
      633 ≤ p ∧ IsPractical p ∧ p % 12 = 6 ∧ p+H < q p := by
  let L := cutoff (H+6)
  have lt : H+6 < L := cutoff_large _
  obtain ⟨R,hr,le,co,four,all⟩ := remove_three (by omega : 4 ≤ L)
  have big := le_lcm (by omega : 0 < L)
  have bigger : L ≤ (Nat.lcmUpto L)^2 := big.trans (Nat.le_self_pow (by decide) _)
  have bound : 144*R^2 ≤ N := (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left le 2)).trans hn
  obtain ⟨p,hp,hi,err,px,h3,dr⟩ := locate hr co bound
  change 144*(Nat.lcmUpto L)^2 ≤ N at hn
  have mod : 4 ∣ p-6 := four.trans dr
  refine ⟨p,hp,hi,err.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)),
    by omega,px,by omega,?_⟩
  exact gap (by omega) h3 (by change L+(H+6) ≤ _; omega)
    (fun i pos up nd => (all i pos up nd).trans dr)

end Gaps

end PracticalOrbit
