import Isolated
import PracticalSplit

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

lemma grow {x b N : ℕ} (xp : 0 < x) (hb : 1 < b) (hn : x^2 ≤ N) :
    ∃ j : ℕ, 0 < j ∧ N < (x*b^j)^2 ∧ (x*b^j)^2 ≤ b^2*N := by
  let j := Nat.log (b^2) (N/x^2)
  have hp : 0 < x^2 := by positivity
  have p : 0 < N/x^2 := Nat.div_pos hn hp
  have g : 1 < b^2 := one_lt_pow₀ hb (by decide)
  have h : x^2*(b^2)^j ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ p.ne')).trans (Nat.mul_div_le _ _)
  have lt : N < (b^2)^(j+1)*x^2 :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self g _)
  refine ⟨j+1,by omega,?_,?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm (j+1), pow_mul, mul_comm]
    exact lt
  rw [mul_pow, ← pow_mul, mul_comm (j+1), pow_mul, pow_succ' (b^2), mul_left_comm]
  exact Nat.mul_le_mul_left _ h

/-- Two coprime factors for practical bases carrying the same factor U.
One includes C and the other is a pure power of three. -/
theorem bases {h k C U N : ℕ} (eh : h = 3^k) (eu : U = 2*h)
    (cp : 1 < C) (co : Nat.Coprime 3 C) (hn : (U*C*C)^2 ≤ N) :
    ∃ R A : ℕ, 1 < R ∧ 1 < A ∧ C ∣ R ∧ 2 ∣ R ∧ R.Coprime A ∧
      Ready (U*R) ∧ Ready (U*A) ∧ N < (U*R)^2 ∧ (U*R)^2 ≤ 4*N ∧
      N < (U*A)^2 ∧ (U*A)^2 ≤ 9*N := by
  have hp : 0 < h := by rw [eh]; positivity
  have up : 0 < U := by omega
  have hl : U ≤ U*C := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : (U*C)^2 ≤ N := (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right (U*C) (by omega : 0 < C)) _).trans hn
  have h₂ : U^2 ≤ N := (Nat.pow_le_pow_left hl _).trans h₁
  obtain ⟨e,ep,lo,hi⟩ := grow (by positivity : 0 < U*C) (by decide : 1 < 2) h₁
  obtain ⟨b,bp,l,u⟩ := grow up (by decide : 1 < 3) h₂
  have ec : C < 2^e := Nat.lt_of_mul_lt_mul_left
    ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hn.trans_lt lo))
  have big : 1 < C*2^e := by
    have := Nat.le_mul_of_pos_right C (by positivity : 0 < 2^e)
    omega
  have ca : (C*2^e).Coprime (3^b) :=
    (co.mul_right ((show Nat.Coprime 3 2 by decide).pow_right e)).symm.pow_right b
  refine ⟨C*2^e,3^b,big,one_lt_pow₀ (by decide) bp.ne',dvd_mul_right _ _,
    dvd_mul_of_dvd_right (dvd_pow_self _ ep.ne') _,ca,?_,?_,?_,?_,l,u⟩
  · have rd := Split.ready_dilate (ready_three_pow k) e
    have ext : Ready (2*(2^e*3^k*C)) := ready_extend rd (by omega)
      (le_trans ec.le ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^k)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))))
    rw [eu, eh]
    convert ext using 1
    ring
  · rw [eu,eh,mul_assoc,← pow_add]
    exact ready_three_pow _
  · rwa [← mul_assoc]
  rwa [← mul_assoc]

end Gaps

end PracticalOrbit
