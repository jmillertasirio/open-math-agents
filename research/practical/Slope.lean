import Quadratic

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

/-- A rational approximation with positive denominator, a signed direction
and a one-sided error. Reduce the fraction, preserving the error bound. -/
lemma slope {L Q : ℤ} (lp : 0 < L) (qp : 0 < Q) (dv : Q ∣ L) (c : ℤ) :
    ∃ s q p e : ℤ, s^2 = 1 ∧ 0 < q ∧ q ≤ Q ∧ IsCoprime p q ∧
      0 ≤ e ∧ Q*e < L ∧ s*q*c = L*p + e := by
  obtain ⟨B,eb⟩ := dv
  have bp : 0 < B := pos_of_mul_pos_right (eb ▸ lp) qp.le
  obtain ⟨d,a,nd,dd,na,al,ca⟩ := small_slope qp bp c
  rw [← eb] at ca
  obtain ⟨b,eq⟩ := Int.modEq_iff_dvd.mp ca
  have small : Q*a < L := by rw [eb]; exact mul_lt_mul_of_pos_left al qp
  let g : ℤ := Int.gcd b |d|
  have gp : 0 < g := by
    unfold g
    exact_mod_cast Int.gcd_pos_of_ne_zero_right b (abs_ne_zero.mpr nd)
  obtain ⟨p,hp⟩ : g ∣ b := Int.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ : g ∣ |d| := Int.gcd_dvd_right _ _
  have qpos : 0 < q := pos_of_mul_pos_right (hq ▸ abs_pos.mpr nd) gp.le
  have smallq : q ≤ Q := by
    have le : q ≤ g*q := le_mul_of_one_le_left qpos.le (by omega)
    omega
  have cp : IsCoprime p q := by
    obtain ⟨u,v,be⟩ := (Int.gcd_dvd_iff (a := b) (b := |d|)).mp (dvd_refl _)
    change g = b*u+|d| *v at be
    rw [hp,hq] at be
    refine ⟨u,v,?_⟩
    apply mul_left_cancel₀ gp.ne'
    linear_combination -be
  let s := Int.sign d
  have sg : s^2 = 1 := by
    have es : s*|d| = d := Int.sign_mul_abs d
    apply mul_right_cancel₀ (show |d|^2 ≠ 0 from pow_ne_zero _ (abs_ne_zero.mpr nd))
    rw [← mul_pow, es, one_mul, sq_abs]
  let e := s*q*c-L*p
  have ae : a = g*e := by
    have sd : s*|d| = d := Int.sign_mul_abs d
    rw [hq] at sd
    rw [hp,← sd] at eq
    unfold e
    linear_combination -eq
  have ep : 0 ≤ e := nonneg_of_mul_nonneg_right (ae ▸ na) gp
  have le : e ≤ g*e := le_mul_of_one_le_left ep (by omega)
  refine ⟨s,q,p,e,sg,qpos,smallq,cp,ep,?_,by unfold e; ring⟩
  exact (mul_le_mul_of_nonneg_left (by omega : e ≤ a) qp.le).trans_lt small

end Refined

end PracticalOrbit
