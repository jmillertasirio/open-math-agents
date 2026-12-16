import DivisorGap

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- An explicit convenient exponential bound from Chebyshev's function. -/
lemma lcm_bound (t : ℕ) : Nat.lcmUpto t ≤ 2^(8*t) := by
  have pos : 0 < (Nat.lcmUpto t : ℝ) := by exact_mod_cast Nat.lcmUpto_pos t
  have lim : (Nat.lcmUpto t : ℝ) ≤ 2^(8*t) := by
    rw [← Real.log_le_log_iff pos (by positivity), ← Chebyshev.psi_eq_log_lcmUpto,
      Real.log_pow]
    have e : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    refine (Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ (t:ℝ))).trans ?_
    push_cast
    rw [e, mul_comm (8*(t:ℝ)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by positivity)
  exact_mod_cast lim

lemma divides_lcm {t j : ℕ} (pos : 0 < j) (le : j ≤ t) : j ∣ Nat.lcmUpto t :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨pos, le⟩)

lemma le_lcm {t : ℕ} (ht : 0 < t) : t ≤ Nat.lcmUpto t :=
  Nat.le_of_dvd (Nat.lcmUpto_pos _) (divides_lcm ht le_rfl)

/-- Remove all factors of three. The remaining modulus still catches
every divisor up to t of any integer coprime to three. -/
lemma remove_three {t : ℕ} (ht : 4 ≤ t) :
    ∃ R, 1 < R ∧ R ≤ Nat.lcmUpto t ∧ Nat.Coprime 3 R ∧ 4 ∣ R ∧
      ∀ i, 0 < i → i ≤ t → ¬3 ∣ i → i ∣ R := by
  obtain ⟨k,R,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.lcmUpto_ne_zero t) 3 (by decide)
  have co := Nat.prime_three.coprime_iff_not_dvd.mpr nd
  have all (i : ℕ) (hp : 0 < i) (hi : i ≤ t) (ne : ¬3 ∣ i) : i ∣ R := by
    have hd := divides_lcm hp hi
    rw [eq] at hd
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr ne).symm.pow_right k).dvd_of_dvd_mul_left hd
  have four := all 4 (by decide) ht (by decide)
  have pos := Nat.lcmUpto_pos t
  have rp : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at eq; omega
  refine ⟨R, by have := Nat.le_of_dvd rp four; omega, ?_, co, four, all⟩
  rw [eq]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem multiple_three {h T x : ℕ} (size : cutoff h+h ≤ T) (ht : 3 ∣ T)
    (div : ∀ i, 0 < i → i ≤ cutoff h → ¬3 ∣ i → i ∣ T)
    (left : x ≤ T+h) (right : T ≤ x+h) (px : IsPractical x) : 3 ∣ x := by
  by_contra nd
  have eq := rigid px (by omega : cutoff h ≤ x) left right
    (fun i hi le dv => div i hi le (fun hd => nd (hd.trans dv)))
  exact nd (eq.symm ▸ ht)

/-- The two summands cannot both be multiples of three. -/
theorem gap {p H : ℕ} (hp : 4 ≤ p) (hp3 : 3 ∣ p)
    (size : cutoff (H+6)+(H+6) ≤ p-6)
    (div : ∀ i, 0 < i → i ≤ cutoff (H+6) → ¬3 ∣ i → i ∣ p-6) :
    p+H < q p := by
  obtain ⟨lt,_,px,py⟩ := q_ready hp
  by_contra! small
  have h3 : 3 ∣ p-6 := Nat.dvd_sub hp3 (by decide)
  have x := multiple_three size h3 div (by omega) (by omega) px
  have y := multiple_three size h3 div (by omega) (by omega) py
  omega

end Gaps

end PracticalOrbit
