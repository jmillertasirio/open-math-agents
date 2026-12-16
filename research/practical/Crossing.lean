import Window

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

lemma large_product {A D K P x y : ℤ} (f : Frame D K P) (ha : D*P ≤ A) (hx : D*P ≤ x)
    (hy : D^3 ≤ 2*y) : D^6 ≤ 2*A*x*y := by
  have dp := f.hD
  have pp := f.hP
  have ap : 0 ≤ A := le_trans (by positivity) ha
  have xp : 0 ≤ x := le_trans (by positivity) hx
  calc
    D^6 = D^5*D := by ring
    _ ≤ D^5*P^2 := mul_le_mul_of_nonneg_left f.dp (by positivity)
    _ = (D*P)*(D*P)*D^3 := by ring
    _ ≤ A*x*(2*y) := by gcongr
    _ = 2*A*x*y := by ring

/-- Find a point on the quadratic path at which the product crosses z/2.
Only a bound for the jump at this point is needed. -/
theorem cross_product {D K P A z r d b e : ℤ} (f : Frame D K P) (ha : (D*P) ≤ A) (ha' : A < 3*(D*P))
    (hz : 0 < z) (hz' : z ≤ D^6) (lo : 2*(D*P) ≤ r) (up : r < 2*(D*P) + D)
    (nd : d ≠ 0) (hd : |d| ≤ K) (hb : -(D^3) ≤ b) (hb' : b ≤ 0)
    (he : 0 ≤ e) (he' : K*e < D^3) :
    ∃ j : ℤ, (D*P) ≤ R D r d j ∧ R D r d j ≤ 4*(D*P) ∧
      z ≤ 2*A*R D r d j*S D b e d j ∧
      K*(2*A*R D r d j*S D b e d j) ≤ K*z + 348*D^6 := by
  obtain ⟨J, hj, h₁, h₂⟩ := choose_end f nd hd
  let F := fun i => 2*A*R D r d i*S D b e d i
  have dp := f.hD
  have pp := f.hP
  have kp := f.hk
  have ap : 0 < A := lt_of_lt_of_le (by positivity) ha
  have rp : 0 < r := lt_of_lt_of_le (by positivity) lo
  have start : F 0 < z := by
    simp only [F, R, S, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb').trans_lt hz
  have finish : z ≤ F J :=
    hz'.trans (large_product f ha (coordR f lo up h₂).1 (coordS f hb he hj h₁))
  obtain ⟨i, hi, hij, before, after⟩ := cross hj start finish
  have ti := abs_time hi (by omega : i ≤ J) h₂
  have tj := abs_time (by omega : 0 ≤ i+1) hij h₂
  obtain ⟨low, high⟩ := coordR f lo up tj
  have hs : |S D b e d i| ≤ D^3 := by
    rw [abs_le]
    constructor
    · unfold S
      linarith only [hb, mul_nonneg he hi, show 0 ≤ 3*D^2*(d*i)^2 by positivity]
    by_contra! neg
    have : z ≤ F i := hz'.trans (large_product f ha (coordR f lo up ti).1 (by
      have : 0 ≤ D^3 := by positivity
      omega))
    omega
  have diff := step_product f hd he' ti tj hs (le_trans (by positivity) low) high
  refine ⟨i+1, low, high, after, ?_⟩
  have inc : K*(F (i+1) - F i) ≤ 348*D^6 := calc
    K*(F (i+1) - F i) = 2*A*(K*(R D r d (i+1) * S D b e d (i+1) -
        R D r d i * S D b e d i)) := by unfold F; ring
    _ ≤ 2*A*(29*(D*P)*D^3) := mul_le_mul_of_nonneg_left diff (by positivity)
    _ ≤ 2*(3*(D*P))*(29*(D*P)*D^3) := by gcongr
    _ = 174*D^5*P^2 := by ring
    _ ≤ 174*D^5*(2*D) := mul_le_mul_of_nonneg_left f.top (by positivity)
    _ = 348*D^6 := by ring
  change K*F (i+1) ≤ _
  linarith only [inc, mul_le_mul_of_nonneg_left before.le (by omega : 0 ≤ K)]

/-- A and z are the quantities to approximate. The congruence uses
the odd parts a and w, so that a common power of two can be restored later. -/
theorem near_product {k : ℕ} (pos : 0 < k) {D K P A z a w : ℤ}
    (hD : D = 2 ^ k) (f : Frame D K P) (dv : K ∣ D)
    (oa : Odd a) (ha : (D*P) ≤ A) (ha' : A < 3*(D*P)) (ow : Odd w)
    (hz : 0 < z) (hz' : z ≤ D^6) :
    ∃ x y : ℤ, (D*P) ≤ x ∧ x ≤ 4*(D*P) ∧ 0 < y ∧ a*x*y ≡ w [ZMOD D^3] ∧
      z ≤ 2*A*x*y ∧ K*(2*A*x*y) ≤ K*z + 348*D^6 := by
  obtain ⟨r,d,b,e,lo,up,nd,hd,hb,hb',he,he',congr⟩ := quadratic_path pos hD (by have := f.hk; omega) dv oa ow (D*P)
  obtain ⟨j, hl, hu, h₁, h₂⟩ :=
    cross_product f ha ha' hz hz' lo up nd hd hb hb' he he'
  have dp := f.hD
  have pp := f.hP
  have ap : 0 < A := lt_of_lt_of_le (by positivity) ha
  have rp : 0 < R D r d j := lt_of_lt_of_le (by positivity) hl
  refine ⟨_, _, hl, hu, ?_, congr j, h₁, h₂⟩
  by_contra! neg
  exact (hz.trans_le h₁).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)

lemma near_nat {k : ℕ} (pos : 0 < k) {D K P A z a w : ℕ}
    (hD : D = 2 ^ k) (f : Frame (D : ℤ) K P) (dv : K ∣ D)
    (oa : Odd a) (ha : (D*P) ≤ A) (ha' : A < 3*(D*P)) (ow : Odd w)
    (hz : 0 < z) (hz' : z ≤ D^6) :
    ∃ x y : ℕ, (D*P) ≤ x ∧ x ≤ 4*(D*P) ∧ 0 < y ∧ a*x*y ≡ w [MOD D^3] ∧
      z ≤ 2*A*x*y ∧ K*(2*A*x*y) ≤ K*z + 348*D^6 := by
  obtain ⟨x, y, hl, hu, hy, congr, left, right⟩ :=
    near_product pos (A := (A : ℤ)) (z := (z : ℤ)) (by exact_mod_cast hD) f (by exact_mod_cast dv)
      ((Int.odd_coe_nat a).mpr oa) (by exact_mod_cast ha) (by exact_mod_cast ha')
      ((Int.odd_coe_nat w).mpr ow) (by exact_mod_cast hz) (by exact_mod_cast hz')
  have hx : 0 ≤ x := le_trans (by positivity) hl
  lift x to ℕ using hx
  lift y to ℕ using hy.le
  refine ⟨x,y,by exact_mod_cast hl,by exact_mod_cast hu,by exact_mod_cast hy,
    Int.natCast_modEq_iff.mp ?_, by exact_mod_cast left, by exact_mod_cast right⟩
  push_cast
  exact congr

end Split

end PracticalOrbit
