import PracticalSplit

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- A simple one-sided spacing estimate for a residue class. -/
lemma spaced {a d : ℕ} (ha : 0 < a) (hd : 1 < d) (co : a.Coprime d) (w : ℕ) :
    ∃ y, a*y ≡ w [MOD d] ∧ w ≤ 2*(a*y) ∧ 2*(a*y) ≤ w + 2*(a*d) := by
  let t := w / (2*a)
  have bot : 2*a*t ≤ w := Nat.mul_div_le _ _
  have top : w < (t+1)*(2*a) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by unfold t; omega)
  rw [mul_assoc] at bot
  rw [mul_comm, mul_assoc, mul_add, mul_one] at top
  obtain ⟨r,hr,hdr,cr⟩ := residue hd co (w - a*t)
  refine ⟨t+r, ?_, ?_, ?_⟩
  · rw [mul_add]
    have h := cr.add_left (a*t)
    rwa [Nat.add_sub_of_le (by omega : a*t ≤ w)] at h
  · rw [mul_add]
    have := Nat.le_mul_of_pos_right a hr
    omega
  rw [mul_add]
  have := Nat.mul_le_mul_left a hdr
  omega

/-- If the seed d divides z we can use two practical bases sharing
a factor d. The error is then cubic in d for z as large as d^4. -/
theorem split_high {z d k : ℕ} (hz : 0 < z) (ed : d = 2^k) (hd : 1 < d)
    (le : z ≤ d*d*(d*d)) (div : d ∣ z) : Near z (6*d^3) := by
  by_cases small : z ≤ 6*d^3
  · exact (near_trivial hz).mono small
  obtain ⟨w, hw⟩ : d ∣ z := div
  obtain ⟨a, ha, ha', oa, ra⟩ := seed_three (by decide : 0 < 1) hd
  rw [one_mul] at ha ha'
  have ca : a.Coprime d := by rw [ed]; exact (Nat.coprime_two_right.mpr oa).pow_right _
  obtain ⟨y,co,l,u⟩ := spaced (by omega) hd ca w
  have r₁ : Ready (2*(d*a)) := by rw [ed]; exact ready_dilate ra _
  have r₂ : Ready (2*(d*d)) := by rw [ed]; exact ready_dilate (ready_double _) _
  have le' : z ≤ d*a*(d*a) := le.trans (by gcongr)
  apply from_product (y := y) r₁ r₂ le' le (by omega)
  · rw [hw, mul_assoc]
    exact co.mul_left' d
  · rw [hw, mul_assoc d, mul_left_comm]
    exact Nat.mul_le_mul_left _ l
  calc
    2*(d*a*y) = d*(2*(a*y)) := by ring
    _ ≤ d*(w + 2*(a*d)) := Nat.mul_le_mul_left _ u
    _ ≤ d*(w + 2*(3*d*d)) := by gcongr
    _ = z + 6*d^3 := by rw [hw]; ring

theorem split_scale {z D K P : ℕ} (hz : 0 < z) (f : Sizes D K P)
    (hz' : z ≤ D^6) : Near z (348*D^6/K) := by
  obtain ⟨h, w, ow, eq⟩ := Nat.exists_eq_two_pow_mul_odd hz.ne'
  by_cases low : 2^h < D*P
  · exact split_low ow hz f hz' rfl eq low
  obtain ⟨s, ed⟩ := f.seed
  let d := D*P
  have dv : d ∣ z := by
    rw [ed] at low
    rw [eq]
    unfold d
    rw [ed]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (by omega : 2^s ≤ 2^h))) _
  have hk : 4 ≤ K := by exact_mod_cast f.frame.hk
  have kp : K^2 ≤ P := by exact_mod_cast f.frame.kp
  have dp : 0 < D := by exact_mod_cast f.frame.hD
  have kd : K ≤ d :=
    (Nat.le_self_pow (by decide) K).trans (kp.trans (Nat.le_mul_of_pos_left _ dp))
  obtain ⟨bot, top⟩ : D^3 ≤ d*d ∧ d*d ≤ 2*D^3 := f.bounds
  have large : z ≤ d*d*(d*d) :=
    hz'.trans (by rw [show D^6 = D^3*D^3 by ring]; gcongr)
  apply (split_high hz ed (by omega) large dv).mono
  rw [Nat.le_div_iff_mul_le (by omega : 0 < K)]
  calc
    6*d^3*K ≤ 6*d^3*d := Nat.mul_le_mul_left _ kd
    _ = 6*(d*d)*(d*d) := by ring
    _ ≤ 6*(2*D^3)*(2*D^3) := by gcongr
    _ = 24*D^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Split

end PracticalOrbit
