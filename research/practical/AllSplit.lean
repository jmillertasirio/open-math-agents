import Transfer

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

/-- When d divides z, take both practical bases divisible by d.
The resulting spacing estimate gains that common factor. -/
theorem split_high {z d b k l : ℕ} (hz : 0 < z) (ed : d = 2^k)
    (eb : b = 2^l) (hb : 1 < b) (le : z ≤ 8*(d*b*(d*b))) (div : d ∣ z) :
    Near z (12*d*b^2) := by
  by_cases small : z ≤ 12*d*b^2
  · exact (near_trivial hz).mono small
  obtain ⟨w, hw⟩ : d ∣ z := div
  obtain ⟨a, ha, ha', oa, ra⟩ := seed_three (by decide : 0 < 1) (by omega : 1 < 2*b)
  rw [one_mul] at ha ha'
  have ca : a.Coprime b := by rw [eb]; exact (Nat.coprime_two_right.mpr oa).pow_right _
  obtain ⟨y,co,l,u⟩ := spaced (by omega) hb ca w
  have r₁ : Ready (2*(d*a)) := by rw [ed]; exact ready_dilate ra _
  have r₂ : Ready (2*(d*b)) := by rw [ed,eb]; exact ready_dilate (ready_double _) _
  have le' : z + 12*d*b^2 ≤ 8*(d*a*(d*a)) := by
    have h : 4*(d*b*(d*b)) ≤ d*a*(d*a) := by
      rw [show 4*(d*b*(d*b)) = d*(2*b)*(d*(2*b)) by ring]
      gcongr
    omega
  apply from_product (y := y) r₁ r₂ le' le (by omega)
  · rw [hw, mul_assoc]
    exact co.mul_left' d
  · rw [hw, mul_assoc d, mul_left_comm]
    exact Nat.mul_le_mul_left _ l
  calc
    2*(d*a*y) = d*(2*(a*y)) := by ring
    _ ≤ d*(w + 2*(a*b)) := Nat.mul_le_mul_left _ u
    _ ≤ d*(w + 2*(3*(2*b)*b)) := by gcongr
    _ = z + 12*d*b^2 := by rw [hw]; ring

theorem via_criterion {z B K W c : ℕ} (hz : 0 < z) (f : Criterion B K W c z) :
    Near z (c*B^2/K) := by
  obtain ⟨h,w,ow,eq⟩ := Nat.exists_eq_two_pow_mul_odd hz.ne'
  by_cases low : 1024*2^h ≤ W
  · exact split_low ow hz f rfl eq low
  obtain ⟨s,es⟩ := f.seed
  let d := 2^(s-10)
  let b := 1024*W
  have kp := f.kp
  have kd := f.kd
  have exp : 10 ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by omega : (2:ℕ)^10 ≤ 2^s)
  have ew : W = 1024*d := by
    rw [es,show (1024:ℕ) = 2^10 by decide]
    unfold d
    rw [← pow_add, Nat.add_sub_of_le exp]
  have eb : b = 2^(10+s) := by unfold b; rw [es,pow_add]; rfl
  have dv : d ∣ z := by
    have diff : s-10 ≤ h :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by change d ≤ 2^h; omega)
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 diff) _
  have prod : d*b = W*W := by unfold b; rw [← mul_assoc,mul_comm d,← ew]
  have bot : B ≤ d*b := by rw [prod]; exact f.bot
  have top : d*b ≤ 2*B := by rw [prod]; exact f.top
  have large : z ≤ 8*(d*b*(d*b)) := f.room.trans (by rw [sq]; gcongr)
  apply (split_high hz (rfl : d = 2^(s-10)) eb (by unfold b; omega) large dv).mono
  rw [Nat.le_div_iff_mul_le kp]
  calc
    12*d*b^2*K ≤ 12*d*b^2*d := Nat.mul_le_mul_left _ (by omega)
    _ = 12*(d*b)*(d*b) := by ring
    _ ≤ 12*(2*B)*(2*B) := by gcongr
    _ = 48*B^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ f.cmin

theorem split_scale {z D K P : ℕ} (hz : 0 < z) (f : Sizes D K P)
    (hz' : z ≤ D^6) : Near z (348*D^6/K) := by
  simpa only [← pow_mul] using via_criterion hz (f.toCriterion hz')

end Split

end PracticalOrbit
