import Factors

/-!
# Screened residues with a prescribed factor

The normalized grid calculation is unchanged. The product c*u replaces
the scale w. Only u needs to be smooth.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

theorem scaled_limit {K w t m : ℕ}
    (s : 13*unitSize*w ≤ 20*K ∧ 10*K ≤ 7*unitSize*w) (ht : t ≤ unitSize)
    (hm : w*t = 2*m) : width t * w ≤ K ∧ 50*K*(width t * w) ≤ 49*m^2 := by
  have hq : 0 < unitSize := by decide
  have hd : 20*unitSize*width t ≤ 7*t^2 := Nat.mul_div_le _ _
  have hsmall : 20 * width t ≤ 7 * unitSize := by
    apply Nat.le_of_mul_le_mul_left _ hq
    have ht2 := Nat.pow_le_pow_left ht 2
    nlinarith only [hd,ht2]
  constructor
  · have h := Nat.mul_le_mul_right w hsmall
    have hz := s.1
    rw [Nat.mul_assoc] at hz
    rw [Nat.mul_assoc,Nat.mul_assoc] at h
    omega
  · calc
      50*K*(width t*w) = (10*K)*(5*width t*w) := by ring
      _ ≤ (7*unitSize*w)*(5*width t*w) := Nat.mul_le_mul_right _ s.2
      _ ≤ 49*m^2 := by
        have h := Nat.mul_le_mul_right (7*w^2) hd
        have h₂ := congrArg (fun x : ℕ => x^2) hm
        nlinarith only [h,h₂]

theorem screened_of_failure {n K X c u : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (s : Frame K c u) :
    Screened (X / (c*u)) := by
  let w := c*u
  intro i hi j hj
  have hw : 0 < w := Nat.mul_pos hc (frame_pos s)
  obtain ⟨m,he,hm,hs⟩ := modulus hsz s hi hj
  unfold limit
  apply to_blocks hw
  change w * (period i / 2^j) = 2*m at he
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero,Nat.div_one] at he
    have h₁ := Nat.mul_le_mul_left w (period_spec hi).2.1
    rw [he,Nat.mul_comm w] at h₁
    have h₂ : 10*K ≤ 7*unitSize*w := s.2.2
    rw [Nat.mul_assoc] at h₂
    have hl : 5*K ≤ 7*m := by omega
    have h₃ := restriction (D:=K) hb hc hx bad hs hm le_rfl (Or.inl hl)
    have hq : 13*unitSize/20*w ≤ K := by
      have h := Nat.mul_le_mul_right w (Nat.div_mul_le_self (13*unitSize) 20)
      have h' : 13*unitSize/20*w*20 ≤ 20*K := by
        rw [Nat.mul_right_comm]
        exact h.trans s.2.1
      omega
    simp only [pow_zero, Nat.div_one, if_true, he]
    omega
  · have htwo : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
    have ht : period i / 2^j ≤ unitSize := by
      have h := (period_spec hi).2.2.1
      have h' := Nat.mul_le_mul_left unitSize htwo
      rw [Nat.mul_comm unitSize 2] at h'
      exact ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (h.trans_le h')).le
    obtain ⟨hk,hsize⟩ := scaled_limit s.2 ht he
    have h := restriction hb hc hx bad hs hm hk (Or.inr hsize)
    simpa only [he, if_neg hj0] using h

/-- The same small remainder occurs at each adjacent pair in the middle. -/
theorem remainder_pair {n K X c u : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (s : Frame K c u) (i : ℕ) (hl : 52 ≤ i) (hu : i < 64) :
    X % (c*u*period i) = X % (c*u*period (i+1)) ∧ 2*(X % (c*u*period i)) < K := by
  let w := c*u
  have h : Screened (X/w) := screened_of_failure hb hc hsz hx bad s
  have hw : 0 < w := Nat.mul_pos hc (frame_pos s)
  have hd (p : ℕ) : X%(w*p) = w*(X/w%p) + X%w := by
    have he := Nat.div_add_mod (X%(w*p)) w
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at he
    exact he.symm
  change X%(w*period i) = X%(w*period (i+1)) ∧ 2*(X%(w*period i)) < K
  rw [hd,hd]
  constructor
  · rw [rigid_step h i hl hu]
  · have h₁ := concentrated h i hl hu.le
    have h₂ := Nat.mul_le_mul_left w (show 20*(X/w%period i)+1 ≤ unitSize by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 20,Nat.mul_comm w unitSize] at h₂
    have h₃ : 13*unitSize*w ≤ 20*K := s.2.1
    rw [Nat.mul_assoc] at h₃
    have h₄ : 20 ≤ unitSize := by decide
    have h₅ := Nat.mul_le_mul_right w h₄
    have h₆ := Nat.mod_lt X hw
    omega

end Factor
end PentagonalTail
