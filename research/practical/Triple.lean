import Family

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- Interpolate the three desired offsets at -1, 0 and 1. -/
def center (t : ℕ) := (t+1)*(17*t-12)

lemma center_add {t : ℕ} (ht : 9 ≤ t) : center t + 12 = t*(17*t+5) := by
  unfold center
  zify [show 12 ≤ 17*t by omega]
  ring

lemma center_sub {t : ℕ} (ht : 9 ≤ t) : center t - 10 = (t-1)*(17*t+22) := by
  have e : center t + 12 = (t-1)*(17*t+22)+22 := by
    rw [center_add ht]
    zify [show 1 ≤ t by omega]
    ring
  omega

lemma center_large {t : ℕ} (ht : 9 ≤ t) : t+40 ≤ center t := by
  have h := center_add ht
  nlinarith

lemma term_mod (k : ℕ) : term k ≡ 3609 [MOD 9240] ∨ term k ≡ 4929 [MOD 9240] := by
  induction k with
  | zero => left; decide +kernel
  | succ k ih =>
    rw [term_succ]
    right
    rcases ih with h|h <;> exact (h.pow 3).trans (by decide)

lemma center_mod (k : ℕ) :
    center (term k)%24 = 18 ∧ (center (term k)+2)%5 ≠ 0 ∧
      (center (term k)+2)%7 ≠ 0 := by
  have e := center_add (by have := term_large k; omega : 9 ≤ term k)
  have residue : (center (term k)+12)%9240 = 4422 ∨ (center (term k)+12)%9240 = 3102 := by
    rw [e]
    rcases term_mod k with h|h
    · left
      exact (h.mul ((h.mul_left 17).add_right 5)).trans (by decide : _ ≡ 4422 [MOD 9240])
    · right
      exact (h.mul ((h.mul_left 17).add_right 5)).trans (by decide : _ ≡ 3102 [MOD 9240])
  omega

lemma factors (k : ℕ) : 3 ∣ 17*term k-12 ∧ 5 ∣ 17*term k+22 ∧
    22 ∣ 17*term k+5 := by
  have := term_mod k
  unfold Nat.ModEq at this
  omega

lemma triple {t : ℕ} (ht : 9 ≤ t) (mid : Ready (2*t))
    (sides : Ready (t-1) ∧ Ready (3*(t+1)))
    (factors : 3 ∣ 17*t-12 ∧ 5 ∣ 17*t+22 ∧ 22 ∣ 17*t+5) :
    IsPractical (center t-10) ∧ IsPractical (center t) ∧ IsPractical (center t+12) := by
  obtain ⟨minus,plus⟩ := sides
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := factors
  refine ⟨ready_iff.mp ?_,ready_iff.mp ?_,ready_iff.mp ?_⟩
  · clear hu hw
    have f := minus.mul (r := 5) (by decide) (by omega)
    rw [center_sub ht,hv,← mul_assoc]
    exact f.mul (by omega) (by omega)
  · clear hv hw
    rw [center,hu,← mul_assoc,mul_comm (t+1) 3]
    exact plus.mul (r := u) (by omega) (by omega)
  clear hu hv
  have f := mid.mul (r := 11) (by decide) (by omega)
  rw [center_add ht,hw,show t*(22*w) = 2*t*11*w by ring]
  exact f.mul (by omega) (by omega)

theorem three_practical (k : ℕ) :
    IsPractical (center (term k)-10) ∧ IsPractical (center (term k)) ∧
      IsPractical (center (term k)+12) := by
  exact triple (by have := term_large k; omega) (term_ready k) (sides k) (factors k)

end Runs

end PracticalOrbit
