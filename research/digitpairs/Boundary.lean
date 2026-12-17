import Word

namespace DigitPairs

theorem val_two_ten : padicValNat 2 10 = 1 := by
  rw [show 10 = 2*5 by rfl, padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]

theorem val_five_ten : padicValNat 5 10 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show 10 = 5*2 by rfl, padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]

theorem parity_obstruction {p R S x y : ℕ} (hp : p.Prime)
    (h10 : padicValNat p 10 = 1) (hr : ¬p ∣ R) (hs : ¬p ∣ S)
    (hx : 0 < x) (hy : 0 < y) (he : x^2*S = y^2*(10*R)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hr' : R ≠ 0 := fun h => hr (by rw [h]; exact dvd_zero _)
  have hs' : S ≠ 0 := fun h => hs (by rw [h]; exact dvd_zero _)
  have h := congrArg (padicValNat p) he
  rw [padicValNat.mul (by positivity) hs',
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by decide) hr',
    padicValNat.eq_zero_of_not_dvd hr, padicValNat.eq_zero_of_not_dvd hs, h10,
    padicValNat.pow, padicValNat.pow] at h
  omega

/-- The first differing digit gives opposite valuation parity at two or five.
The mathematical observation is due to @manolosake, 2 December 2026. -/
theorem top_obstruction (b t : Digit) (v : List Digit) (x y : ℕ)
    (ht : (b::v).getLast (by simp) = t)
    (hx : 0 < x) (hy : 0 < y) (hj : 0 < readEdges edgeDifference t (b::v))
    (he : x^2 * readEdges edgeDifference t (b::v) = y^2 * (9*value (b::v)+b.val)) :
    False := by
  induction v with
  | nil =>
    change b = t at ht
    subst t
    simp [readEdges, edgeDifference] at hj
  | cons a s ih =>
    have hl : (a::s).getLast (by simp) = t := ht
    rw [readEdges, List.headD_cons] at hj he
    rw [value_cons,
      show 9*(b.val + 10*value (a::s)) + b.val = 10*(9*value (a::s) + b.val) by ring] at he
    by_cases h : a = b
    · subst a
      rw [show edgeDifference b b = 0 by simp [edgeDifference],zero_add] at he hj
      apply ih hl (by omega)
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10)
      linear_combination he
    have hn : a.val ≠ b.val := mt Fin.ext h
    rw [value_cons] at he
    by_cases hu : 2 ∣ edgeDifference b a
    · apply parity_obstruction (p := 5) (by decide) val_five_ten _ _ hx hy he
      · unfold edgeDifference at hu
        omega
      · unfold edgeDifference at hu ⊢
        omega
    · apply parity_obstruction (p := 2) (by decide) val_two_ten _ _ hx hy he
      · unfold edgeDifference at hu
        omega
      · omega

theorem Leading.nonconstant {b : Digit} {v hi : List Digit} {e i j : ℕ}
    (L : Leading b v hi e i j) : ¬ base (b::v) ∣ 9*value (b::v) := by
  intro hd
  obtain ⟨hb,he⟩ := constant_cycle hd
  have ho := L.output
  rw [he, zero_add] at ho
  have hj : 0 < headDiff b hi := by
    by_contra! hn
    have hj := L.jpos
    rw [show headDiff b hi = 0 by omega] at ho
    have h0 : 0 < j^2 := by positivity
    simp only [mul_zero] at ho
    omega
  have heq : i^2 * (base (b::v)*headDiff b hi) =
      j^2 * (value (b::v)+base (b::v)*value (b::hi)) := by rw [←L.input,←ho]; ring
  apply top_obstruction b ((b::hi).getLast (by simp)) hi (3*i) j rfl
    (Nat.mul_pos (by decide) L.ipos) L.jpos hj
  apply Nat.eq_of_mul_eq_mul_left (base_properties b v).1
  change base (b::v) * ((3*i)^2 * headDiff b hi) = _
  linear_combination 9*heq + j^2*hb

end DigitPairs
