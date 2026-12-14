import Separation
import Symmetry
import Thirds

/-!
# From an approximate axis to an exact one

The axis transports under both legal moves by uniqueness. At each
induction step divide the original cross product by the known power
of three. Both moves still take this vector to integral vectors.
Perpendicularity then supplies one more factor of three.
-/

namespace Levels.Sphere

variable {g : Zone} {v a : V}

theorem aligned (cert : Cert g) (h : Fails g v) (p : Axis g a) (q : Near g v a) :
    Align v a := by
  obtain ⟨b, i, j, t⟩ := all_points cert h
  have m : 0 < v.norm := by
    have := norm_nonneg v
    have := h.1
    omega
  rwa [unique m p i q j]

theorem orthogonal {w : V} {k : ℤ} (p : k ≠ 0) (e : v.cross a = V.smul k w) :
    v.dot w = 0 := by
  have s : v.dot (v.cross a) = 0 := by simp only [V.dot, V.cross]; ring
  rw [e] at s
  have t : k * v.dot w = 0 := by
    simp only [V.smul, V.dot] at s ⊢
    linarith only [s]
  exact (mul_eq_zero.mp t).resolve_left p

theorem cancel {u w : V} {k : ℤ} (p : k ≠ 0) (e : V.smul k u = V.smul k w) : u = w :=
  V.ext (mul_left_cancel₀ p (congrArg V.x e))
    (mul_left_cancel₀ p (congrArg V.y e)) (mul_left_cancel₀ p (congrArg V.z e))

theorem flip_mul (k : ℤ) (i : Dir) (v : V) : flip i (V.smul k v) = V.smul k (flip i v) := by
  apply V.ext <;> simp only [flip, V.sub, V.smul, V.dot] <;> ring

theorem commute (j k : ℤ) (v : V) : V.smul j (V.smul k v) = V.smul k (V.smul j v) := by
  apply V.ext <;> simp only [V.smul] <;> ring

theorem lift_power (cert : Cert g) (h : Fails g v) (p : Axis g a) (q : Near g v a)
    (n : ℕ) : ∃ w, v.cross a = V.smul (3^n) w := by
  induction n generalizing v a with
  | zero =>
    exact ⟨v.cross a, by apply V.ext <;> simp [V.smul]⟩
  | succ n ih =>
    obtain ⟨w, e⟩ := ih h p q
    have pos : (3 : ℤ)^n ≠ 0 := by positivity
    have J : Align v w := by
      intro i valid
      obtain ⟨v', t⟩ := step valid
      obtain ⟨a', s⟩ := step (aligned cert h p q i valid)
      have i₁ : v'.norm = v.norm := keep_dot t t
      have i₂ : a'.norm = a.norm := keep_dot s s
      have i₃ := keep_dot t s
      have p' : Axis g a' := by simpa only [Axis, i₂] using p
      have q' : Near g v' a' := by simpa only [Near, i₁, i₂, i₃] using q
      obtain ⟨b, u⟩ := ih (h.move i₁) p' q'
      have f := keep_cross t s
      rw [e, flip_mul, u, commute] at f
      exact valid_of_step (cancel pos f)
    obtain ⟨b, t⟩ := next_digit h.1 (orthogonal pos e) J
    refine ⟨b, ?_⟩
    rw [e, t, pow_succ]
    apply V.ext <;> simp only [V.smul] <;> ring

theorem all_powers {v : V} (h : ∀ n : ℕ, ∃ w, v = V.smul (3^n) w) : v.norm = 0 := by
  have gt (n : ℕ) : (n : ℤ) < 3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.cast_succ]; omega
  have p := gt v.norm.toNat
  obtain ⟨w, e⟩ := h v.norm.toNat
  have t : v.norm = ((3 : ℤ)^v.norm.toNat)^2 * w.norm := by
    calc v.norm = (V.smul (3^v.norm.toNat) w).norm := congrArg V.norm e
         _ = _ := by simp only [V.norm, V.dot, V.smul]; ring
  have m := norm_nonneg v
  have n := norm_nonneg w
  by_cases r : w.norm = 0
  · rw [r, mul_zero] at t
    exact t
  have k : 1 ≤ w.norm := by omega
  have b := mul_le_mul_of_nonneg_left k (sq_nonneg ((3 : ℤ)^v.norm.toNat))
  nlinarith only [t, b, p, (show v.norm ≤ (v.norm.toNat : ℤ) by omega), m]

theorem parallel (cert : Cert g) (h : Fails g v) (p : Axis g a) (q : Near g v a) :
    (v.cross a).norm = 0 := all_powers (lift_power cert h p q)

end Levels.Sphere
