import Spin

/-!
# Uniqueness of the indicated axis

The closest pair to distinguish has squared lengths 17 and 50
and dot product 29. Projection perpendicular to the original point
gives a strict separation using only integer arithmetic.
-/

namespace Levels.Sphere

theorem norm_nonneg (v : V) : 0 ≤ v.norm := by
  rw [norm_sq]
  positivity

theorem eq_zero {v : V} (e : v.norm ≤ 0) : v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  rw [norm_sq] at e
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

theorem cauchy (v a : V) : (v.dot a)^2 ≤ v.norm * a.norm := by
  have e : (v.dot a)^2 + (v.cross a).norm = v.norm * a.norm := by
    simp only [V.norm, V.cross, V.dot]
    ring
  linarith only [e, norm_nonneg (v.cross a)]

theorem projection (v a b : V) :
    (v.norm * a.dot b - v.dot a * v.dot b)^2 ≤
    (v.norm * a.norm - (v.dot a)^2) * (v.norm * b.norm - (v.dot b)^2) := by
  have u (s t : V) : (v.cross s).dot (v.cross t) = v.norm * s.dot t - v.dot s * v.dot t := by
    simp only [V.cross, V.norm, V.dot]
    ring
  have w := cauchy (v.cross a) (v.cross b)
  unfold V.norm at w ⊢
  rw [u, u, u] at w
  simp only [V.norm, sq] at w ⊢
  exact w

theorem compare_squares {x y : ℤ} (h : 0 ≤ y) (e : x^2 ≤ y^2) : x ≤ y := by
  by_contra! n
  nlinarith only [e, mul_pos (show 0 < x - y by omega) (show 0 < x + y by omega)]

theorem bound {k M A B X Y C U W : ℤ}
    (m : 0 < M) (s : 1 ≤ k) (a : 0 ≤ A) (b : 0 ≤ B)
    (x : 0 ≤ X) (y : 0 ≤ Y)
    (l : (k - 1) * A * M ≤ k * X * X) (r : (k - 1) * B * M ≤ k * Y * Y)
    (by' : Y^2 ≤ M * B)
    (p : (M * C - X * Y)^2 ≤ (M * A - X^2) * (M * B - Y^2))
    (u : U^2 ≤ (k - 1)^2 * A * B) (w : A * B ≤ W^2) (pos : 0 ≤ W) :
    U - W ≤ k * C := by
  have k₁ : 0 ≤ k - 1 := by omega
  have k₀ : 0 ≤ k := by omega
  have f : U * M ≤ k * X * Y := by
    apply compare_squares (by positivity)
    have q := mul_le_mul l r (by positivity) (by positivity)
    have t := mul_le_mul_of_nonneg_right u (sq_nonneg M)
    linarith only [q, t]
  have e : k * (X * Y - M * C) ≤ W * M := by
    apply compare_squares (by positivity)
    have i : k * (M * A - X^2) ≤ M * A := by linarith only [l]
    have j : k * (M * B - Y^2) ≤ M * B := by linarith only [r]
    have q := mul_le_mul i j (mul_nonneg k₀ (sub_nonneg.mpr by')) (by positivity)
    have t := mul_le_mul_of_nonneg_right w (sq_nonneg M)
    have g := mul_le_mul_of_nonneg_left p (sq_nonneg k)
    linarith only [q, t, g]
  apply le_of_mul_le_mul_right _ m
  linarith only [e, f]

theorem inner_product {v a b : V} {g : Zone} {U W : ℤ}
    (m : 0 < v.norm) (s : 1 ≤ g.size)
    (l : Near g v a) (r : Near g v b)
    (u : U^2 ≤ (g.size - 1)^2 * a.norm * b.norm)
    (w : a.norm * b.norm ≤ W^2) (pos : 0 ≤ W) :
    U - W ≤ g.size * a.dot b :=
  bound m s (norm_nonneg a) (norm_nonneg b) l.1 r.1 l.2 r.2
    (cauchy v b) (projection v a b) u w pos

theorem same_axis {a b : V} (h : a.norm + b.norm ≤ 2 * a.dot b) : a = b := by
  have t : (a.sub b).norm = a.norm + b.norm - 2 * a.dot b := by
    simp only [V.norm, V.sub, V.dot]
    ring
  obtain ⟨p, q, r⟩ := eq_zero (show (a.sub b).norm ≤ 0 by omega)
  simp only [V.sub, sub_eq_zero] at p q r
  exact V.ext p q r

theorem unique {v a b : V} {g : Zone} (m : 0 < v.norm)
    (i : Axis g a) (j : Axis g b) (l : Near g v a) (r : Near g v b) : a = b := by
  have h := cauchy a b
  have H (U W : ℤ) := inner_product (g := g) (U := U) (W := W) m (by unfold Axis at i; omega) l r
  rcases i with ⟨s, p|p⟩|⟨s, p|p⟩ <;> rcases j with ⟨t, q|q⟩|⟨t, q|q⟩ <;>
    try omega
  · have f := H (U := 1089) (W := 11) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    exact same_axis (by omega)
  · have f := H (U := 464) (W := 5) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    rw [p, q] at h
    nlinarith only [h, (show 5 ≤ a.dot b by omega)]
  · have f := H (U := 464) (W := 5) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    rw [p, q] at h
    nlinarith only [h, (show 5 ≤ a.dot b by omega)]
  · have f := H (U := 198) (W := 2) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    exact same_axis (by omega)
  · have f := H (U := 6783) (W := 17) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    exact same_axis (by omega)
  · have f := H (U := 11631) (W := 30) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    rw [p, q] at h
    nlinarith only [h, (show 30 ≤ a.dot b by omega)]
  · have f := H (U := 11631) (W := 30) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
    rw [s] at f
    rw [p, q] at h
    nlinarith only [h, (show 30 ≤ a.dot b by omega)]
  have f := H (U := 19950) (W := 50) (by rw [s, p, q]; decide) (by rw [p, q]; decide) (by decide)
  rw [s] at f
  exact same_axis (by omega)

end Levels.Sphere
