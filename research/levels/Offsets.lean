import Limit
import Central
import Inner
import OuterBand
import Shoulder
import LocalGap
import FarGap

/-!
# Six guaranteed square differences

For any l ≥ 300 with l ≡ 1 modulo three there are points of norm
8l+3 with square differences in each of six intervals. The points
need not be the same. These provide offsets to cover intervals
on a level or reach those on nearby levels.
-/

namespace Levels.Sphere

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

def Between (l p q : ℕ) : Prop :=
  ∃ x y z : ℕ, x^2 + y^2 + z^2 = 8 * l + 3 ∧ x^2 ≤ y^2 ∧
    1000 * x^2 + p * (8 * l + 3) ≤ 1000 * y^2 ∧
    1000 * y^2 ≤ 1000 * x^2 + q * (8 * l + 3)

variable {l p q : ℕ} {v : V} {g : Zone}

theorem absolute {x y z : ℤ} (n : x * x + y * y + z * z = 8 * (l : ℤ) + 3)
    (a : (p : ℤ) * (8 * l + 3) ≤ 1000 * (y * y - x * x))
    (b : 1000 * (y * y - x * x) ≤ (q : ℤ) * (8 * l + 3)) :
    Between l p q := by
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  zify
  simp only [sq_abs]
  simp only [sq]
  have u : 0 ≤ (p : ℤ) * (8 * l + 3) := by positivity
  omega

theorem failed (r : l % 3 = 1) (n : v.norm = 8 * (l : ℤ) + 3)
    (i : g.lo = p) (j : g.hi = q) (bad : ¬Between l p q) : Fails g v := by
  refine ⟨by omega, ?_⟩
  intro w e h
  obtain ⟨d, a, b⟩ := h
  rw [e, n, i] at a
  rw [e, n, j] at b
  have m := e.trans n
  unfold V.norm V.dot at m
  apply bad
  cases d
  · exact absolute m a b
  · exact absolute (show w.x * w.x + w.z * w.z + w.y * w.y = 8 * (l : ℤ) + 3 by omega) a b
  · exact absolute (show w.y * w.y + w.x * w.x + w.z * w.z = 8 * (l : ℤ) + 3 by omega) a b
  · exact absolute (show w.y * w.y + w.z * w.z + w.x * w.x = 8 * (l : ℤ) + 3 by omega) a b
  · exact absolute (show w.z * w.z + w.x * w.x + w.y * w.y = 8 * (l : ℤ) + 3 by omega) a b
  exact absolute (show w.z * w.z + w.y * w.y + w.x * w.x = 8 * (l : ℤ) + 3 by omega) a b

theorem square_mod_eight (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases e : x % 8 <;> decide

theorem result (cert : Cert g) (h : 300 ≤ l) (r : l % 3 = 1)
    (i : g.lo = p) (j : g.hi = q) : Between l p q := by
  obtain ⟨x, y, z, xy, yz, _, _, e, t⟩ := solid h (by omega)
  let v : V := ⟨x,y,z⟩
  have n : v.norm = 8 * (l : ℤ) + 3 := by
    rw [norm_sq]
    dsimp only [v]
    exact_mod_cast e
  by_contra bad
  have u := failed r n i j bad
  obtain ⟨a, A, B, _, D⟩ := cert v (by unfold v; simp) (by unfold v; simp [xy])
    (by unfold v; simp [yz]) u
  have E := parallel cert u A B
  by_cases f₁ : a.norm = 11
  · rw [D f₁] at E
    obtain ⟨f, _, k⟩ := eq_zero E.le
    simp only [v, V.cross] at f k
    have := t (by omega) (by omega)
    omega
  have c : (v.dot a)^2 + (v.cross a).norm = v.norm * a.norm := by
    simp only [V.norm, V.dot, V.cross]
    ring
  have f := square_mod_eight (v.dot a)
  rw [n, E] at c
  unfold Axis at A
  rcases (show a.norm = 2 ∨ a.norm = 17 ∨ a.norm = 50 by omega) with m|m|m <;>
    rw [m] at c <;> omega

theorem close (h : 300 ≤ l) (r : l % 3 = 1) : Between l 0 240 :=
  result central_cert h r rfl rfl

theorem low (h : 300 ≤ l) (r : l % 3 = 1) : Between l 251 658 :=
  result inner_cert h r rfl rfl

theorem high (h : 300 ≤ l) (r : l % 3 = 1) : Between l 342 732 :=
  result outer_cert h r rfl rfl

theorem shoulder_band (h : 300 ≤ l) (r : l % 3 = 1) : Between l 177 638 :=
  result shoulder_cert h r rfl rfl

theorem middle (h : 300 ≤ l) (r : l % 3 = 1) : Between l 10 470 :=
  result localGap_cert h r rfl rfl

theorem distant (h : 300 ≤ l) (r : l % 3 = 1) : Between l 510 970 :=
  result farGap_cert h r rfl rfl

end Levels.Sphere
