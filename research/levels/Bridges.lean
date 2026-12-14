import DoubleCenter

/-!
# Passing the factor two

Take two adjacent levels l and l+1. At each one we can cover a
full interval of length d-1 starting at the center determined by
some representation of the level. To bridge their endpoints it
suffices to have one offset of intermediate size on a level
congruent to one modulo three. If neither is such a level, use
a larger positive offset on level l-1.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l q d : ℕ} {P : ℕ → Prop}

def Core (P : ℕ → Prop) (l d : ℕ) : Prop :=
  ∃ H, Size l H ∧ 65 * H ≤ l ∧
    ∀ n, d * l + (l + H) ≤ n → n + 2 ≤ d * l + (l + H) + d → P n

theorem central_interval (basis : Source q d P) (h : 29996 ≤ l) (hl : l + 1 ≤ q)
    (fit : 49 * l ≤ 100 * (d + 1)) :
    Core P l d := by
  have f {x y z : ℕ} (i : x^2 ≤ y^2) (j : 3 * y^2 ≤ 3 * x^2 + 8 * l)
      (e : x^2 + y^2 + z^2 = 8 * l + 3) : Core P l d := by
    obtain ⟨H, D, u, v, t, w, A, B⟩ := pair basis (by omega) (by omega) i e
    have hit := center (R := D) (k := D) basis h hl fit v (by omega) A B
    exact ⟨H, v, u, fun n a b => hit n (by omega) (by omega)⟩
  obtain ⟨x, y, z, xy, yz, _, e⟩ := initial (by omega : 1 ≤ l)
  have a := Nat.pow_le_pow_left xy 2
  have b := Nat.pow_le_pow_left yz 2
  by_cases k : 3 * y^2 ≤ 3 * x^2 + 8 * l
  · exact f a k e
  have m := (odd_point e).1
  have t : 1 ≤ x^2 := by exact one_le_pow₀ (by omega)
  exact f (z := x) b (by omega) (by omega)

theorem bridge (basis : Source q d P) (h : 29996 ≤ l) (hl : l + 2 ≤ q)
    (fit : 49 * (l + 1) ≤ 100 * (d + 1)) (start : 2 * d ≤ l + 1)
    (n : ℕ) (lo : d * (l + 1) + (l + 1) ≤ n) (hi : n ≤ d * (l + 1) + (l + 1) + d) :
    P n := by
  obtain ⟨H, t, a, A⟩ := central_interval basis h (by omega) (by omega)
  obtain ⟨F, s, b, B⟩ := central_interval basis (by omega) hl fit
  have f := size_lower (by omega) s
  rw [Nat.mul_succ] at lo hi B
  by_cases right : d * l + d + (l + 1 + F) ≤ n
  · exact B n right (by omega)
  by_cases left : n + 2 ≤ d * l + (l + H) + d
  · exact A n (by omega) left
  by_cases r : l % 3 = 1
  · obtain ⟨G, D, w, _, i, j, _, C⟩ :=
      sample basis (by omega) (by omega) (Sphere.middle (by omega) r) (by decide)
    have u := compare_heights (by omega) (by omega) w t
    have v := compare_heights (by omega) (by omega) s w
    exact C n (by omega) (by omega)
  by_cases r' : (l + 1) % 3 = 1
  · obtain ⟨G, D, w, c, i, j, C, _⟩ :=
      sample basis (by omega) (by omega) (Sphere.middle (by omega) r') (by decide)
    have u := compare_heights (by omega) (by omega) w t
    have v := compare_heights (by omega) (by omega) s w
    rw [Nat.mul_succ] at C
    exact C n (by omega) (by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
  have r₀ : l % 3 = 1 := by omega
  obtain ⟨G, D, w, _, i, j, _, C⟩ :=
    sample basis (by omega) (by omega) (Sphere.distant (by omega) r₀) (by decide)
  have u := compare_heights (by omega) (by omega) w t
  have v := compare_heights (by omega) (by omega) s w
  rw [Nat.mul_succ] at left right
  exact C n (by omega) (by omega)

end Levels.Twice
