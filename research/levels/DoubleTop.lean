import DoubleCenter
import DoubleRight

/-!
# The double quadratic range and a square-root term

For q large compared with d, use at most two joins, with last
level at most 2d+1. The height at that final level contributes
the square-root term.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l q d : ℕ} {P : ℕ → Prop}

theorem cross (basis : Source q d P) (h : 29996 ≤ l) (hl : l + 2 ≤ q)
    (fit : l ≤ 2 * d) {T : ℕ} (m : ∀ F, Size (l + 1) F → T ≤ F) :
    ∀ n, d * l + (l + l / 65) ≤ n → n + 2 ≤ d * (l + 1) + (l + 1 + T) + d → P n := by
  obtain ⟨x, y, z, a, b, c, xy, yz, e, i, j, t, w⟩ := twice_link h
  obtain ⟨H, k, R, hh, mh, uh, mk, _, _, _, width, A, B⟩ :=
    twice_arcs basis h (by omega) (by omega) xy yz e
  obtain ⟨F, s, V, ff, _, uf, ms, _, _, _, span, C, D⟩ :=
    twice_arcs basis (by omega) (by omega) (by omega) i j t
  have low := center basis h (by omega) (by omega) uh mk A B
  have high := center basis (by omega) hl (by omega) uf ms C D
  have hit := join low high (by rw [Nat.mul_succ]; omega)
  have f := m _ uf
  exact fun n p r => hit n (by omega) (by omega)

theorem last_height {F : ℕ} (big : 29996 ≤ 2 * d) (t : Size (2 * d + 1) F) :
    2 * Nat.sqrt (d + 1) + 2 ≤ F := by
  have g := size_lower (by omega) t
  obtain ⟨s, p, r, _⟩ := t
  by_contra! n
  have f : s + 1 ≤ 4 * Nat.sqrt (d + 1) := by omega
  nlinarith only [r, Nat.pow_le_pow_left f 2, Nat.sqrt_le (d + 1), g, p]

theorem extended {t : ℕ} (basis : Source q d P) (h : 30000 ≤ q) (big : 29996 ≤ 2 * d)
    (fit : q ≤ 2 * d + 3 ∨ d * q + t + 1 ≤ 2 * (d + 1)^2 + 2 * Nat.sqrt (d + 1))
    (ht : t < d) : P (d * q + t) := by
  by_cases e : 2 * q ≤ 3 * d + 7
  · exact sharp basis (by omega) e t ht
  by_cases top : 2 * d + 4 ≤ q
  · have f := cross basis big (by omega) le_rfl (fun _ a => last_height big a)
    have p := Nat.mul_le_mul_left d top
    have u : d * (2 * d + 4) = d * (2 * d) + 4 * d := by ring
    have v : d * (2 * d + 1) + (2 * d + 1 + (2 * Nat.sqrt (d + 1) + 2)) + d =
        2 * (d + 1)^2 + 2 * Nat.sqrt (d + 1) + 1 := by ring
    exact f _ (by omega) (by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
  have u := cross basis (by omega : 29996 ≤ l) (by omega) (by omega)
    (T := 10) (fun _ a => size_lower (by omega) a)
  rw [show d * (l + 3) = d * l + 3 * d by ring]
  rw [Nat.mul_succ] at u
  by_cases b : 2 * d ≤ l + 2
  · exact u _ (by omega) (by omega)
  have v := cross basis (by omega : 29996 ≤ l + 1) le_rfl (by omega)
    (T := 10) (fun _ a => size_lower (by omega) a)
  simp only [Nat.mul_succ] at v
  exact join u v (by omega) _ (by omega) (by omega)

open OeisA160324

theorem levels (q d t : ℕ) (h : 30000 ≤ q) (big : 29996 ≤ 2 * d)
    (fit : q ≤ 2 * d + 3 ∨ d * q + t + 1 ≤ 2 * (d + 1)^2 + 2 * Nat.sqrt (d + 1))
    (ht : t < d) :
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ d * q + t ∧ d * q + t ≤ s + (d - 2) := by
  apply extended (P := fun n =>
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ n ∧ n ≤ s + (d - 2)) _ h big fit ht
  intro a b c u lev e n lo hi
  rw [←e] at lo hi
  exact realize (by omega) lev lo hi

end Levels.Twice
