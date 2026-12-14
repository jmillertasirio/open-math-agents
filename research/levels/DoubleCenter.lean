import DoubleArc
import Offsets

/-!
# Closing the central gap

For l congruent to one modulo three, the first certified
displacement on the level itself suffices. Otherwise a neighboring
level is one modulo three. Combine three intervals there. The height
difference is less than one percent of the level, so the intervals
overlap and extend across both ends of the gap.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l q d n H k R : ℕ} {P : ℕ → Prop}

theorem sample {a b : ℕ} (basis : Source q d P) (h : 29995 ≤ l) (hl : l ≤ q)
    (hit : Sphere.Between l a b) (s : b ≤ 1000) :
    ∃ F D : ℕ, Size l F ∧ D ≤ l ∧ a * l ≤ 1000 * D ∧ 1000 * D ≤ b * l + 375 ∧
      (∀ n, d * l + (l + F) - D ≤ n → n + 2 ≤ d * l + (l + F) - D + d → P n) ∧
      (∀ n, d * l + (l + F) + D ≤ n → n + 2 ≤ d * l + (l + F) + D + d → P n) := by
  obtain ⟨x, y, z, e, xy, i, j⟩ := hit
  obtain ⟨F, D, _, t, u, w, A, B⟩ := pair basis h hl xy e
  exact ⟨F, D, t, u, by linarith only [i, w, Nat.zero_le a],
    by linarith only [j, w, s], A, B⟩

theorem local_pair (basis : Source q d P) (h : 29996 ≤ l) (hl : l ≤ q)
    (fit : 49 * l ≤ 100 * (d + 1)) (r : l % 3 = 1)
    (lo : d * l + (l + H) + d < n + 2 + k)
    (hi : n < d * l + (l + H) + k)
    (t : Size l H) (mk : 3 * k ≤ l) : P n := by
  obtain ⟨F, D, s, u, _, w, A, B⟩ :=
    sample basis (by omega) hl (Sphere.close (by omega) r) (by decide)
  have i := compare_heights (by omega) (by omega) t s
  have j := compare_heights (by omega) (by omega) s t
  exact join A B (by omega) n (by omega) (by omega)

theorem previous_pair (basis : Source q d P) (h : 29996 ≤ l + 1) (hl : l ≤ q)
    (fit : 49 * (l + 1) ≤ 100 * (d + 1)) (r : l % 3 = 1)
    (lo : d * (l + 1) + (l + 1 + H) + d < n + 2 + k)
    (hi : n < d * (l + 1) + (l + 1 + H) + k)
    (t : Size (l + 1) H) (mk : 3 * k ≤ l + 1) : P n := by
  obtain ⟨F, D, s, _, a, b, _, A⟩ :=
    sample basis (by omega) hl (Sphere.low (by omega) r) (by decide)
  obtain ⟨G, E, u, _, c, e, _, B⟩ :=
    sample basis (by omega) hl (Sphere.high (by omega) r) (by decide)
  obtain ⟨K, W, Y, _, f, g, _, C⟩ :=
    sample basis (by omega) hl (Sphere.shoulder_band (by omega) r) (by decide)
  have i := compare_heights (by omega) (by omega) Y t
  have j := compare_heights (by omega) (by omega) t u
  have v := compare_heights (by omega) (by omega) u s
  have w := compare_heights (by omega) (by omega) s Y
  rw [Nat.mul_succ] at lo hi
  exact join (join C A (by omega)) B (by omega) n (by omega) (by omega)

theorem next_pair (basis : Source q d P) (h : 29996 ≤ l) (hl : l + 1 ≤ q)
    (fit : 49 * l ≤ 100 * (d + 1)) (r : (l + 1) % 3 = 1)
    (lo : d * l + (l + H) + d < n + 2 + k)
    (hi : n < d * l + (l + H) + k)
    (t : Size l H) (mk : 3 * k ≤ l) : P n := by
  obtain ⟨F, D, s, U, a, b, A, _⟩ :=
    sample basis (by omega) hl (Sphere.high (by omega) r) (by decide)
  obtain ⟨G, E, u, V, c, e, B, _⟩ :=
    sample basis (by omega) hl (Sphere.low (by omega) r) (by decide)
  obtain ⟨K, W, Y, Z, f, g, C, _⟩ :=
    sample basis (by omega) hl (Sphere.shoulder_band (by omega) r) (by decide)
  have i := compare_heights (by omega) (by omega) s t
  have j := compare_heights (by omega) (by omega) t Y
  have v := compare_heights (by omega) (by omega) u s
  have w := compare_heights (by omega) (by omega) Y u
  rw [Nat.mul_succ] at A B C
  exact join (join A B (by omega)) C (by omega) n (by omega) (by omega)

theorem center (basis : Source q d P) (h : 29996 ≤ l) (hl : l + 1 ≤ q)
    (fit : 49 * l ≤ 100 * (d + 1)) (t : Size l H) (mk : 3 * k ≤ l)
    (A : ∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + (l + H) - k + d → P n)
    (B : ∀ n, d * l + (l + H) + k ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n) :
    ∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n := by
  intro n lo hi
  by_cases top : d * l + (l + H) + k ≤ n
  · exact B n top hi
  by_cases bot : n + 2 ≤ d * l + (l + H) - k + d
  · exact A n lo bot
  have b : d * l + (l + H) + d < n + 2 + k := by omega
  by_cases r : l % 3 = 1
  · exact local_pair basis h (by omega) fit r b (by omega) t mk
  by_cases f : (l + 1) % 3 = 1
  · exact next_pair basis h hl fit f b (by omega) t mk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
  exact previous_pair basis h (by omega) fit (by omega) b (by omega) t mk

end Levels.Twice
