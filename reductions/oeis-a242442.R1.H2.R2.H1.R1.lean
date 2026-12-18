import OMAReductions.R_oeis_a242442_R1_H2_R2
import Mathlib

/-!
# A242442, squarefree case via a sum of two squares

One t with 3 ∤ t, d/16 < t² < d/8 and d − 8t² = x² + y² suffices
for *both* prescribed residues. Make x odd and choose its sign so that
2t + x is divisible by 3. The vector (4t, x+y, x-y) has squared length
2d and sum 6 modulo 12. The lower bound on t makes the first coordinate
larger than either other coordinate. Swapping the latter two gives the
opposite residue without losing positivity. This uses the projection
from the prime multiplier arguments in #312507.

The exceptions 1129 and 1297 have direct witnesses below. H1 is a finite
window check. H2 asks only for a single ordinary sum of two squares, with
no sign or residue conditions on the two summands.
-/

namespace OMA.R_oeis_a242442_R1_H2_R2_H1_R1

/-- Finite window certificate. 21 blocks of 4096 inputs start at d = 781. -/
def H1 : Prop := ∀ d : ℕ, d%12 = 1 → 769 < d → d ≤ 1032961 → d ≠ 1129 → d ≠ 1297 →
    ∃ t x y : ℕ, t%3 ≠ 0 ∧ d = 8*t^2 + x^2 + y^2 ∧ d < 16*t^2

/-- A single sum of two squares in the short interval, for large squarefree d. -/
def H2 : Prop := ∀ d : ℕ, Squarefree d → d%12 = 1 → 1032961 < d →
    ∃ t x y : ℕ, t%3 ≠ 0 ∧ d = 8*t^2 + x^2 + y^2 ∧ d < 16*t^2

lemma square3 (x : ℕ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x^2 % 3 = 1) := by
  rw [sq, Nat.mul_mod]
  have h : x%3 < 3 := by omega
  interval_cases x % 3 <;> decide

lemma square4 (x : ℕ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  rw [sq, Nat.mul_mod]
  have h : x%4 < 4 := by omega
  rw [show x%2 = x%4%2 by omega]
  interval_cases x % 4 <;> decide

/-- Orthogonal change of variables. Positivity matters because of the condition on w. -/
lemma project {D s : ℕ} (x y z : ℤ)
    (hn : x^2 + y^2 + z^2 = 2 * D)
    (hm : (x + y + z) % 12 = 6) (hz : z % 2 = 1)
    (hw : 0 < x - y) (hr : (x - y) % 6 = (s : ℤ)) :
    ∃ a b w : ℕ, Odd a ∧ Odd b ∧ w % 6 = s ∧ 4*D = 3*a^2+24*b^2+w^2 := by
  let v := (x + y + z) / 6
  have hv : x + y + z = 6 * v := by dsimp [v]; omega
  have ho : v % 2 = 1 := by dsimp [v]; omega
  refine ⟨(2 * v - z).natAbs, v.natAbs, (x - y).natAbs, ?_, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [Nat.odd_iff]; omega
  · omega
  · apply Int.natCast_inj.mp
    push_cast [Int.natCast_natAbs, sq_abs]
    linear_combination -2 * hn + (x + y - z + 6 * v) * hv

lemma from_pair (d t : ℕ) (x y : ℤ)
    (hx : x%2 = 1) (hy : y%2 = 0)
    (h3 : (2*(t : ℤ)+x)%3 = 0) (h3y : y%3 ≠ 0)
    (he : (d : ℤ) = 8*(t : ℤ)^2 + x^2 + y^2)
    (hl : (d : ℤ) < 16*(t : ℤ)^2) :
    ∀ s : ℕ, s = 1 ∨ s = 5 → ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧
      4*d = 3*u^2+24*v^2+w^2 := by
  have hm : (4*(t : ℤ)+(x+y)+(x-y)) % 12 = 6 := by omega
  have hpos : x+y < 4*(t : ℤ) := by
    nlinarith only [he, hl, sq_nonneg (x-y), Int.natCast_nonneg t]
  have hneg : x-y < 4*(t : ℤ) := by
    nlinarith only [he, hl, sq_nonneg (x+y), Int.natCast_nonneg t]
  intro s hs
  have hres : (4*(t : ℤ)-(x+y))%6 = (s : ℤ) ∨
      (4*(t : ℤ)-(x-y))%6 = (s : ℤ) := by
    have e1 : (4*(t : ℤ)-x)%6 = 3 := by omega
    have e2 : y%6 = 2 ∨ y%6 = 4 := by
      have h : y%3 = 1 ∨ y%3 = 2 := by omega
      rcases h with h|h <;> omega
    rcases hs with rfl|rfl <;> rcases e2 with e2|e2 <;> omega
  rcases hres with hw|hw
  · refine project (4*t) (x+y) (x-y) ?_ hm (by omega) (by omega) hw
    linear_combination -2*he
  · refine project (4*t) (x-y) (x+y) ?_ (by omega) (by omega) (by omega) hw
    linear_combination -2*he

lemma in_window (d t u v : ℕ) (hd : d%12=1) (ht : t%3 ≠ 0)
    (he : d = 8*t^2 + u^2 + v^2) (hl : d < 16*t^2) :
    ∀ s : ℕ, s = 1 ∨ s = 5 → ∃ a b w : ℕ, Odd a ∧ Odd b ∧ w%6=s ∧
      4*d = 3*a^2+24*b^2+w^2 := by
  have hu3 : u%3 ≠ 0 ∧ v%3 ≠ 0 := by
    have h1 := square3 u
    have h2 := square3 v
    have h3 := square3 t
    omega
  obtain ⟨r, y, hr, hy, h1, h2, h⟩ :
      ∃ r y : ℕ, r%2 = 1 ∧ y%2 = 0 ∧ r%3 ≠ 0 ∧ y%3 ≠ 0 ∧ d = 8*t^2+r^2+y^2 := by
    have h1 := square4 u
    have h2 := square4 v
    by_cases h : u%2=1
    · exact ⟨u,v,h,by omega,hu3.1,hu3.2,he⟩
    · exact ⟨v,u,by omega,by omega,hu3.2,hu3.1,by omega⟩
  have hl' : (d : ℤ) < 16*(t : ℤ)^2 := by exact_mod_cast hl
  have eq : (d : ℤ) = 8*(t : ℤ)^2 + (r : ℤ)^2 + (y : ℤ)^2 := by exact_mod_cast h
  by_cases e : (2*(t : ℤ)+r)%3 = 0
  · exact from_pair d t r y (by omega) (by omega) e (by omega) eq hl'
  · have eq3 : (2*(t : ℤ)+ -↑r)%3 = 0 := by
      have f : r%3=1 ∨ r%3=2 := by omega
      have g : t%3=1 ∨ t%3=2 := by omega
      rcases f with f|f <;> rcases g with g|g <;> omega
    exact from_pair d t (-r) y (by omega) (by omega) eq3 (by omega)
      (by rwa [neg_sq]) hl'

theorem main : H1 → H2 → OMA.R_oeis_a242442_R1_H2_R2.H1 := by
  intro small large
  intro d hs hd hl
  by_cases h1 : d = 1129
  · subst d
    intro s hr
    rcases hr with rfl|rfl
    · exact ⟨35, 3, 25, by norm_num [Nat.odd_iff]⟩
    · exact ⟨33, 1, 35, by norm_num [Nat.odd_iff]⟩
  by_cases h2 : d = 1297
  · subst d
    intro s hr
    rcases hr with rfl|rfl
    · exact ⟨31, 9, 19, by norm_num [Nat.odd_iff]⟩
    · exact ⟨41, 1, 11, by norm_num [Nat.odd_iff]⟩
  have hw : ∃ t x y : ℕ, t%3 ≠ 0 ∧ d = 8*t^2 + x^2 + y^2 ∧ d < 16*t^2 := by
    by_cases hb : d ≤ 1032961
    · exact small d hd hl hb h1 h2
    · exact large d hs hd (by omega)
  obtain ⟨t,x,y,ht,he,h⟩ := hw
  exact in_window d t x y hd ht he h

end OMA.R_oeis_a242442_R1_H2_R2_H1_R1
