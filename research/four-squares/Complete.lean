import Leg
import H3
import H4
import Cert1
import Cert2
import Choice

/-!
# Complete proof of A335624
For the two infinite steps combine the chosen square heights and the kernel-checked
windows. The last theorem uses the existing scaling and exception lemmas.
-/

namespace FourWindows

open OMA.S_oeis_a335624

theorem available : ThreeTheorem := ThreeSquares.three_squares

theorem first (n : ℕ) (hn : ¬8 ∣ n) : Four 1 n := by
  by_cases hs : n < 345960000
  · exact finite1 hs hn
  rcases Nat.mod_two_eq_zero_or_one n with he|ho
  · exact largeEven available (by omega) he hn
  · exact largeOdd available (by omega) ho

theorem twice (m : ℕ) (ho : m%2 = 1) (he : m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 43) :
    Four 2 (2*m) := by
  by_cases hs : m < 420500000
  · exact finite2 hs ho he
  exact largeTwice available (by omega) ho

theorem pos {n : ℕ} (h : Four 1 n) : 0 < a n := by
  obtain ⟨x,y,z,w,s,hl,hq⟩ := h
  rw [OMA.P_oeis_a335624_R1_H3.a_eq]
  apply (Set.ncard_pos (OMA.P_oeis_a335624_R1_H3.T_finite n)).mpr
  exact ⟨(x,y,z,w),⟨s,by simpa only [one_mul] using hl⟩,hq⟩

theorem step1 : OMA.R_oeis_a335624_R1.H1 :=
  fun n hn => pos (first n hn)

theorem step2 : OMA.R_oeis_a335624_R1.H2 := by
  intro m ho hm
  by_contra he
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨x,y,z,w,s,hl,hq⟩ := twice m ho he
  have h : Four 1 (8*m) := by
    refine ⟨2*x,2*y,2*z,2*w,2*s,?_,?_⟩
    · linear_combination 2*hl
    · linear_combination 4*hq
  exact (ne_of_gt (pos h)) hm

theorem complete : (∀ n : ℕ, ¬ 8 ∣ n → 0 < a n) ∧
    (∀ n : ℕ, a n = 0 ↔
      ∃ k m : ℕ, m ∈ ({1, 3, 5, 43} : Finset ℕ) ∧ n = 2 ^ (4 * k + 3) * m) :=
  OMA.R_oeis_a335624_R1.main step1 step2 OMA.solutionH3 OMA.solutionH4

theorem explicit_result (n : ℕ) :
    (∃ x y z w s : ℕ, x^2+y^2+z^2+w^2=n ∧ x+3*y+4*z=s^2) ↔
    ¬ ∃ k m : ℕ, (m=1 ∨ m=3 ∨ m=5 ∨ m=43) ∧ n=2^(4*k+3)*m := by
  have hz := complete.2 n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rw [← hz]
  constructor
  · rintro ⟨x,y,z,w,s,hq,hl⟩
    exact ne_of_gt (pos ⟨x,y,z,w,s,by simpa only [sq, one_mul] using hl,hq⟩)
  · intro hn
    rw [OMA.P_oeis_a335624_R1_H3.a_eq] at hn
    obtain ⟨⟨x,y,z,w⟩,⟨s,hl⟩,hq⟩ :=
      (Set.ncard_pos (OMA.P_oeis_a335624_R1_H3.T_finite n)).mp (Nat.pos_of_ne_zero hn)
    exact ⟨x,y,z,w,s,hq,by rw [sq]; exact hl⟩

end FourWindows
