import Binomials

/-!
# Charging the first t entries of a progression

Its height is constant, its length is nondecreasing and it has only
one start. This still gives an upper bound if the late lists are also
estimated directly and the smaller answer is used at each order.
-/

namespace Gaps
namespace Rank
open Finset Script Borders

theorem lawful {N r : ℕ} {l : List ℕ} (h : l ∈ late N r) :
    Legal l ∧ l.sum ≤ N := mem_tails.mp (mem_erase.mp (mem_filter.mp h).1).2

noncomputable def entry (N t j n : ℕ) (l : List ℕ) : ℤ :=
  if offset l < t ∧ l.sum ≤ n ∧ l.sum ≤ N then l.length.choose j else 0

theorem sum_entry (N r t j n : ℕ) :
    (binomial (early N r t) 0 j n : ℤ) = ∑ l ∈ late N r, entry N t j n l := by
  simp only [binomial,early,filter_filter,Nat.cast_sum,sum_filter,Nat.sub_zero]
  apply sum_congr rfl
  intro l h
  simp [entry,(lawful h).2]

theorem entry_line (N t j n : ℕ) {s : Form} (h : s.Accepted) :
    ∑ q ∈ range N, entry N t j n (s.eval q) ≤
      ∑ q ∈ range N, (t : ℤ)*entry N 1 j n (s.eval q) := by
  by_cases v : N = 0
  · simp [v]
  simp only [entry,offset_eval h,Form.len,Form.affine]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.pos_of_ne_zero v)) (f := fun q =>
    (t : ℤ) * (if q < 1 ∧ s.start + s.step*q ≤ n ∧ s.start + s.step*q ≤ N then
      (s.slopes.length.choose j : ℤ) else 0)) (by
      intro q _ nq
      simp [show ¬q < 1 by omega])]
  let F := (range N).filter fun q => q < t ∧ s.start+s.step*q ≤ n ∧ s.start+s.step*q ≤ N
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  change (F.card : ℤ) * _ ≤ _
  by_cases b : s.start ≤ n ∧ s.start ≤ N
  · have a : F ⊆ range t := fun _ w => mem_range.mpr (mem_filter.mp w).2.1
    have g : F.card ≤ t := (card_le_card a).trans (le_of_eq (card_range _))
    simp only [Nat.mul_zero,Nat.add_zero,if_pos (And.intro Nat.zero_lt_one b)]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr g) (Int.natCast_nonneg _)
  have a : F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q w
    obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp w
    omega
  simp [a,b]

theorem starts (N r t j n : ℕ) :
    binomial (early N r t) 0 j n ≤ t * binomial (early N r 1) 0 j n := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,sum_entry,sum_entry,mul_sum]
  apply comparison N r (entry N t j n) _
  · intro l b
    simp [entry,b.not_ge]
  · intro l b
    simp [entry,b.not_ge]
  exact fun _ h _ => entry_line N t j n h

theorem two_bounds (N r t j n : ℕ) :
    binomial (early N r t) 0 j n ≤
      min (binomial (late N r) 0 j n) (t * binomial (early N r 1) 0 j n) := by
  refine le_min ?_ (starts _ _ _ _ _)
  apply sum_le_sum_of_subset
  exact fun _ w => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp w).1).1,(mem_filter.mp w).2⟩

end Rank
end Gaps
