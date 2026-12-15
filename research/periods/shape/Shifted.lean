import RankCost

/-!
# Using unshifted binomial counts for a group

The input may bound sums of choose(h,j), while the estimate needs
powers of h-r. The coefficient recurrence is signed. Dropping the
negative coefficients before using any upper bounds is safe.
-/

namespace Gaps
namespace Rank
open Finset

def shifted (r : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | s+1, j => ((j : ℤ)-r)*shifted r s j + j*shifted r s (j-1)

theorem finite_shift (r s j : ℕ) (h : s < j) : shifted r s j = 0 := by
  induction s generalizing j with
  | zero => simp [shifted,h.ne']
  | succ s ih => rw [shifted,ih j (by omega),ih (j-1) (by omega)];ring

theorem shift_one (h r j : ℕ) :
    ((j : ℤ)-r)*h.choose j + ((j : ℤ)+1)*h.choose (j+1) =
      ((h : ℤ)-r)*h.choose j := by
  have e : (j : ℤ)*h.choose j + ((j : ℤ)+1)*h.choose (j+1) = (h : ℤ)*h.choose j := by
    exact_mod_cast multiply_choose h j
  linear_combination e

theorem expansion (r h s : ℕ) :
    ((h : ℤ)-r)^s = ∑ j ∈ range (s+1), shifted r s j * h.choose j := by
  induction s with
  | zero => simp [shifted]
  | succ s ih =>
    rw [pow_succ,ih,sum_mul]
    simp only [shifted,add_mul,sum_add_distrib]
    rw [sum_range_succ (f := fun j => ((j : ℤ)-r)*shifted r s j*h.choose j),
      finite_shift r s (s+1) (by omega),mul_zero,zero_mul,add_zero]
    rw [sum_range_succ' (f := fun j => (j : ℤ)*shifted r s (j-1)*h.choose j)]
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.add_sub_cancel,Nat.cast_succ]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    linear_combination -shifted r s j * shift_one h r j

def shifted_bound (r : ℕ) (T : ℕ → ℕ → ℕ) (s n : ℕ) :=
  ∑ j ∈ range (s+1), (shifted r s j).toNat * T j n

theorem height_le {h r : ℕ} (a : r ≤ h) (s : ℕ) :
    (h-r)^s ≤ ∑ j ∈ range (s+1), (shifted r s j).toNat * h.choose j := by
  apply Int.ofNat_le.mp
  rw [Nat.cast_pow,Nat.cast_sub a,expansion,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Int.self_le_toNat _) (Int.natCast_nonneg _)

theorem shifted_le {a : Finset (List ℕ)} {q r s n : ℕ} {T : ℕ → ℕ → ℕ}
    (w : q ≤ r) (e : ∀ l ∈ a, r ≤ l.length) (h : ∀ j ≤ s, binomial a q j n ≤ T j n) :
    moment a r s n ≤ shifted_bound (r-q) T s n := by
  apply le_trans (b := ∑ j ∈ range (s+1), (shifted (r-q) s j).toNat * binomial a q j n)
  · simp only [moment,binomial,mul_sum]
    rw [sum_comm (s := range (s+1))]
    apply sum_le_sum
    intro l k
    have v := e l (mem_filter.mp k).1
    rw [show l.length-r = l.length-q-(r-q) by omega]
    exact height_le (by omega) _
  exact sum_le_sum (fun j w => Nat.mul_le_mul_left _ (h _ (Nat.le_of_lt_succ (mem_range.mp w))))

end Rank
end Gaps
