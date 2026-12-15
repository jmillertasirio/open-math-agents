import Moments

/-!
# Converting upper bounds for binomial moments

Multiplication by the shifted height sends each binomial moment to a
sum of two binomial moments with nonnegative coefficients. Thus upper
bounds can be combined separately at every order.
-/

namespace Gaps
namespace Rank
open Finset

def binomial (a : Finset (List ℕ)) (r j n : ℕ) :=
  ∑ l ∈ a with l.sum ≤ n, (l.length-r).choose j

def convert (table : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, n => table j n
  | s+1, j, n => j * convert table s j n + (j+1) * convert table s (j+1) n

def heights (table : ℕ → ℕ → ℕ) (s n : ℕ) := convert table s 0 n

theorem multiply_choose (h j : ℕ) :
    j*h.choose j+(j+1)*h.choose (j+1) = h*h.choose j := by
  rw [Nat.mul_comm (j+1),Nat.choose_succ_right_eq]
  by_cases v : j ≤ h
  · rw [Nat.mul_comm j,← Nat.mul_add,Nat.add_sub_of_le v,Nat.mul_comm]
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge v)]
  simp

theorem converted (a : Finset (List ℕ)) (r s j n : ℕ) :
    convert (binomial a r) s j n =
      ∑ l ∈ a with l.sum ≤ n, (l.length-r)^s * (l.length-r).choose j := by
  induction s generalizing j with
  | zero => simp [convert,binomial]
  | succ s ih =>
    rw [convert,ih,ih,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [pow_succ,Nat.mul_assoc,← multiply_choose (l.length-r) j]
    ring

theorem to_moment (a : Finset (List ℕ)) (r s n : ℕ) :
    heights (binomial a r) s n = moment a r s n := by
  simp only [heights,converted,Nat.choose_zero_right,Nat.mul_one,moment]

theorem convert_le {x y : ℕ → ℕ → ℕ} (s j n : ℕ)
    (h : ∀ i ≤ s+j, x i n ≤ y i n) : convert x s j n ≤ convert y s j n := by
  induction s generalizing j with
  | zero => exact h _ (by omega)
  | succ s ih =>
    rw [convert,convert]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih j (fun _ e => h _ (by omega))))
      (Nat.mul_le_mul_left _ (ih (j+1) (fun _ e => h _ (by omega))))

theorem heights_le {a : Finset (List ℕ)} {r s n : ℕ} {table : ℕ → ℕ → ℕ}
    (h : ∀ j ≤ s, binomial a r j n ≤ table j n) :
    moment a r s n ≤ heights table s n := by
  rw [← to_moment]
  exact convert_le _ _ _ h

end Rank
end Gaps
