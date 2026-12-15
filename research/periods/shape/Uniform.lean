import Grid

/-!
# An integer form of the one-mark estimate

Subdivide the remaining ranks into equal atoms. Counting those atoms
in the opposite order gives the uniform term. The functions in the
comparison can already include arbitrary conditions on the other marks.
-/

namespace Gaps
namespace Rank
open Finset

theorem rows (m n : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, g (i*n+j)) = ∑ k ∈ range (m*n), g k := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

theorem grid_count (H W : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range H, ∑ j ∈ range W, g ((i*W+j)/H)) =
      H * ∑ k ∈ range W, g k := by
  rw [rows H W (fun j => g (j/H)),Nat.mul_comm H W,
    ← rows W H (fun j => g (j/H)),mul_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ _ ∈ range H, g i := by
      apply sum_congr rfl
      intro j a
      have e := mem_range.mp a
      rw [Nat.mul_comm i H,Nat.mul_add_div (by omega : 0 < H),Nat.div_eq_of_lt e,Nat.add_zero]
    _ = _ := by simp

variable {l : List ℕ} {r H L W : ℕ}

theorem spread (h : Legal l) (e : L*l.sum ≤ (L+W)*part l r) (k : (l.drop r).length = H)
    (f g : ℕ → ℕ) (move : ∀ x y, y*l.sum ≤ (L+W)*x → f x ≤ g y) :
    W * ∑ i ∈ range H, f (part l (r+(i+1))) ≤ H * ∑ j ∈ range W, g (L+j) := by
  rw [← grid_count H W (fun i => g (L+i)),mul_sum]
  apply sum_le_sum
  intro i a
  have c := mem_range.mp a
  calc
    _ = ∑ _ ∈ range W, f (part l (r+(i+1))) := by simp
    _ ≤ _ := sum_le_sum (fun _ b => move _ _ (atom h e k c (mem_range.mp b)))

theorem uniform (h : Legal l) (v : r ≤ l.length) (e : L*l.sum ≤ (L+W)*part l r)
    (f g t : ℕ → ℕ) (move : ∀ x y, y*l.sum ≤ (L+W)*x → f x ≤ g y)
    (front : ∀ i ≤ r, f (part l i) ≤ t i) :
    W * ∑ i ∈ range (l.length+1), f (part l i) ≤
      W * (∑ i ∈ range (r+1), t i) + (l.length-r) * ∑ j ∈ range W, g (L+j) := by
  have a := spread h e (List.length_drop (l := l) (i := r)) f g move
  rw [show l.length+1 = r+1+(l.length-r) by omega,sum_range_add,Nat.mul_add]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    exact sum_le_sum (fun _ x => front _ (Nat.le_of_lt_succ (mem_range.mp x)))
  have u (i : ℕ) : r+1+i = r+(i+1) := by omega
  simp only [u]
  exact a

end Rank
end Gaps
