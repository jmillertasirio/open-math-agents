import Fibonacci

/-!
# Finite uniform grids

After r exact ranks let the lower bound for the prefix be L/(L+W)
of the total. Split the mass of each remaining rank into W equal
atoms. Place the atoms of the next rank in increasing grid order,
with H atoms at every grid point, where H is the number of remaining
ranks. No atom moves to the right.
-/

namespace Gaps
namespace Rank

variable {l : List ℕ} {r H L W i j : ℕ}

theorem split_at (l : List ℕ) (r : ℕ) :
    part l r + (l.drop r).sum = l.sum := by
  rw [part,← List.sum_append,List.take_append_drop]

theorem suffix_ratio (e : L*l.sum ≤ (L+W)*part l r) :
    (L+W)*(l.drop r).sum ≤ W*l.sum := by
  have a := congrArg (fun z => (L+W)*z) (split_at l r)
  change (L+W)*(part l r + (l.drop r).sum) = (L+W)*l.sum at a
  rw [Nat.mul_add,Nat.add_mul L W l.sum] at a
  omega

theorem after (h : Legal l) (e : L*l.sum ≤ (L+W)*part l r)
    (k : (l.drop r).length = H) (i : ℕ) :
    H*((L+W)*(l.drop (r+i)).sum) ≤ (H-i)*(W*l.sum) := by
  have a := fraction (legal_drop h r) i
  rw [k,List.drop_drop] at a
  calc
    _ = (L+W)*(H*(l.drop (r+i)).sum) := by ring
    _ ≤ (L+W)*((H-i)*(l.drop r).sum) := Nat.mul_le_mul_left _ a
    _ = (H-i)*((L+W)*(l.drop r).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (suffix_ratio e)

theorem atom (h : Legal l) (e : L*l.sum ≤ (L+W)*part l r)
    (k : (l.drop r).length = H) (a : i < H) (b : j < W) :
    (L+(i*W+j)/H)*l.sum ≤ (L+W)*part l (r+(i+1)) := by
  let t := (i*W+j)/H
  have v : H*t ≤ (i+1)*W := by
    have c : H*t ≤ i*W+j := Nat.mul_div_le _ _
    rw [Nat.succ_mul]
    omega
  have m := after h e k (i+1)
  have eq : H*((L+W)*part l (r+(i+1))) + H*((L+W)*(l.drop (r+(i+1))).sum) =
      H*((L+W)*l.sum) := by
    rw [← Nat.mul_add,← Nat.mul_add,split_at]
  have f : H*((L+t)*l.sum)+(H-(i+1))*(W*l.sum) ≤ H*((L+W)*l.sum) := by
    calc
      _ = (H*L+H*t+(H-(i+1))*W)*l.sum := by ring
      _ ≤ (H*L+(i+1)*W+(H-(i+1))*W)*l.sum :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add le_rfl v) le_rfl)
      _ = H*((L+W)*l.sum) := by
        rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le a]
        ring
  have p : H*((L+t)*l.sum) ≤ H*((L+W)*part l (r+(i+1))) := by omega
  exact Nat.le_of_mul_le_mul_left p (by omega)

end Rank
end Gaps
