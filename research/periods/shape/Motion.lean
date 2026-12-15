import Offsets

/-!
# Keeping ranks fixed along a progression

Use the length of the slope list as the common number of gaps.
Every prefix is nondecreasing in the offset and the total length
has slope equal to the step.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {α : Type} [Fintype α] [DecidableEq α]

def totalAt (c : ℕ) (w : α → ℕ) (f : ℕ → ℤ) (l : List ℕ) : ℤ :=
  ∑ x : Places α l, f (exponent c w l x)

abbrev Ranks (α : Type) (s : Form) := α → Fin (s.slopes.length+1)

def motion (s : Form) (c : ℕ) (w : α → ℕ) (x : Ranks α s) (q : ℕ) :=
  c*(s.eval q).sum + ∑ i, w i * part (s.eval q) (x i).val

theorem by_rank (s : Form) (c : ℕ) (w : α → ℕ) (f : ℕ → ℤ) (q : ℕ) :
    totalAt c w f (s.eval q) = ∑ x : Ranks α s, f (motion s c w x q) := by
  have h := s.len q
  let adapt (x : Places α (s.eval q)) : Ranks α s :=
    fun i => ⟨(x i).val,by rw [← h];exact (x i).isLt⟩
  unfold totalAt
  apply sum_bij (fun x _ => adapt x)
  · intros
    exact mem_univ _
  · intro x _ y _ e
    funext i
    have b := congrArg Fin.val (congrFun e i)
    exact Fin.ext b
  · intro y _
    let x : Places α (s.eval q) := fun i => ⟨(y i).val,by rw [h];exact (y i).isLt⟩
    exact ⟨x,mem_univ _,rfl⟩
  · intros
    rfl

omit [DecidableEq α] in
theorem spaced_motion {s : Form} {r : ℕ} (h : r ≤ s.step) (c : ℕ)
    (w : α → ℕ) (x : Ranks α s) : Spaced (c*r) (motion s c w x) := by
  intro i j k
  unfold motion
  rw [Nat.add_right_comm]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    rw [Form.affine,Form.affine]
    calc
      _ ≤ s.start + s.step*i + s.step*(j-i) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
      _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le k]
  apply sum_le_sum
  intro a _
  rw [Form.affine_part s i,Form.affine_part s j]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ k) _)

theorem fixed_ranks {p : Polynomial ℤ} {N n a J c r : ℕ} {s : Form} {u : ℕ → ℕ}
    (span : Span N p a J) (v : Covers N p u) (h : n ≤ N)
    (hc : 0 < c) (hr : 0 < r) (lim : r ≤ s.step) (w : α → ℕ) :
    ∑ q ∈ range N, totalAt c w (fun z => -payment p n z) (s.eval q) ≤
      ∑ q ∈ range N, if q < J/(c*r)+1 then totalAt c w (bill N u) (s.eval q) else 0 := by
  simp only [by_rank]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Ranks α s, ∑ q ∈ range N,
        if q < J/(c*r)+1 then bill N u (motion s c w x q) else 0 :=
      sum_le_sum (fun x _ => first_offsets span h (Nat.mul_pos hc hr)
        (spaced_motion lim c w x) v N)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      by_cases l : q < J/(c*r)+1 <;> simp [l]

end Borders
end Gaps
