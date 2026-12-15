import Borders

/-!
# Updating the exponents

Marks on new borders specify prefixes ending before the first free
gap. A choice of these prefixes gives the new geometric step and a
new weight for each reach. These numbers are independent of the old
list, the reach labels and the offset of the free gap.
-/

namespace Gaps
namespace Borders
open Finset Script

variable {α : Type} [Fintype α] [DecidableEq α] {U : Finset α}

def stride (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) :=
  base c w U * (s.core.sum+1) + subtotal s.core w t

def beta (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) (i : ℕ) :=
  base c w U * s.weight i + ∑ j : ↥U, w j.val * s.initial (t j).val i

theorem beta_sum (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) :
    (∑ i ∈ range s.marks, beta s c w t i) + base c w U = stride s c w t := by
  simp only [beta,sum_add_distrib,← mul_sum,weight_sum,stride,subtotal]
  rw [sum_comm (s := range s.marks)]
  simp only [← mul_sum,initial_sum]
  ring

theorem beta_lower (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height)
    (i : ℕ) : base c w U * s.weight i ≤ beta s c w t i :=
  Nat.le_add_right _ _

theorem stride_lower (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) :
    base c w U * (s.core.sum+1) ≤ stride s c w t :=
  Nat.le_add_right _ _

theorem stride_ge (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) :
    c ≤ stride s c w t := by
  have e := stride_lower s c w t
  rw [Nat.mul_succ,base] at e
  omega

omit [Fintype α] [DecidableEq α] in
theorem subtotal_front (s : Script) (w : α → ℕ) (t : Choices U s.height)
    (p : ℕ) (u : ℕ → ℕ) :
    subtotal (s.front p u) w t =
      p * subtotal s.core w t +
        ∑ i ∈ range s.marks, (∑ j : ↥U, w j.val * s.initial (t j).val i) * u i := by
  simp only [subtotal,part_formula,Nat.mul_add,mul_sum,sum_add_distrib,sum_mul]
  congr 1
  · apply sum_congr rfl
    intros
    ring
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

theorem shift_front (s : Script) (l : List ℕ) (c : ℕ) (w : α → ℕ)
    (t : Choices U s.height) (y : ℕ) (u : ℕ → ℕ) :
    shift (s.front (l.sum+y) u) l (l.sum+y) c w t =
      stride s c w t * y + (c+stride s c w t)*l.sum +
        ∑ i ∈ range s.marks, beta s c w t i * u i := by
  rw [shift,decompose,subtotal_front,stride]
  simp only [beta,Nat.add_mul,sum_add_distrib,Nat.mul_assoc,← mul_sum]
  ring

end Borders
end Gaps
