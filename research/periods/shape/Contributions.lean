import Children

/-!
# Contribution from a given template

At fixed old list and free gap, sum over all permitted choices for the
reaches. Splitting the marks first makes the same inclusion and
exclusion available with the updated weights.
-/

namespace Gaps
namespace Borders
open Finset Script

variable {R : Type*} [CommRing R] {α : Type} [Fintype α] [DecidableEq α]
  {U : Finset α}

def branch (s : Script) (l : List ℕ) (c : ℕ) (w : α → ℕ) (y : ℕ) (z : R)
    (t : Choices U s.height) (J : Finset ℕ) :=
  (-1:R)^J.card * z^(stride s c w t*y) *
    row (c+stride s c w t) (child s c w t J) z l

def chosen (s : Script) (l : List ℕ) (y : ℕ) (x : Labels s.marks l.length) :=
  s.front (l.sum+y) (fun i => part l (val x i))

theorem selected (s : Script) (l : List ℕ) (c : ℕ) (w : α → ℕ) (y : ℕ)
    (z : R) (t : Choices U s.height) :
    ∑ x : Labels s.marks l.length with Avoid s.links (val x),
      z^(shift (chosen s l y x) l (l.sum+y) c w t) * remnant w U z l =
      ∑ J ∈ s.links.powerset, branch s l c w y z t J := by
  rw [Script.expand]
  apply sum_congr rfl
  intro J a
  have b := mem_powerset.mp a
  have h : 0 ∉ J := fun u => Nat.lt_irrefl _ (link_range (b u)).1
  have small : J ⊆ range s.marks := fun _ u => mem_range.mpr (link_range (b u)).2
  simp only [chosen,shift_front,pow_add,← sum_mul,← mul_sum]
  rw [product_formula z l (beta s c w t) h small,branch,next_row]
  ring

theorem template_row (s : Script) (l : List ℕ) (c : ℕ) (w : α → ℕ) (y : ℕ)
    (z : R) :
    ∑ x : Labels s.marks l.length with Avoid s.links (val x),
      row c w z (chosen s l y x ++ (l.sum+y)::l) =
    ∑ U ∈ (univ : Finset α).powerset, ∑ t : Choices U s.height,
      ∑ J ∈ s.links.powerset, branch s l c w y z t J := by
  have e : ∀ x, (chosen s l y x).length = s.height := fun _ => front_length _ _ _
  simp only [split_row (e _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [sum_comm]
  exact sum_congr rfl (fun t _ => selected s l c w y z t)

theorem chosen_eval (s : Script) (l : List ℕ) (q : ℕ) (x : Labels s.marks l.length)
    (h : (s.rename (val x)).Fit l) :
    ((s.rename (val x)).lift l).eval q =
      chosen s l (q+1) x ++ (l.sum+(q+1))::l := by
  rw [eval_lift h,unchanged,show l.sum+1+q = l.sum+(q+1) by omega]
  congr 1
  apply agree
  intro i a
  rw [values,recover_label s _ a]

theorem plans_row (d q : ℕ) (l : List ℕ) (c : ℕ) (w : α → ℕ) (z : R) :
    ∑ s ∈ plans d l.length, row c w z ((s.lift l).eval q) =
      ∑ s ∈ templates d, ∑ U ∈ (univ : Finset α).powerset, ∑ t : Choices U s.height,
        ∑ J ∈ s.links.powerset, branch s l c w (q+1) z t J := by
  rw [label_sum d l]
  apply sum_congr rfl
  intro s a
  rw [← template_row]
  apply sum_congr rfl
  intro x b
  have e := (label_mem a x).mpr (mem_filter.mp b).2
  rw [chosen_eval s l q x (mem_plans.mp e).1]

end Borders
end Gaps
