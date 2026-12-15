import Shifts

/-!
# New marked rows

A child keeps every mark beyond the free gap and gains one mark per
component of the contracted links. Its new cost exceeds the total
weight, the same strict inequality used to control a further expansion.
-/

namespace Gaps
namespace Borders
open Finset Script

variable {α : Type} [Fintype α] [DecidableEq α] {U : Finset α}
  {s : Script} {J : Finset ℕ}

abbrev Indices (U : Finset α) (s : Script) (J : Finset ℕ) :=
  ↥(kept U) ⊕ ↥(roots s.marks J)

def child (s : Script) (c : ℕ) (w : α → ℕ) (t : Choices U s.height) (J : Finset ℕ) :
    Indices U s J → ℕ :=
  Sum.elim (fun i => w i.val) (fun r => mass (beta s c w t) s.marks J r.val)

theorem masses (w : ℕ → ℕ) (f : ℕ) (h : 0 ∉ J) :
    ∑ r ∈ roots f J, mass w f J r = ∑ i ∈ range f, w i := by
  have v := collapse w (fun _ => 1) f h
    (show Tied J (fun _ => 0) from fun _ _ => rfl)
  simpa only [mul_one] using v.symm

theorem child_sum (c : ℕ) (w : α → ℕ) (t : Choices U s.height) (h : J ⊆ s.links) :
    (∑ i, child s c w t J i) + c = stride s c w t := by
  have b : 0 ∉ J := fun a => Nat.lt_irrefl _ (link_range (h a)).1
  rw [Fintype.sum_sum_type]
  simp only [child,Sum.elim_inl,Sum.elim_inr]
  rw [← beta_sum,← masses _ _ b,base,← sum_finset_coe w (kept U),
    ← sum_finset_coe (mass (beta s c w t) s.marks J) (roots s.marks J)]
  rw [Nat.add_comm,← Nat.add_assoc,Nat.add_comm c]
  ac_rfl

theorem child_lt {c : ℕ} (hc : 0 < c) (w : α → ℕ) (t : Choices U s.height)
    (h : J ⊆ s.links) :
    ∑ i, child s c w t J i < c+stride s c w t := by
  have := child_sum c w t h
  omega

theorem child_positive {c : ℕ} (hc : 0 < c) {w : α → ℕ} (hw : ∀ i, 0 < w i)
    (t : Choices U s.height) (i : Indices U s J) : 0 < child s c w t J i := by
  cases i with
  | inl i => exact hw i.val
  | inr r =>
    obtain ⟨a,b⟩ := mem_sdiff.mp r.property
    have e := weight_lower s (mem_range.mp a)
    have g : 0 < s.weight r.val := lt_of_lt_of_le (by positivity) e
    have p : 0 < base c w U := by unfold base;omega
    have v := lt_of_lt_of_le (Nat.mul_pos p g) (beta_lower s c w t r.val)
    change 0 < mass (beta s c w t) s.marks J r.val
    exact lt_of_lt_of_le v (single_le_sum (s := (range s.marks).filter fun i => anchor J i = r.val) (f := beta s c w t) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨a,anchor_self b⟩))

theorem next_row {R : Type*} [CommRing R] (s : Script) (c : ℕ) (w : α → ℕ)
    (t : Choices U s.height) (J : Finset ℕ) (z : R) (l : List ℕ) :
    row (c+stride s c w t) (child s c w t J) z l =
      z^((c+stride s c w t)*l.sum) * (remnant w U z l *
        ∏ r ∈ roots s.marks J, factor z l (mass (beta s c w t) s.marks J r)) := by
  rw [row,Fintype.prod_sum_type,remnant,← prod_finset_coe _ (kept U),
    ← prod_finset_coe _ (roots s.marks J)]
  rfl

end Borders
end Gaps
