import Suffixes

/-!
# The recurrence in terms of the marked series

The coefficient in every node can be expanded by the same rule.
The unmarked specialization recovers the exact period set counts
and the individual steps of their progression decomposition.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {R : Type*} [CommRing R] {α : Type} [Fintype α] [DecidableEq α]

def newLayer (b d c : ℕ) (w : α → ℕ) (z : R) :=
  ∑ s ∈ templates d, ∑ U ∈ (univ : Finset α).powerset, ∑ t : Choices U s.height,
    ∑ J ∈ s.links.powerset, (-1:R)^J.card * series b (stride s c w t) z *
      F b (2*stride s c w t) (child s c w t J) z

theorem convert_layer (b d c : ℕ) (w : α → ℕ) (z : R) :
    layer b d c w z = newLayer b d c w z := by
  unfold layer newLayer
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro J a
  have e := child_sum c w t (mem_powerset.mp a)
  rw [convert_series,show c+stride s c w t + (∑ i, child s c w t J i) =
    2*stride s c w t by omega]

/-- Write the multiplier as c plus the total weight. Each new multiplier
is twice the geometric step of its branch. -/
theorem recurrence (b c n : ℕ) (w : α → ℕ) (hc : 0 < c) (h : n ≤ b) :
    (F b (c+∑ i, w i) w (X : Polynomial R)).coeff n =
      (1 + ∑ d ∈ Icc 1 b, newLayer b d c w (X : Polynomial R)).coeff n := by
  rw [← convert_series,identity b c n w hc h,expansion]
  simp only [convert_layer]

def unmarked : Empty → ℕ := Empty.elim

theorem without_marks (z : R) (l : List ℕ) : row 1 unmarked z l = z^l.sum := by
  simp [row]

theorem unmarked_layer (b d : ℕ) (z : R) :
    newLayer b d 1 unmarked z = times d b z * spectrum d b z := by
  rw [← convert_layer,← by_step,Script.spectrum,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [times,sum_mul,← signed_sum]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro s t
  obtain ⟨f,_,_,h⟩ := mem_plans.mp t
  rw [without_marks,Form.affine,step f,birth_formula f,h,← pow_add,Nat.add_comm,origin]

theorem layer_counts (b d n : ℕ) (h : n ≤ b) (p : 0 < d) :
    (newLayer b d 1 unmarked (X : Polynomial R)).coeff n = (total d n : R) := by
  rw [unmarked_layer,← signed_total d n b b p h h]

theorem period_sets (b n : ℕ) (h : n ≤ b) :
    (F b 1 unmarked (X : Polynomial R)).coeff n = (OMA.S_oeis_a005434.a n : R) := by
  have e : 1 = 1 + ∑ i, unmarked i := by simp
  rw [e,recurrence b 1 n unmarked (by decide) h,signed_counts n b h,counts]
  simp only [unmarked_layer]

end Borders
end Gaps
