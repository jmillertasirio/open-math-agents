import Recurrence

/-!
# Stopping the expansion at a specified step

Under any polynomial multiplier, keep the empty term and the inner
steps below a cutoff. The exact remainder is the marked contribution
of all the nonempty lists with step at least that cutoff.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {R : Type*} [CommRing R] {α : Type} [Fintype α] [DecidableEq α]

theorem multiply {b : ℕ} {p q : Polynomial R} (e : ∀ m ≤ b, p.coeff m = q.coeff m)
    (g : Polynomial R) (n : ℕ) (h : n ≤ b) :
    (g*p).coeff n = (g*q).coeff n := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro i w
  have a : i.1+i.2 = n := by simpa using w
  rw [e i.2 (by omega)]

noncomputable def late (b r : ℕ) :=
  ((tails b).erase []).filter fun l => r ≤ (form l).step

def partialSum (b c r : ℕ) (w : α → ℕ) (z : R) :=
  1 + ∑ d ∈ Icc 1 b with d < r, newLayer b d c w z

theorem layer_step {s : Script} {l : List ℕ} {d b : ℕ} (a : l ∈ tails b)
    (e : s ∈ plans d l.length) (q : ℕ) :
    (form ((s.lift l).eval q)).step = d := by
  obtain ⟨f,k,v,t⟩ := mem_plans.mp e
  have w := (accepted f).mpr ⟨(mem_tails.mp a).1,v,k⟩
  rw [left w q,step f,t]

theorem late_coeff (b c r n : ℕ) (w : α → ℕ) (hc : 0 < c) (h : n ≤ b) :
    (∑ d ∈ Icc 1 b with r ≤ d, newLayer b d c w (X : Polynomial R)).coeff n =
      (∑ l ∈ late b r, row c w (X : Polynomial R) l).coeff n := by
  let g (l : List ℕ) := if r ≤ (form l).step then (row c w (X : Polynomial R) l).coeff n else 0
  have sm : ∀ l, b < l.sum → g l = 0 := by
    intro l e
    simp only [g,high_row w hc h l e,ite_self]
  rw [late,finsetSum_coeff,finsetSum_coeff,sum_filter,sum_filter,nonempty_sum b g sm]
  apply sum_congr rfl
  intro d _
  rw [← convert_layer,← by_step]
  simp only [finsetSum_coeff]
  by_cases u : r ≤ d
  · rw [if_pos u]
    apply sum_congr rfl
    intro l a
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro s e
    simp only [g,layer_step a e q,if_pos u]
  rw [if_neg u]
  symm
  apply sum_eq_zero
  intro l a
  apply sum_eq_zero
  intro q _
  apply sum_eq_zero
  intro s e
  simp only [g,layer_step a e q,if_neg u]

theorem cutoff (b c r n : ℕ) (w : α → ℕ) (hc : 0 < c) (h : n ≤ b) (g : Polynomial R) :
    (g * F b (c+∑ i, w i) w X).coeff n =
      (g * partialSum b c r w X).coeff n +
      (g * ∑ l ∈ late b r, row c w X l).coeff n := by
  have full := multiply (b := b) (fun m a => recurrence b c m w hc a) g n h
  have tail := multiply (b := b) (fun m a => late_coeff b c r m w hc a) g n h
  rw [full,← tail,← coeff_add,← mul_add,partialSum,add_assoc]
  have e := sum_filter_add_sum_filter_not (Icc 1 b) (fun d => d < r)
    (fun d => newLayer b d c w (X : Polynomial R))
  simp only [not_lt] at e
  rw [e]

end Borders
end Gaps
