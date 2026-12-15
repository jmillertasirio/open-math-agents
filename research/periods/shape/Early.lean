import Motion

/-!
# Restricting the discarded lists to early offsets

The test for the remainder is constant on each progression. Compare
two sums on that remainder by comparing each progression separately.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

noncomputable def offset (l : List ℕ) : ℕ := by
  classical
  exact if e : ∃ q, (form l).eval q = l then e.choose else 0

noncomputable def early (N r t : ℕ) :=
  (late N r).filter fun l => offset l < t

theorem offset_eval {s : Form} (h : s.Accepted) (q : ℕ) : offset (s.eval q) = q := by
  have a : ∃ x, (form (s.eval q)).eval x = s.eval q := ⟨q,by rw [left h q]⟩
  rw [offset,dif_pos a]
  have t := a.choose_spec
  have e : (form (s.eval q)).Accepted := by rw [left h q];exact h
  exact (Form.unique e h t).2

theorem comparison (N r : ℕ) (f g : List ℕ → ℤ)
    (hf : ∀ l, N < l.sum → f l = 0) (hg : ∀ l, N < l.sum → g l = 0)
    (line : ∀ s : Form, s.Accepted → r ≤ s.step →
      ∑ q ∈ range N, f (s.eval q) ≤ ∑ q ∈ range N, g (s.eval q)) :
    ∑ l ∈ late N r, f l ≤ ∑ l ∈ late N r, g l := by
  let select (v : List ℕ → ℤ) (l : List ℕ) := if r ≤ (form l).step then v l else 0
  have e (v : List ℕ → ℤ) (hv : ∀ l, N < l.sum → v l = 0) :
      ∑ l ∈ late N r, v l =
        ∑ d ∈ Icc 1 N, ∑ l ∈ tails N, ∑ q ∈ range N, ∑ s ∈ plans d l.length,
          select v ((s.lift l).eval q) := by
    rw [late,sum_filter]
    apply nonempty_sum N (select v)
    intro l b
    simp [select,hv l b]
  rw [e f hf,e g hg]
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro l a
  rw [sum_comm,sum_comm (s := range N)]
  apply sum_le_sum
  intro s t
  obtain ⟨u,k,v,j⟩ := mem_plans.mp t
  have h := (accepted u).mpr ⟨(mem_tails.mp a).1,v,k⟩
  simp only [select,left h]
  by_cases p : r ≤ (s.lift l).step
  · simp only [if_pos p]
    exact line _ h p
  simp [p]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem total_high {N c : ℕ} (hc : 0 < c) (w : α → ℕ) (f : ℕ → ℤ)
    (h : ∀ z, N < z → f z = 0) (l : List ℕ) (e : N < l.sum) :
    totalAt c w f l = 0 := by
  have v : l.sum ≤ c*l.sum := by
    simpa using Nat.mul_le_mul_right l.sum (show 1 ≤ c from hc)
  apply sum_eq_zero
  intro x _
  apply h
  rw [exponent]
  omega

theorem limited {p : Polynomial ℤ} {N n a J c r : ℕ} {u : ℕ → ℕ}
    (span : Span N p a J) (v : Covers N p u) (h : n ≤ N)
    (hc : 0 < c) (hr : 0 < r) (w : α → ℕ) :
    -((p * ∑ l ∈ late N r, row c w X l).coeff n) ≤
      (cost N u (demand (early N r (J/(c*r)+1)) c w) : ℤ) := by
  let f (z : ℕ) := -payment p n z
  let t := J/(c*r)+1
  let g (l : List ℕ) := if offset l < t then totalAt c w (bill N u) l else 0
  have zf (z : ℕ) (k : N < z) : f z = 0 := by simp [f,payment,show ¬z ≤ n by omega]
  have zb (z : ℕ) (k : N < z) : bill N u z = 0 := by
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)
  have zg (l : List ℕ) (e : N < l.sum) : g l = 0 := by
    simp [g,total_high hc w _ zb l e]
  rw [← sum_bills,early,sum_filter,mul_sum,finsetSum_coeff,← sum_neg_distrib]
  simp only [row_coeff,← sum_neg_distrib]
  apply comparison N r (totalAt c w f) g (total_high hc w f zf) zg
  intro s a b
  simp only [g,offset_eval a]
  exact fixed_ranks span v h hc hr b w

/-- Charging only the first possible offsets suffices for the lower
bound at a positive cutoff. -/
theorem early_lower {p : Polynomial ℤ} {N n a J c r : ℕ} {u : ℕ → ℕ}
    (span : Span N p a J) (v : Covers N p u) (h : n ≤ N)
    (hc : 0 < c) (hr : 0 < r) (w : α → ℕ)
    (g : ℕ → ℕ) (hg : ∀ m ≤ N, demand (early N r (J/(c*r)+1)) c w m ≤ g m) :
    (p * partialSum N c r w X).coeff n - (cost N u g : ℤ) ≤
      (p * F N (c+∑ i, w i) w X).coeff n := by
  rw [cutoff N c r n w hc h p]
  have x := limited span v h hc hr w
  have y := cost_mono N u _ g hg
  omega

end Borders
end Gaps
