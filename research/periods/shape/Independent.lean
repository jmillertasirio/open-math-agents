import Locations

/-!
# Applying one-mark estimates independently

A comparison valid for every decreasing test function persists when
independent choices are added. Both the choices and the comparison
masses are finite. No probability or limiting argument is used.
-/

namespace Gaps
namespace Rank
open Finset

variable {α β γ : Type} [Fintype β] [Fintype γ]

def One (d : ℕ) (x : β → ℕ) (y u : γ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Antitone f → d * (∑ i, f (x i)) ≤ ∑ j, u j * f (y j)

variable {n : ℕ}

theorem separate (y u : Fin (n+1) → γ → ℕ) (f : ℕ → ℕ) :
    (∑ z : Fin (n+1) → γ, (∏ i, u i (z i)) * f (∑ i, y i (z i))) =
    ∑ a : γ, u 0 a * ∑ z : Fin n → γ,
      (∏ i : Fin n, u i.succ (z i)) * f (y 0 a + ∑ i : Fin n, y i.succ (z i)) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => γ)).sum_comp
    (fun z => (∏ i, u i (z i)) * f (∑ i, y i (z i))),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.consEquiv_apply,
    Fin.cons_zero,Fin.cons_succ,Nat.mul_assoc]

theorem separate_sum (x : Fin (n+1) → β → ℕ) (f : ℕ → ℕ) :
    (∑ z : Fin (n+1) → β, f (∑ i, x i (z i))) =
    ∑ a : β, ∑ z : Fin n → β, f (x 0 a + ∑ i : Fin n, x i.succ (z i)) := by
  simpa using separate x (fun _ _ => 1) f

theorem many_fin (d : Fin n → ℕ) (x : Fin n → β → ℕ) (y u : Fin n → γ → ℕ)
    (p : ∀ i, One (d i) (x i) (y i) (u i)) (f : ℕ → ℕ) (h : Antitone f) :
    (∏ i, d i) * (∑ z : Fin n → β, f (∑ i, x i (z i))) ≤
    ∑ z : Fin n → γ, (∏ i, u i (z i)) * f (∑ i, y i (z i)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g (v : ℕ) := (∏ i : Fin n, d i.succ) *
      ∑ z : Fin n → β, f (v + ∑ i : Fin n, x i.succ (z i))
    have m : Antitone g := by
      intro a b e
      apply Nat.mul_le_mul_left
      exact sum_le_sum (fun _ _ => h (Nat.add_le_add_right e _))
    rw [Fin.prod_univ_succ,separate_sum,separate,Nat.mul_assoc,mul_sum]
    apply le_trans (p 0 g m)
    apply sum_le_sum
    intro a _
    apply Nat.mul_le_mul_left
    exact ih (fun i => d i.succ) (fun i => x i.succ) (fun i => y i.succ)
      (fun i => u i.succ) (fun i => p i.succ) (fun v => f (y 0 a + v))
      (fun _ _ e => h (Nat.add_le_add_left e _))

variable [Fintype α] [DecidableEq α]

theorem reindex (e : Fin n ≃ α) (y u : α → γ → ℕ) (f : ℕ → ℕ) :
    (∑ z : α → γ, (∏ i, u i (z i)) * f (∑ i, y i (z i))) =
    ∑ z : Fin n → γ, (∏ i, u (e i) (z i)) * f (∑ i, y (e i) (z i)) := by
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl γ))
  intro z
  simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_symm]
  rw [← e.prod_comp (fun i => u i (z i)),← e.sum_comp (fun i => y i (z i))]

theorem independent (d : α → ℕ) (x : α → β → ℕ) (y u : α → γ → ℕ)
    (p : ∀ i, One (d i) (x i) (y i) (u i)) (f : ℕ → ℕ) (h : Antitone f) :
    (∏ i, d i) * (∑ z : α → β, f (∑ i, x i (z i))) ≤
    ∑ z : α → γ, (∏ i, u i (z i)) * f (∑ i, y i (z i)) := by
  let e := (Fintype.equivFin α).symm
  have a : (∑ z : α → β, f (∑ i, x i (z i))) =
      ∑ z : Fin (Fintype.card α) → β, f (∑ i, x (e i) (z i)) := by
    simpa using reindex e x (fun _ _ => 1) f
  rw [a,reindex e y u f,← e.prod_comp d]
  exact many_fin _ _ _ _ (fun i => p (e i)) f h

end Rank
end Gaps
