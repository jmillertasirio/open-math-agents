import Bands

/-!
# Weighted upper bounds on sets of gap lists
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

def wt (w : ℝ) (l : List ℕ) := w^(2-phase l)
def mass (w : ℝ) (P : Finset (List ℕ)) := ∑ l ∈ P, wt w l
def S (w : ℝ) (K n : ℕ) := mass w (layer K n)

variable {w : ℝ} {P Q : Finset (List ℕ)} {l : List ℕ} {K n p k : ℕ}

theorem unit (e : 1 ≤ w) (l : List ℕ) : 1 ≤ wt w l := one_le_pow₀ e

theorem positive_wt (e : 1 ≤ w) (l : List ℕ) : 0 ≤ wt w l :=
  zero_le_one.trans (unit e l)

theorem total (e : 1 ≤ w) (P : Finset (List ℕ)) : 0 ≤ mass w P :=
  sum_nonneg (fun l _ => positive_wt e l)

theorem monotone (e : 1 ≤ w) (h : P ⊆ Q) : mass w P ≤ mass w Q :=
  sum_le_sum_of_subset_of_nonneg h (fun l _ _ => positive_wt e l)

theorem mass_union (e : 1 ≤ w) (P Q : Finset (List ℕ)) :
    mass w (P ∪ Q) ≤ mass w P + mass w Q := by
  have a : mass w (P ∪ Q) + mass w (P ∩ Q) = mass w P + mass w Q :=
    sum_union_inter
  rw [← a]
  exact le_add_of_nonneg_right (total e _)

theorem mass_union_many {α : Type} (e : 1 ≤ w) (s : Finset α)
    (f : α → Finset (List ℕ)) :
    mass w (s.biUnion f) ≤ ∑ i ∈ s, mass w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s b ih =>
    rw [biUnion_insert,sum_insert b]
    exact (mass_union e _ _).trans (add_le_add_right ih _)

theorem mass_image {α : Type} (e : 1 ≤ w) (s : Finset α)
    (f : α → List ℕ) (B : α → ℝ) (h : ∀ i ∈ s, wt w (f i) ≤ B i) :
    mass w (s.image f) ≤ ∑ i ∈ s, B i := by
  refine (sum_image_le_of_nonneg (fun l _ => positive_wt e l)).trans ?_
  exact sum_le_sum h

theorem by_size (e : 1 ≤ w) (P : Finset (List ℕ)) :
    (P.card : ℝ) ≤ mass w P := by
  have a := sum_le_sum (s:=P) (f:=fun _ => (1:ℝ)) (g:=wt w) (fun l _ => unit e l)
  simpa [mass] using a

theorem at_most (e : 1 ≤ w) (l : List ℕ) : wt w l ≤ w^2 :=
  pow_le_pow_right₀ e (Nat.sub_le _ _)

theorem repeat_cost (e : 1 ≤ w) (t l : List ℕ) : wt w t ≤ w^2 * wt w l :=
  (at_most e t).trans (le_mul_of_one_le_right (sq_nonneg w) (unit e l))

theorem single_cost (e : 1 ≤ w) (b : Rank.Single p l) : wt w (p::l) ≤ wt w l :=
  pow_le_pow_right₀ e (exponents b).1

theorem early_cost (e : 1 ≤ w) (b : Rank.Single p l) (a : phase l < 2) :
    wt w (p::l) = w⁻¹ * wt w l := by
  unfold wt
  rw [← (exponents b).2 a,pow_succ']
  exact (inv_mul_cancel_left₀ (show w ≠ 0 by linarith) _).symm

theorem mass_seed (e : 1 ≤ w) :
    mass w (seeds K n) ≤ (K : ℝ) * (↑(n/K) : ℝ) * ((pool (2*n/K)).card : ℝ) * w^2 := by
  unfold seeds
  refine (mass_image e _ _ (fun _ => w^2) (fun _ _ => at_most e _)).trans ?_
  have a : 2*K-K = K := by omega
  simp [Nat.card_Icc,Nat.card_Ico,a]

theorem vanish (w : ℝ) (h : n < K) : S w K n = 0 := by
  simp [S,empty_layer h,mass]

end
end Tall
end Gaps
