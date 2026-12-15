import Residual

/-!
# The contribution of one assignment

Each mark independently chooses a prefix, including zero and the
full prefix. Its weighted length contributes to the exponent. A
multiplier shifts the output coefficient by that exponent.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev Places (α : Type) (l : List ℕ) := α → Fin (l.length+1)

def exponent (c : ℕ) (w : α → ℕ) (l : List ℕ) (x : Places α l) : ℕ :=
  c*l.sum + ∑ i, w i*part l (x i).val

theorem row_sum {R : Type*} [CommRing R] (z : R) (c : ℕ) (w : α → ℕ) (l : List ℕ) :
    row c w z l = ∑ x : Places α l, z^exponent c w l x := by
  have e (i : α) : Script.factor z l (w i) =
      ∑ j : Fin (l.length+1), z^(w i * part l j.val) :=
    (Fin.sum_univ_eq_sum_range (fun j => z^(w i * part l j)) _).symm
  simp only [row,e]
  rw [Fintype.prod_sum (κ := fun _ : α => Fin (l.length+1))
    (fun i j => z^(w i * part l j.val)),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_pow_eq_pow_sum,← pow_add,exponent]

def payment (p : Polynomial ℤ) (n z : ℕ) := if z ≤ n then p.coeff (n-z) else 0

theorem row_coeff (p : Polynomial ℤ) (n c : ℕ) (w : α → ℕ) (l : List ℕ) :
    (p * row c w X l).coeff n = ∑ x : Places α l, payment p n (exponent c w l x) := by
  rw [row_sum,mul_sum,finsetSum_coeff]
  exact sum_congr rfl (fun _ _ => coeff_mul_X_pow' _ _ _)

def Covers (N : ℕ) (p : Polynomial ℤ) (u : ℕ → ℕ) : Prop :=
  ∀ j ≤ N, -(p.coeff j) ≤ ∑ i ∈ range (j+1), (u i : ℤ)

def bill (N : ℕ) (u : ℕ → ℕ) (z : ℕ) : ℤ :=
  ∑ i ∈ range (N+1), if z+i ≤ N then (u i : ℤ) else 0

theorem bill_nonneg (N : ℕ) (u : ℕ → ℕ) (z : ℕ) : 0 ≤ bill N u z := by
  unfold bill
  exact sum_nonneg (fun _ _ => by split <;> simp)

theorem bill_mono {N M z t : ℕ} (u : ℕ → ℕ) (h : N ≤ M) (g : t ≤ z) :
    bill N u z ≤ bill M u t := by
  unfold bill
  rw [← sum_filter,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i a
    obtain ⟨k,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  exact fun _ _ _ => by simp

theorem pay_bound {N n : ℕ} {p : Polynomial ℤ} {u : ℕ → ℕ} (v : Covers N p u)
    (h : n ≤ N) (z : ℕ) : -payment p n z ≤ bill N u z := by
  unfold payment
  split
  next g =>
    have e : ((range (N+1)).filter fun i => z+i ≤ N) = range (N-z+1) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    apply le_trans (v (n-z) (by omega))
    rw [bill,← sum_filter,e]
    apply sum_le_sum_of_subset_of_nonneg
    · exact range_mono (by omega)
    exact fun _ _ _ => by simp
  next =>
    rw [neg_zero]
    exact bill_nonneg _ _ _

end Borders
end Gaps
