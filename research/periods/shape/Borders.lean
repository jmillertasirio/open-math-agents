import Prefixes

/-!
# Splitting arbitrary marks at the first free gap

The series with border weights w and multiplier C has exponent
C times the length less the weighted sum of suffixes. Equivalently it
has an unmarked cost c equal to C minus the sum of the weights, plus
a weighted sum of prefixes. This second convention works over the
natural numbers, including on the empty list.
-/

namespace Gaps
namespace Borders
open Finset Script

variable {R : Type*} [CommRing R] {α : Type} [Fintype α]

def row (c : ℕ) (w : α → ℕ) (z : R) (l : List ℕ) : R :=
  z^(c*l.sum) * ∏ i, factor z l (w i)

def marked (b c : ℕ) (w : α → ℕ) (z : R) : R :=
  ∑ l ∈ tails b, row c w z l

theorem empty_row (c : ℕ) (w : α → ℕ) (z : R) : row c w z [] = 1 := by
  simp [row,factor,part]

def before (a : List ℕ) (h v : ℕ) (z : R) : R :=
  ∑ j ∈ range (h+1), z^(v*part a j)

theorem factor_split {a : List ℕ} {h : ℕ} (len : a.length = h)
    (l : List ℕ) (p v : ℕ) (z : R) :
    factor z (a++p::l) v =
      before a h v z + z^(v*(a.sum+p)) * factor z l v := by
  subst h
  rw [factor,List.length_append,List.length_cons,
    show a.length+(l.length+1)+1 = (a.length+1)+(l.length+1) by omega,
    sum_range_add,before,factor,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i t
    rw [part_before (Nat.le_of_lt_succ (mem_range.mp t))]
  apply sum_congr rfl
  intro i _
  rw [part_reach,Nat.mul_add,pow_add]

variable [DecidableEq α]

abbrev Choices (U : Finset α) (h : ℕ) := ↥U → Fin (h+1)

def subtotal (a : List ℕ) (w : α → ℕ) {U : Finset α} {h : ℕ}
    (t : Choices U h) := ∑ i : ↥U, w i.val * part a (t i).val

omit [Fintype α] in
theorem before_product (a : List ℕ) (h : ℕ) (w : α → ℕ) (U : Finset α) (z : R) :
    ∏ i ∈ U, before a h (w i) z = ∑ t : Choices U h, z^(subtotal a w t) := by
  rw [← prod_finset_coe _ U]
  simp only [subtotal,← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : ↥U => Fin (h+1))
    (fun i j => z^(w i.val * part a j.val))]
  exact prod_congr rfl (fun i _ => (Fin.sum_univ_eq_sum_range
    (fun j => z^(w i.val * part a j)) (h+1)).symm)

def kept (U : Finset α) := univ \ U

def base (c : ℕ) (w : α → ℕ) (U : Finset α) := c + ∑ i ∈ kept U, w i

def remnant (w : α → ℕ) (U : Finset α) (z : R) (l : List ℕ) :=
  ∏ i ∈ kept U, factor z l (w i)

def shift (a l : List ℕ) (p c : ℕ) (w : α → ℕ) {U : Finset α} {h : ℕ}
    (t : Choices U h) := c*l.sum + base c w U * (a.sum+p) + subtotal a w t

theorem split_row {a : List ℕ} {h : ℕ} (len : a.length = h)
    (l : List ℕ) (p c : ℕ) (w : α → ℕ) (z : R) :
    row c w z (a++p::l) =
      ∑ U ∈ (univ : Finset α).powerset, ∑ t : Choices U h,
        z^(shift a l p c w t) * remnant w U z l := by
  simp only [row,List.sum_append,List.sum_cons,factor_split len,prod_add,mul_sum]
  apply sum_congr rfl
  intro U _
  rw [before_product,prod_mul_distrib,prod_pow_eq_pow_sum,← sum_mul,
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [shift,base,remnant,kept,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  simp only [pow_add]
  ring

end Borders
end Gaps
