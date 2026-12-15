import Labels

/-!
# Removing the unequal-neighbour conditions

An equality contributes one factor of minus one when it is selected
for contraction. A nonempty set of violated inequalities therefore
cancels completely.
-/

namespace Gaps
namespace Script
open Finset

def Tied (J : Finset ℕ) (u : ℕ → ℕ) : Prop := ∀ i ∈ J, u (i-1) = u i

instance (J : Finset ℕ) (u : ℕ → ℕ) : Decidable (Tied J u) := by
  unfold Tied
  infer_instance

variable {R : Type*} [CommRing R]

theorem inclusion (E : Finset ℕ) (u : ℕ → ℕ) :
    (if Avoid E u then (1:R) else 0) =
      ∑ J ∈ E.powerset, if Tied J u then (-1:R)^J.card else 0 := by
  let f (i : ℕ) : R := if u (i-1) = u i then -1 else 0
  calc
    _ = ∏ i ∈ E, (1+f i) := by
      split
      next h =>
        symm
        exact prod_eq_one (fun i a => by simp [f,h i a])
      next h =>
        unfold Avoid at h
        push Not at h
        obtain ⟨i,a,b⟩ := h
        exact (prod_eq_zero a (by simp [f,b])).symm
    _ = ∑ J ∈ E.powerset, ∏ i ∈ J, f i := prod_one_add _
    _ = _ := by
      apply sum_congr rfl
      intro J _
      split
      next h =>
        rw [← prod_const]
        exact prod_congr rfl (fun i a => if_pos (h i a))
      next h =>
        unfold Tied at h
        push Not at h
        obtain ⟨i,a,b⟩ := h
        exact prod_eq_zero a (if_neg b)

theorem expand {m f : ℕ} (E : Finset ℕ) (g : Labels f m → R) :
    ∑ x : Labels f m with Avoid E (val x), g x =
      ∑ J ∈ E.powerset, (-1:R)^J.card *
        ∑ x : Labels f m with Tied J (val x), g x := by
  calc
    _ = ∑ x : Labels f m, (if Avoid E (val x) then (1:R) else 0) * g x := by
      simp [sum_filter,ite_mul]
    _ = ∑ x : Labels f m, ∑ J ∈ E.powerset,
        (if Tied J (val x) then (-1:R)^J.card else 0) * g x := by
      simp only [inclusion,sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp [sum_filter,mul_sum,ite_mul,mul_ite]

end Script
end Gaps
