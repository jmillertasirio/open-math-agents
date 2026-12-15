import Expansion

/-!
# The same identity expressed with suffix lengths

The prefix sums of a legal list are distinct. Independently choosing
one for each label is equivalent to choosing a suffix length for
each label, with both endpoints available.
-/

namespace Gaps
namespace Borders
open Finset Script

def suffixes (l : List ℕ) : Finset ℕ := (cuts l).image fun p => l.sum-p

def suffix (l : List ℕ) (i : ℕ) : ↥(suffixes l) :=
  ⟨l.sum-part l i,mem_image.mpr ⟨part l i,part_mem l i,rfl⟩⟩

variable {R : Type*} [CommRing R] {α : Type} [Fintype α] {l : List ℕ}

theorem suffix_bound (x : ↥(suffixes l)) : x.val ≤ l.sum := by
  obtain ⟨p,_,e⟩ := mem_image.mp x.property
  rw [← e]
  exact Nat.sub_le _ _

theorem by_suffix (h : Legal l) (z : R) (v : ℕ) :
    factor z l v = ∑ x : ↥(suffixes l), z^(v*(l.sum-x.val)) := by
  unfold factor
  apply sum_bij (fun i _ => suffix l i)
  · intros
    exact mem_univ _
  · intro i a j b e
    have p := congrArg Subtype.val e
    change l.sum-part l i = l.sum-part l j at p
    have q := Gaps.part_le l i
    have r := Gaps.part_le l j
    exact (part_same (positive h) (Nat.le_of_lt_succ (mem_range.mp a))
      (Nat.le_of_lt_succ (mem_range.mp b))).mp (by omega)
  · intro x _
    obtain ⟨p,t,e⟩ := mem_image.mp x.property
    obtain ⟨i,b,rfl⟩ := mem_part t
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le b),Subtype.ext e⟩
  · intro i _
    have e := Gaps.part_le l i
    simp only [suffix,Nat.sub_sub_self e]

theorem suffix_power (w : α → ℕ) (c : ℕ) (x : α → ↥(suffixes l)) :
    c*l.sum + (∑ i, w i * (l.sum-(x i).val)) =
      (c+∑ i, w i)*l.sum - ∑ i, w i*(x i).val := by
  have v : (∑ i, w i * (l.sum-(x i).val)) + (∑ i, w i*(x i).val) =
      (∑ i, w i)*l.sum := by
    rw [← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← Nat.mul_add,Nat.sub_add_cancel (suffix_bound (x i))]
  rw [Nat.add_mul]
  omega

variable [DecidableEq α]

def F (b C : ℕ) (w : α → ℕ) (z : R) :=
  ∑ l ∈ tails b, ∑ x : α → ↥(suffixes l), z^(C*l.sum - ∑ i, w i*(x i).val)

theorem convert_row (w : α → ℕ) (c : ℕ) (z : R) (h : Legal l) :
    row c w z l = ∑ x : α → ↥(suffixes l), z^((c+∑ i, w i)*l.sum - ∑ i, w i*(x i).val) := by
  simp only [row,by_suffix h]
  rw [Fintype.prod_sum (κ := fun _ : α => ↥(suffixes l))
    (fun i j => z^(w i*(l.sum-j.val))),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_pow_eq_pow_sum,← pow_add,suffix_power]

theorem convert_series (w : α → ℕ) (b c : ℕ) (z : R) :
    marked b c w z = F b (c+∑ i, w i) w z := by
  exact sum_congr rfl (fun _ a => convert_row w c z (mem_tails.mp a).1)

end Borders
end Gaps
