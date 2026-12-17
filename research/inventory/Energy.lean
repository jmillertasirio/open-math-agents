import Span

/-!
An integer potential for consecutive record values. The contribution
of a report to a target equals a term that can be summed by source.
-/

namespace Inventory

open Finset

variable (s : List ℕ) (i x : ℕ)

def deficit : ℤ := M s i - (C s i x : ℤ)

def weight : ℤ := M s i - 2 - (x : ℤ)

def energy : ℤ := M s i + ∑ x ∈ S s i, weight s i x * deficit s i x

theorem nonneg (r : Ready s i) : 0 ≤ energy s i := by
  have lo : (∑ x ∈ S s i, if x = M s i - 1 then -(M s i : ℤ) else 0) ≤
      ∑ x ∈ S s i, weight s i x * deficit s i x := by
    apply sum_le_sum
    intro x hx
    have hu := bound s i x
    have hd : 0 ≤ deficit s i x := by unfold deficit; omega
    have h := r.below x hx
    split
    · rename_i he
      have hw : weight s i x = -1 := by unfold weight; omega
      rw [hw, neg_one_mul]
      unfold deficit
      omega
    · apply mul_nonneg _ hd
      unfold weight
      omega
  rw [sum_ite_eq'] at lo
  unfold energy
  split at lo <;> omega

theorem energy_bound : energy s i ≤ M s i + (N s i : ℤ) * M s i ^ 2 := by
  have hi : (∑ x ∈ S s i, weight s i x * deficit s i x) ≤
      ∑ _ ∈ S s i, (M s i : ℤ)^2 := by
    apply sum_le_sum
    intro x _
    have h := bound s i x
    rw [sq]
    apply mul_le_mul _ _ _ (by positivity)
    · unfold weight; omega
    · unfold deficit; omega
    · unfold deficit; omega
  rw [sum_const, nsmul_eq_mul, ← N] at hi
  unfold energy
  exact add_le_add_right hi _

theorem sum_reports (f : ℕ → ℤ) :
    ∑ x ∈ S s (i+1), f x * (hits s i x).card = ∑ y ∈ S s i, f (C s i y) := by
  have h := sum_fiberwise_of_maps_to' (s := S s i) (t := S s (i+1))
    (g := C s i) (fun _ hx => next hx) f
  simpa only [hits, sum_const, nsmul_eq_mul, mul_comm] using h

variable {s i x} {a b : ℕ}

theorem old_total (hx : x ∈ S s i) (he : M s (i+1) = M s i + 1) :
    weight s (i+1) x * deficit s (i+1) x =
      weight s i x * deficit s i x + deficit s i x -
        weight s (i+1) x * (hits s i x).card := by
  unfold weight deficit
  rw [step, if_pos hx, he]
  push_cast
  ring

theorem new_total (h : Ready s i) (he : M s (i+1) = M s i + 1) :
    weight s (i+1) (M s i) * deficit s (i+1) (M s i) =
      -(M s (i+1) : ℤ) - weight s (i+1) (M s i) * (hits s i (M s i)).card := by
  unfold weight deficit
  rw [new_count h, he]
  push_cast
  ring

theorem change_energy (h : Span s a b) (hai : a ≤ i) (hib : i < b)
    (he : M s (i+1) = M s i + 1) :
    energy s (i+1) + M s i = energy s i + N s i := by
  have r := h.ready.later hai
  have visits : (∑ x ∈ S s (i+1), weight s (i+1) x * (hits s i x).card) =
      ∑ y ∈ S s i, (deficit s i y - 1) := by
    rw [sum_reports]
    refine sum_congr rfl fun y _ => ?_
    unfold weight deficit
    rw [he]
    push_cast
    ring
  rw [h.only hai hib, sum_insert r.fresh, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one, ← N] at visits
  have old : (∑ x ∈ S s i, weight s (i+1) x * deficit s (i+1) x) =
      ∑ x ∈ S s i, (weight s i x * deficit s i x + deficit s i x -
        weight s (i+1) x * (hits s i x).card) :=
    sum_congr rfl fun _ hx => old_total hx he
  rw [sum_sub_distrib, sum_add_distrib] at old
  unfold energy
  rw [h.only hai hib, sum_insert r.fresh, new_total r he, old]
  omega

end Inventory
