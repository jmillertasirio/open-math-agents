import Uniform

/-!
# Integer bin weights

Intersect the scaled uniform interval with the bins. Count each
precise prefix in the bin of its own lower endpoint. Both operations
can be performed before making any other choice.
-/

namespace Gaps
namespace Rank
open Finset

def overlap (A Z D k : ℕ) := min Z ((k+1)*D) - max A (k*D)

theorem slice {D : ℕ} (p : 0 < D) (A Z k : ℕ) :
    ((Ico A Z).filter fun x => x/D = k) = Ico (max A (k*D)) (min Z ((k+1)*D)) := by
  ext x
  rw [mem_filter,mem_Ico,mem_Ico,max_le_iff,lt_min_iff,← Nat.le_div_iff_mul_le p,
    ← Nat.div_lt_iff_lt_mul p]
  omega

theorem aggregate {A Z D B : ℕ} (p : 0 < D) (e : Z ≤ (B+1)*D) (g : ℕ → ℕ) :
    ∑ x ∈ Ico A Z, g (x/D) = ∑ k ∈ range (B+1), overlap A Z D k * g k := by
  have h : ∀ x ∈ Ico A Z, x/D ∈ range (B+1) := by
    intro x a
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (lt_of_lt_of_le (mem_Ico.mp a).2 e))
  rw [← sum_fiberwise_of_maps_to' (g := fun x => x/D) h g]
  apply sum_congr rfl
  intro k _
  rw [sum_const,slice p,Nat.card_Ico,smul_eq_mul,overlap]

def hits (r : ℕ) (t : ℕ → ℕ) (k : ℕ) := ((range (r+1)).filter fun j => t j = k).card

theorem group_front {r B : ℕ} (t g : ℕ → ℕ) (e : ∀ i ≤ r, t i ≤ B) :
    ∑ i ∈ range (r+1), g (t i) = ∑ k ∈ range (B+1), hits r t k * g k := by
  have h : ∀ i ∈ range (r+1), t i ∈ range (B+1) :=
    fun i a => mem_range.mpr (Nat.lt_succ_of_le (e i (Nat.le_of_lt_succ (mem_range.mp a))))
  rw [← sum_fiberwise_of_maps_to' h g]
  exact sum_congr rfl (fun k _ => by rw [sum_const,smul_eq_mul,hits])

def units (a W : ℕ) := a*W

def bin (a V q t : ℕ) := (a*t)/(V*q)

theorem bin_le {q V a m t x : ℕ} (p : 0 < q) (h : t*m ≤ q*x) :
    bin a V q t * V * m ≤ a*x := by
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = (a*t/(V*q)*(V*q))*m := by unfold bin;ring
    _ ≤ (a*t)*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = a*(t*m) := Nat.mul_assoc _ _ _
    _ ≤ a*(q*x) := Nat.mul_le_mul_left a h
    _ = a*x*q := by ring

theorem bin_max {a V q t B : ℕ} (p : 0 < q) (v : 0 < V) (k : a ≤ B*V) (e : t ≤ q) :
    bin a V q t ≤ B := by
  have h := bin_le (V := V) (a := a) (m := 1) (x := 1) p (by simpa using e)
  simp only [Nat.mul_one] at h
  exact Nat.le_of_mul_le_mul_right (le_trans h k) v

end Rank
end Gaps
