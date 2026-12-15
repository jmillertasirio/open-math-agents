import RunSizes

/-!
# Concentration in the longest run

If the squared height is at least 64 times the length cutoff,
a single run accounts for at least 31/32 of the height. All
statements are over natural numbers, without a square root.
-/

namespace Gaps
namespace Tall

def peak : List ℕ → ℕ
  | [] => 0
  | k::z => max k (peak z)

variable {k n : ℕ} {l z : List ℕ}

theorem le_peak (h : k ∈ z) : k ≤ peak z := by
  induction z with
  | nil => contradiction
  | cons j z ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl|a
    · exact le_max_left _ _
    exact le_trans (ih a) (le_max_right _ _)

theorem peak_mem (h : 0 < peak z) : peak z ∈ z := by
  induction z with
  | nil => simp [peak] at h
  | cons k z ih =>
    rw [peak] at h ⊢
    by_cases a : peak z ≤ k
    · rw [max_eq_left a]
      exact List.mem_cons_self
    rw [max_eq_right (by omega : k ≤ peak z)]
    exact List.mem_cons_of_mem _ (ih (by omega))

theorem square (z : List ℕ) : z.sum*z.sum ≤ z.sum*peak z + 2*pairs z := by
  induction z with
  | nil => simp
  | cons k z ih =>
    rw [List.sum_cons,pairs,peak]
    have a := Nat.mul_le_mul_left k (le_max_left k (peak z))
    have b := Nat.mul_le_mul_left z.sum (le_max_right k (peak z))
    calc
      _ = k*k+z.sum*z.sum+2*(k*z.sum) := by ring
      _ ≤ k*max k (peak z)+(z.sum*max k (peak z)+2*pairs z)+2*(k*z.sum) := by omega
      _ = _ := by ring

theorem spread (v : Sizes l z) (h : Legal l) :
    l.length*l.length ≤ l.length*peak z + 2*l.sum := by
  have a := square z
  rw [height v] at a
  have b := pair_bound v h
  omega

theorem dominant (v : Sizes l z) (h : Legal l)
    (a : 64*l.sum ≤ l.length*l.length) :
    31*l.length ≤ 32*peak z := by
  by_cases e : l.length = 0
  · simp [e]
  have t := spread v h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  calc
    _ = 31*(l.length*l.length) := by ring
    _ ≤ 32*(l.length*peak z) := by omega
    _ = _ := by ring

/-- The powers of two used below are determined by the largest run. -/
def scale (z : List ℕ) := 2^(peak z).log2

theorem dyadic (h : 0 < peak z) : scale z ≤ peak z ∧ peak z < 2*scale z := by
  have a := Nat.lt_log2_self (n := peak z)
  rw [pow_succ,Nat.mul_comm] at a
  exact ⟨Nat.log2_self_le h.ne',a⟩

theorem ceiling (v : Sizes l z) (h : Legal l) (u : l.sum ≤ n)
    (t : 64*n ≤ l.length*l.length) (e : 0 < n) :
    scale z ≤ peak z ∧ peak z < 2*scale z ∧ l.length < 3*scale z ∧
      4*n < scale z*scale z := by
  have a := dominant v h (by omega)
  have b : 0 < l.length := by
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q] at t
    omega
  obtain ⟨x,y⟩ := dyadic (show 0 < peak z by omega)
  have m : l.length < 3*scale z := by omega
  refine ⟨x,y,m,?_⟩
  have s := Nat.mul_self_le_mul_self m.le
  rw [show 3*scale z*(3*scale z) = 9*(scale z*scale z) by ring] at s
  omega

theorem large (v : Sizes l z) (h : Legal l) (u : l.sum ≤ n)
    (t : 64*n ≤ l.length*l.length) (e : 2^96 ≤ n) :
    50 ≤ (peak z).log2 := by
  obtain ⟨x,y,s,r⟩ := ceiling v h u t (by omega)
  have p : peak z ≠ 0 := by omega
  apply (Nat.le_log2 p).mpr
  by_contra! g
  have i := Nat.mul_self_le_mul_self (show scale z ≤ 2^49 by
    have j := (Nat.le_log2 p).not.mpr (not_le.mpr g)
    exact Nat.pow_le_pow_right (by decide) (by omega))
  omega

end Tall
end Gaps
