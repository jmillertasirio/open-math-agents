import Mathlib
import FormalConjectures.OEIS.«160324»

/-!
# Two conventions used in the finite verification

A strip from u to v covers the integers in [u,v+d−2]. Each individual
triple supplies a strip with equal endpoints u = v.
-/

namespace Levels

open OeisA160324

abbrev T (n : ℕ) := n.choose 2

theorem step (n : ℕ) : T (n + 1) = n + T n := by
  unfold T
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]

theorem index_bound (n : ℕ) : n ≤ T n + 1 ∧ 2 * n ≤ T n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step]
    have : 0 ≤ T n := by omega
    omega

def Sum (d x y z : ℕ) :=
  polygonalNumber (d + 2) x + polygonalNumber (d + 3) y + polygonalNumber (d + 4) z

def Reach (q d n : ℕ) : Prop :=
  ∃ x y z : ℕ, x ≤ q + 1 ∧ y ≤ q + 1 ∧ z ≤ q + 1 ∧ Sum d x y z ≤ n ∧ n + 2 ≤ Sum d x y z + d

def Strip (q d a b : ℕ) : Prop := ∀ n, a ≤ n → n + 2 ≤ b + d → Reach q d n

variable {q d u v w x y z : ℕ}

theorem unpack (d x y z : ℕ) :
    Sum d x y z = d * (T x + T y + T z) + (x + y + z + T y + 2 * T z) := by
  simp only [Sum, polygonalNumber, T, ←Nat.choose_two_right]
  rw [show d + 2 - 2 = d by omega, show d + 3 - 2 = d + 1 by omega,
      show d + 4 - 2 = d + 2 by omega]
  ring

theorem single {a : ℕ} (hx : x ≤ q + 1) (hy : y ≤ q + 1) (hz : z ≤ q + 1)
    (e : Sum d x y z = a) : Strip q d a a := by
  intro n h₁ h₂
  exact ⟨x, y, z, hx, hy, hz, e.le.trans h₁, by omega⟩

theorem Strip.join (f : Strip q d u v) (g : Strip q d w x)
    (h : w + 1 ≤ v + d) : Strip q d u x := by
  intro n a b
  by_cases p : n + 2 ≤ v + d
  · exact f n a p
  exact g n (by omega) b

end Levels
