import Cyclotomic

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

lemma small_bounds {x : ℤ} (h : 9 ≤ x.natAbs) :
    x.natAbs^21 ≤ (smallFactor x).natAbs ∧ (smallFactor x).natAbs ≤ x.natAbs^23 := by
  let u := x.natAbs
  have hu : 9 ≤ u := h
  obtain ⟨l,r⟩ := tri_bounds h
  obtain ⟨l₇,r₇⟩ := pow_bound h (by decide : 0 < 7)
  obtain ⟨l₅,r₅⟩ := pow_bound h (by decide : 0 < 5)
  have eq := congrArg Int.natAbs (small_id x)
  rw [Int.natAbs_mul,Int.natAbs_mul] at eq
  have t : 0 < (tri x).natAbs := by nlinarith
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4*(tri x).natAbs)
    calc
      u^21*(4*(tri x).natAbs) ≤ u^21*(4*(2*u^2)) := by gcongr
      _ = 8*u^23 := by ring
      _ ≤ u*u^23 := Nat.mul_le_mul_right _ (by omega)
      _ = u^(7*2)*u^(5*2) := by ring
      _ ≤ 2*(tri (x^7)).natAbs*(2*(tri (x^5)).natAbs) := Nat.mul_le_mul l₇ l₅
      _ = (smallFactor x).natAbs*(4*(tri x).natAbs) := by linarith only [eq]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < u^2)
  calc
    (smallFactor x).natAbs*u^2 ≤ (smallFactor x).natAbs*(2*(tri x).natAbs) :=
      Nat.mul_le_mul_left _ l
    _ = 2*((tri (x^7)).natAbs*(tri (x^5)).natAbs) := by linarith only [eq]
    _ ≤ 2*(2*u^(7*2)*(2*u^(5*2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r₇ r₅)
    _ = 8*u^24 := by ring
    _ ≤ u*u^24 := Nat.mul_le_mul_right _ (by omega)
    _ = u^23*u^2 := by ring

/-- First append a multiplier of degree 22, then one of degree 48.
The intermediate product is already large enough for the second step. -/
lemma ready_cofactor {n : ℕ} {x : ℤ} (hx : 9 ≤ x.natAbs) (pn : Ready n)
    (size : x.natAbs^35 ≤ 2*n) : Ready (n*(tri (x^35)).natAbs) := by
  let u := x.natAbs
  let r := (smallFactor x).natAbs
  let s := (lastFactor x).natAbs
  have hu : 9 ≤ u := hx
  obtain ⟨lr,hr⟩ := small_bounds hx
  have rp : 0 < r := lt_of_lt_of_le (by positivity) lr
  have top : r ≤ 2*n := hr.trans ((Nat.pow_le_pow_right (by omega) (by decide : 23 ≤ 35)).trans size)
  have eq : (tri (x^35)).natAbs = r*s := by rw [factor_id,Int.natAbs_mul]
  obtain ⟨lo,hi⟩ := pow_bound hx (by decide : 0 < 35)
  have sp : 0 < s := by
    have h : 0 < x.natAbs^(35*2) := by positivity
    rw [eq] at lo
    by_contra! bad
    rw [show s = 0 by omega,mul_zero] at lo
    exact h.not_ge (by simpa using lo)
  have small : s ≤ 2*(n*r) := by
    apply Nat.le_of_mul_le_mul_left _ rp
    calc
      r*s = (tri (x^35)).natAbs := eq.symm
      _ ≤ 2*u^(35*2) := hi
      _ ≤ u^7*u^(35*2) := Nat.mul_le_mul_right _
        ((by omega : 2 ≤ u).trans (Nat.le_self_pow (by decide) _))
      _ = u^35*u^21*u^21 := by ring
      _ ≤ 2*n*r*r := Nat.mul_le_mul (Nat.mul_le_mul size lr) lr
      _ = r*(2*(n*r)) := by ring
  rw [eq,← mul_assoc]
  exact (pn.mul rp top).mul sp small

end Runs

end PracticalOrbit
