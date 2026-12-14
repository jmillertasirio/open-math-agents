import Mathlib

/-!
Part of the primitive representation proof for 840n+599.
Adapted from my research/ordinary/Seed.lean and the A287616 proofs
listed there, under Apache-2.0. See README.md for credits.
-/

namespace Nona

namespace NonaSmallPrimes

open Polynomial

private theorem liftSquare {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (h : ‖a - b‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ ‖2 * a * z‖ = ‖2 * a‖ := by
  let f : Polynomial ℤ_[p] := C a * X ^ 2 - C b
  have hf (t : ℤ_[p]) : f.aeval t = a * t ^ 2 - b := by simp [f]
  have hg (t : ℤ_[p]) : f.derivative.aeval t = 2 * a * t := by
    simp [f]
    ring
  have hstart : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa only [hf, hg, one_pow, mul_one] using h
  obtain ⟨z, hz, -, hnorm, -⟩ := hensels_lemma hstart
  exact ⟨z, sub_eq_zero.mp (by simpa only [hf] using hz),
    by simpa only [hg, mul_one] using hnorm⟩

private theorem liftSquareUnit {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (ha : ‖2 * a‖ = 1) (hab : ‖a - b‖ < 1) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ IsUnit z := by
  obtain ⟨z, hz, hnorm⟩ := liftSquare a b (by simpa [ha] using hab)
  exact ⟨z, hz, PadicInt.isUnit_iff.mpr (by simpa [norm_mul, ha] using hnorm)⟩

private theorem caseTwo (n : ℕ) :
    ∃ a b c : ℤ_[2], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[2]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hdiv : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ -(840 * (n : ℤ)) - 584 :=
    ⟨-105 * (n : ℤ) - 73, by push_cast; ring⟩
  have hres : ‖((-(840 * (n : ℤ)) - 584) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv

  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p:=2)
  have hh : ‖(1 : ℤ_[2]) - (840 * (n : ℤ_[2]) + 585)‖ < ‖2 * (1 : ℤ_[2])‖ ^ 2 := by
    rw [show (1 : ℤ_[2]) - (840 * (n : ℤ_[2]) + 585) = ((-(840 * (n : ℤ)) - 584) : ℤ_[2]) by
      push_cast; ring, mul_one, htwo]
    exact hres.trans_lt (by norm_num)
  obtain ⟨z, hz, -⟩ := liftSquare 1 (840 * (n : ℤ_[2]) + 585) hh
  exact ⟨1, 1, z, by linear_combination hz, Or.inl isUnit_one⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem caseSeven (n : ℕ) :
    ∃ a b c : ℤ_[7], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[7]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (4 : ℤ_[7])‖ = 1 := by
    rw [show 2 * (4 : ℤ_[7]) = ((8 : ℕ) : ℤ_[7]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(4 : ℤ_[7]) - (840 * (n : ℤ_[7]) + 599)‖ < 1 := by
    rw [show (4 : ℤ_[7]) - (840 * (n : ℤ_[7]) + 599) =
      ((-840 * (n : ℤ) - 595 : ℤ) : ℤ_[7]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-120 * (n : ℤ) - 85, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 4 (840 * (n : ℤ_[7]) + 599) hder hres
  have h2 : IsUnit (2 : ℤ_[7]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff (n:=2) (p:=7) |>.mpr (by decide))
  exact ⟨0, 0, 2*z, by linear_combination hz, Or.inr (Or.inr (h2.mul hunit))⟩

theorem otherPrimes (n p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ 14) :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[p]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hprime : p.Prime := Fact.out
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    rcases hprime.eq_two_or_odd with htwo | ho
    · exact (hp (htwo ▸ (by decide : 2 ∣ 14))).elim
    · exact ho
  have hnonzero (d : ℕ) (hd : d ∣ 14) : (d : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp (h.trans hd)
  have c7 : (7 : ZMod p) ≠ 0 := hnonzero 7 (by decide)
  let t : ZMod p := 840 * (n : ZMod p) + 598
  let f : (ZMod p)[X] := C 7 * X ^ 2 - C t
  let g : (ZMod p)[X] := C 7 * X ^ 2
  have hf : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_C_mul c7, degree_X_pow]; rfl
    · rw [degree_C_mul c7, degree_X_pow]
      exact degree_C_le.trans_lt (by decide)
  have hg : g.degree = 2 := by
    dsimp [g]
    rw [degree_C_mul c7, degree_X_pow]; rfl
  obtain ⟨y,z,h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hsum : 7 * y ^ 2 + 7 * z ^ 2 = t := by
    simp [f,g] at h
    linear_combination h
  let b : ℤ_[p] := y.val
  let c : ℤ_[p] := z.val
  let u := 840 * (n : ℤ_[p]) + 599 - 7 * b ^ 2 - 7 * c ^ 2
  have hmap : PadicInt.toZMod (1 - u) = 0 := by
    simp [u,b,c, map_ofNat]
    dsimp [t] at hsum
    linear_combination hsum
  have hsmall : ‖1 - u‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmap

  have hder : ‖2 * (1 : ℤ_[p])‖ = 1 := by
    rw [mul_one]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 2 from fun h => hp (h.trans (by decide))))
  obtain ⟨a, ha, haUnit⟩ := liftSquareUnit 1 u hder hsmall
  dsimp [u] at ha
  exact ⟨b, c, a, by linear_combination ha, Or.inr (Or.inr haUnit)⟩

theorem local_reps (n p : ℕ) [Fact p.Prime] :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[p]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hp : p.Prime := Fact.out
  by_cases h : p ∣ 14
  · rcases hp.dvd_mul.mp (show p ∣ 2*7 from h) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h
      subst p
      exact caseTwo n
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
      subst p
      exact caseSeven n
  · exact otherPrimes n p h

end NonaSmallPrimes

end Nona
