import Classify
import Auxiliary
import Local

/-!
Part of the primitive representation proof for 840n+599.
Adapted from my research/ordinary/Seed.lean and the A287616 proofs
listed there, under Apache-2.0. See README.md for credits.
-/

namespace Nona

open Matrix

private theorem diagonal_progression_value {K : Type*} [CommRing K] (a b c : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ
      (NonaGenusTransport.baseGram.map (Int.castRingHom K) *ᵥ ![a, b, c]) =
      7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 := by
  simp [NonaGenusTransport.baseGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

def Primitive (x y z : ℤ) := Int.gcd x (Int.gcd y z) = 1

theorem twoForms (n : ℕ) :
    (∃ a b c : ℤ, 7*a^2+7*b^2+c^2=840*(n : ℤ)+599 ∧ Primitive a b c) ∨
    (∃ x y z : ℤ, 2*x^2-2*x*y+4*y^2+7*z^2=840*(n : ℤ)+599 ∧ Primitive x y z) := by
  let Q := NonaGenusTransport.baseGram
  let m := 840 * (n : ℤ) + 599
  have hQ : Q.IsSymm := by
    change Qᵀ = Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : m ≠ 0 := by dsimp [m]; positivity
  obtain ⟨a, b, c, hr⟩ := NonaRationalPrimes.rational n
  have hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ) := by
    refine ⟨![a, b, c], (diagonal_progression_value a b c).trans ?_⟩
    simpa [m] using hr
  have hp (p : ℕ) [Fact p.Prime] : ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i) := by
    have h := NonaSmallPrimes.local_reps n p
    obtain ⟨d, e, f, hd, hu⟩ := h
    refine ⟨![d, e, f], (diagonal_progression_value d e f).trans ?_, ?_⟩
    · simpa [m] using hd
    · rcases hu with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  obtain ⟨M, v, hs, hre, hloc, hv, hprim⟩ :=
    PrimitiveGenusAssembly.integral_genus_from_rational_and_primitive_local Q hQ m hm hrat hp
  have hgen : NonaGenusTransport.InGenus M := ⟨hs, hre, hloc⟩
  have hdet := NonaGenusTransport.genus_det hgen
  rcases NonaClassifyGenus.classify M hs hdet hre hloc with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_, _, _, (hT v).symm.trans hv, NonaGenusTransport.primitive_mulVec T v hprim⟩
  · exact Or.inr ⟨_, _, _, (hT v).symm.trans hv, NonaGenusTransport.primitive_mulVec T v hprim⟩

end Nona
