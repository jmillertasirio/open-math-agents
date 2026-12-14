import Seed
import Translate
import Tables

/-!
# A generalized heptagonal number, a pentagonal number and a hexagonal number

The shifted coordinates of the representation can be required to have
no common prime divisor. Zero is included. The first index can be negative.
-/

namespace HexMix

theorem primitive (n : ℕ) :
    ∃ (x : ℤ) (y z : ℕ), generalized 7 x + ordinary 5 y + ordinary 6 z = n ∧
      PrimitiveIndices x y z :=
  assemble (SevenMix.FortySeven.Parity.odd_seed n) Signs.certified

theorem polynomial (n : ℕ) :
    ∃ (x : ℤ) (y z : ℕ), (5*x^2-3*x)/2 + (y:ℤ)*(3*y-1)/2 + z*(2*(z:ℤ)-1) = (n:ℤ) ∧
      PrimitiveIndices x y z := by
  obtain ⟨x,y,z,h,p⟩ := primitive n
  refine ⟨x,y,z,?_,p⟩
  have e : (generalized 7 x:ℤ) = (5*x^2-3*x)/2 := by
    change ((((5:ℤ)*x^2-3*x)/2).toNat : ℤ) = _
    have e : 0 ≤ 5*x^2-3*x := by nlinarith [Int.le_self_sq x]
    rw [Int.toNat_of_nonneg (by omega)]
  have f : (y:ℤ)*(3*y-1) = 2*(ordinary 5 y:ℤ) := by
    have g := cast_twice 5 y
    norm_num at g
    linear_combination -g
  have r : (z:ℤ)*(2*(z:ℤ)-1) = (ordinary 6 z:ℤ) := by
    have g := cast_twice 6 z
    norm_num at g
    linarith
  omega

end HexMix
