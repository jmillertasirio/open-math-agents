import SevenFiveSix
import FormalConjectures.OEIS.«255916»

/-! The (5,6) row in Sun's first list, with the original definitions. -/

namespace HexMix

theorem primitive_756 (n : ℕ) :
    ∃ (x : ℤ) (y z : ℕ), Nat.generalizedPolygonalNumber 7 x +
      Nat.polygonalNumber 5 y + Nat.polygonalNumber 6 z = n ∧
      PrimitiveIndices x y z :=
  primitive n

theorem sun_756 (n : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 5 6 := by
  obtain ⟨x,y,z,h,_⟩ := primitive_756 n
  exact ⟨x,y,z,h⟩

end HexMix
