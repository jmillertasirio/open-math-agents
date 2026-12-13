import Ordinary
import FormalConjectures.OEIS.«255916»

/-! Two mixed universality results using the formal-conjectures definitions. -/

namespace Ordinary

open OeisA255916

theorem ordinary (n : ℕ) :
    ∃ x y z : ℕ, Nat.polygonalNumber 3 x + Nat.polygonalNumber 5 y +
      Nat.polygonalNumber 7 z = n ∧ PrimitiveIndices x y z :=
  primitive n

theorem on_nat (m i : ℕ) (hm : 3 ≤ m) :
    Nat.generalizedPolygonalNumber m i = Nat.polygonalNumber m i := by
  have e := cast_two_mul_polygonal m i
  change 2*(Nat.polygonalNumber m i:ℤ) = _ at e
  rw [Int.ofNat_sub (by omega : 2 ≤ m)] at e
  have h : ((m:ℤ)-2)*i^2-((m:ℤ)-4)*i=2*(Nat.polygonalNumber m i:ℤ) := by
    push_cast at e
    linear_combination -e
  unfold Nat.generalizedPolygonalNumber
  rw [if_pos hm,h,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0),Int.toNat_natCast]

theorem generalized_seven (n : ℕ) : IsSumOfGmPjPk 7 n 3 5 := by
  obtain ⟨x,y,z,h,_⟩ := ordinary n
  refine ⟨z,x,y,?_⟩
  rw [on_nat _ _ (by decide)]
  omega

theorem generalized_five (n : ℕ) : IsSumOfGmPjPk 5 n 3 7 := by
  obtain ⟨x,y,z,h,_⟩ := ordinary n
  refine ⟨y,x,z,?_⟩
  rw [on_nat _ _ (by decide)]
  omega

end Ordinary
