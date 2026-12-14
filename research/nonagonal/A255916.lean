import Roots
import FormalConjectures.OEIS.«255916»

/-!
# The sign condition and the original polygonal numbers

The extra hypothesis `SignCondition` is handled by the separate integer
calculation. All results in this module are implications.
-/

namespace Nona

def SignCondition (n : ℕ) : Prop :=
  ∀ t, Point n t → ∃ u, Point n u ∧ u.y≤1 ∧ u.z≤5

theorem polynomial {n : ℕ} (h : SignCondition n) :
    ∃ (x : ℤ) (y z : ℕ), (5*x^2-3*x)/2+(3*(y:ℤ)^2-y)/2+(7*(z:ℤ)^2-5*z)/2=n ∧
      Shifted x y z := by
  obtain ⟨t,pt⟩ := oriented n
  obtain ⟨u,pu,hy,hz⟩ := h t pt
  obtain ⟨x,y,z,e,p,r,s⟩ := at_point pu
  refine ⟨x,y.toNat,z.toNat,?_⟩
  rw [Int.toNat_of_nonneg (show 0≤y by omega),Int.toNat_of_nonneg (show 0≤z by omega)]
  exact ⟨e,p⟩

-- Adapted from @zipzagster's doubled polynomial identity in
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem twice (k y : ℕ) :
    2 * Nat.polygonalNumber k y = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_twice (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (twice k y)
  cases y with
  | zero => simp [Nat.polygonalNumber]
  | succ b => push_cast at h ⊢; simpa using h

theorem primitive_759 {n : ℕ} (h : SignCondition n) :
    ∃ (x : ℤ) (y z : ℕ), Nat.generalizedPolygonalNumber 7 x +
      Nat.polygonalNumber 5 y + Nat.polygonalNumber 9 z = n ∧ Shifted x y z := by
  obtain ⟨x,y,z,e,p⟩ := polynomial h
  refine ⟨x,y,z,?_,p⟩
  have a : (Nat.generalizedPolygonalNumber 7 x:ℤ) = (5*x^2-3*x)/2 := by
    change ((((5:ℤ)*x^2-3*x)/2).toNat : ℤ) = _
    have := show 0 ≤ 5*x^2-3*x by nlinarith [Int.le_self_sq x]
    rw [Int.toNat_of_nonneg (by omega)]
  have b : 2*(Nat.polygonalNumber 5 y:ℤ) = 3*(y:ℤ)^2-y := by
    have l := cast_twice 5 y
    norm_num at l
    linear_combination l
  have c : 2*(Nat.polygonalNumber 9 z:ℤ) = 7*(z:ℤ)^2-5*z := by
    have l := cast_twice 9 z
    norm_num at l
    linear_combination l
  omega

theorem sun_759 {n : ℕ} (h : SignCondition n) : OeisA255916.IsSumOfGmPjPk 7 n 5 9 := by
  obtain ⟨x,y,z,e,_⟩ := primitive_759 h
  exact ⟨x,y,z,e⟩

end Nona
