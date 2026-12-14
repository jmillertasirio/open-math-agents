import Directions
import FormalConjectures.OEIS.«255916»

/-!
# Generalized heptagonal, hexagonal and ordinary heptagonal terms

The signed heptagonal index is x. The hexagonal index y and second
heptagonal index z must be nonnegative. Swapping the two coefficients
of 1 gives a choice of which heptagonal index to restrict.
-/

namespace Coupled

def PrimitiveIndices (x : ℤ) (y z : ℕ) : Prop :=
  ∀ d : ℤ, d ∣ 10*x-3 → d ∣ 4*(y:ℤ)-1 → d ∣ 10*(z:ℤ)-3 → d ∣ 1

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

theorem six {c : ℤ} (h : c%4=1) (l : c≤1) :
    ∃ t : ℕ, 8*(Nat.polygonalNumber 6 t:ℤ)+1=c^2 ∧ 1-4*(t:ℤ)=c := by
  let t := ((1-c)/4).toNat
  have e : 1-4*(t:ℤ)=c := by dsimp [t]; omega
  have f : (1-4*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 6 t
  norm_num at g
  linear_combination 4*g+f

theorem seven {a : ℤ} (h : a%10=3) :
    ∃ t : ℤ, 40*(Nat.generalizedPolygonalNumber 7 t:ℤ)+9=a^2 ∧ 3-10*t=a := by
  let t := (3-a)/10
  have e : 3-10*t=a := by dsimp [t]; omega
  have sq : (3-10*t)^2=a^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have pos : 0≤5*t^2-3*t := by nlinarith [Int.le_self_sq t]
  have ev : 2 ∣ 5*t^2-3*t := by
    have g : 2 ∣ t*(t+1) := by
      rcases (by omega : 2 ∣ t ∨ 2 ∣ t+1) with u|u
      · exact dvd_mul_of_dvd_left u _
      · exact dvd_mul_of_dvd_right u _
    rw [show 5*t^2-3*t=5*(t*(t+1))-2*(4*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_right _ _)
  have r : 2*(Nat.generalizedPolygonalNumber 7 t:ℤ)=5*t^2-3*t := by
    change 2*((((5:ℤ)*t^2-3*t)/2).toNat:ℤ)=_
    rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' ev]
  linear_combination 20*r + sq


theorem other {b : ℤ} (h : b%10=3) (l : b≤3) :
    ∃ t : ℕ, 40*(Nat.polygonalNumber 7 t:ℤ)+9=b^2 ∧ 3-10*(t:ℤ)=b := by
  let t := ((3-b)/10).toNat
  have e : 3-10*(t:ℤ)=b := by dsimp [t]; omega
  have f : (3-10*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 7 t
  norm_num at g
  linear_combination 20*g+f

theorem at_point {n : ℕ} (g : Goal n) :
    ∃ (x : ℤ) (y z : ℕ), Nat.generalizedPolygonalNumber 7 x +
      Nat.polygonalNumber 6 y + Nat.polygonalNumber 7 z = n ∧ PrimitiveIndices x y z := by
  obtain ⟨t,p,lt,h⟩ := g
  obtain ⟨t,p,lt,h⟩ : ∃ s, Point n s ∧ s.z≤1 ∧ s.y≤3 := by
    rcases h with h|h
    · exact ⟨swap t,p.swap,lt,h⟩
    · exact ⟨t,p,lt,h⟩
  obtain ⟨x,hx,ex⟩ := seven p.first
  obtain ⟨y,hy,ey⟩ := six p.last lt
  obtain ⟨z,hz,ez⟩ := other p.second h
  have e := p.norm
  rw [Qeq,m] at e
  refine ⟨x,y,z,by omega,?_⟩
  intro d a b c
  apply p.prim d
  · rw [← ex, ← neg_sub]
    exact dvd_neg.mpr a
  · rw [← ez, ← neg_sub]
    exact dvd_neg.mpr c
  · rw [← ey, ← neg_sub]
    exact dvd_neg.mpr b

theorem polynomial_at {n : ℕ} (h : Goal n) :
    ∃ (x : ℤ) (y z : ℕ), (5*x^2-3*x)/2 + (y:ℤ)*(2*(y:ℤ)-1) +
      (5*(z:ℤ)^2-3*z)/2 = (n:ℤ) ∧ PrimitiveIndices x y z := by
  obtain ⟨x,y,z,e,p⟩ := at_point h
  refine ⟨x,y,z,?_,p⟩
  have a : (Nat.generalizedPolygonalNumber 7 x:ℤ) = (5*x^2-3*x)/2 := by
    change ((((5:ℤ)*x^2-3*x)/2).toNat : ℤ) = _
    have := show 0 ≤ 5*x^2-3*x by nlinarith [Int.le_self_sq x]
    rw [Int.toNat_of_nonneg (by omega)]
  have b : (Nat.polygonalNumber 6 y:ℤ) = (y:ℤ)*(2*(y:ℤ)-1) := by
    have l := cast_twice 6 y
    norm_num at l
    linarith
  have c : 2*(Nat.polygonalNumber 7 z:ℤ) = 5*(z:ℤ)^2-3*z := by
    have l := cast_twice 7 z
    norm_num at l
    linear_combination l
  omega

theorem sun_at {n : ℕ} (h : Goal n) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨x,y,z,e,_⟩ := at_point h
  exact ⟨x,y,z,e⟩

end Coupled
