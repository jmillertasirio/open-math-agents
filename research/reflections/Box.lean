import Digits
import Cones

/-!
# The middle point is unique in its box

The zero residue at three is always smallest in absolute value.
The other coordinates have prescribed signs. This allows N up to
three times the square of the odd modulus.
-/

namespace TriCount

variable {N e : ℕ} {t u : V} {q : ℤ}

theorem size_coord (a : Point N t) (g : Cone e t) (pos : 0<q) (w : (N:ℤ)<3*q^2) :
    |t.x|<2*q ∧ |t.y|<2*q ∧ |t.z|<q := by
  have h := a.norm
  unfold Q at h
  have r : t.z^2<t.x^2 := sq_lt_sq.mpr (ordered g).1
  have s : t.z^2<t.y^2 := sq_lt_sq.mpr (ordered g).2
  refine ⟨?_,?_,?_⟩
  · rw [←abs_of_pos (show 0<2*q by omega),←sq_lt_sq]
    nlinarith [sq_nonneg t.y,sq_nonneg t.z]
  · rw [←abs_of_pos (show 0<2*q by omega),←sq_lt_sq]
    nlinarith [sq_nonneg t.x,sq_nonneg t.z]
  rw [←abs_of_pos pos,←sq_lt_sq]
  nlinarith

theorem pin {x y : ℤ} (pos : 0<q) (odd : q%2=1) (m : q∣x-y)
    (a : x%2=y%2) (l : -(2*q)<x-y) (r : x-y<2*q) : x=y := by
  obtain ⟨z,e⟩ := m
  have b : z%2=0 := by
    have w := Int.mul_emod q z 2
    rw [odd] at w
    omega
  have h : -2<z := by nlinarith
  have k : z<2 := by nlinarith
  rw [show z=0 by omega,mul_zero] at e
  omega

theorem unique (a : Point N t) (b : Point N u) (at₁ : Mark e t) (at₂ : Mark e u)
    (g : Cone e t) (f : Cone e u) (pos : 0<q) (odd : q%2=1) (w : (N:ℤ)<3*q^2)
    (r : Near q t u) : t=u := by
  obtain ⟨x,y,z⟩ := size_coord a g pos w
  obtain ⟨i,j,k⟩ := size_coord b f pos w
  simp only [abs_lt] at x y z i j k
  have p : t.x%2=u.x%2 ∧ t.y%2=u.y%2 ∧ t.z%2=u.z%2 := by
    unfold Mark at at₁ at₂
    split_ifs at at₁ at₂ <;> omega
  apply V.ext
  · apply pin pos odd r.1 p.1 <;> unfold Cone at f g <;> split_ifs at f g <;> omega
  · apply pin pos odd r.2.1 p.2.1 <;> unfold Cone at f g <;> split_ifs at f g <;> omega
  exact pin pos odd r.2.2 p.2.2 (by omega) (by omega)

end TriCount
