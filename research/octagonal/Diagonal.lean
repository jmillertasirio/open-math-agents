import Similarity

/-!
# An equivalent diagonal equation, with unrestricted coordinates

The original parity equation already gives an integer point on
X² + 35 Y² + 70 Z² = d. In the other direction the substitution
(X-Y,2Y,Z) gives a point of K with even middle entry. The moves at
three take care of divisibility by three, including the imprimitive
case. Treat the first axis by the independent square argument.
-/

namespace Oct.Shift

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal
  (sqParity orient residues)

def Diagonal (d : ℕ) : Prop := ∃ x y z : ℤ, x^2+35*y^2+70*z^2=d

theorem forward {d : ℕ} (h : Equation d) : Diagonal d := by
  obtain ⟨u,v,w,r,o⟩ := h
  have := sqParity u
  have := sqParity w
  have q : w%2=1 := by omega
  obtain ⟨b,i,t⟩ : ∃ b : ℤ, b^2=w^2 ∧ 4∣u-b := by
    by_cases a : 4∣u-w
    · exact ⟨w,rfl,a⟩
    exact ⟨-w,by ring,by omega⟩
  rw [←i] at r
  obtain ⟨y,hy⟩ := t
  refine ⟨3*u-5*y,y,v,?_⟩
  rw [show b=u-4*y by omega] at r
  linarith only [r]

theorem backward {d : ℕ} (h : Eligible d) (a : Diagonal d) : Equation d := by
  obtain ⟨x,y,z,q⟩ := a
  by_cases t : 2*y≠0 ∨ z≠0
  · have f := (residues h.2.choose_spec).1.units.1
    by_contra e
    have r : (x-y)^2+(x-y)*(2*y)+9*(2*y)^2+70*z^2=d := by
      linear_combination q
    have := (orient (x:=x-y) (y:=2*y) (z:=z) r (by omega) (by omega) e t).1
    omega
  push Not at t
  exact Lattice.square_case h x (by simpa [show y=0 by omega,t.2] using q)

theorem diagonal_iff {d : ℕ} (h : Eligible d) : Equation d ↔ Diagonal d :=
  ⟨forward,backward h⟩

theorem diagonal_repeated {d : ℕ} (h : Eligible d) (s : ¬Squarefree d) :
    Diagonal d := forward (Lattice.Similitude.repeated h s)

end Oct.Shift
