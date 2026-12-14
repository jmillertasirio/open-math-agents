import RMotion
import Project

/-! Two independent projections with an additional direction at the ramified prime. -/

namespace Coupled.Ram

structure PathStep where
  j : Move
  l : Factor
  r : Factor

def allowed (R : Book) (bits : ℕ) (target c : Cell) : Bool :=
  bits.testBit (index R c) || decide (target=c)

def check (F : Grid) (bits : ℕ) (c target : Cell) (p : PathStep) : Bool :=
  legal F c p.j &&
  project F.L p.j.A c.i p.j.e p.l fun i =>
    project F.R p.j.A c.j p.j.f p.r fun j =>
      allowed F.R bits target ⟨i,j,p.j.k⟩

theorem checked {n bits : ℕ} {F : Grid} {c target : Cell} {p : PathStep} {t : V}
    (data : Data n F) (v : Valid n F bits) (pt : Point n t) (s : Holds F c t)
    (ok : check F bits c target p = true) :
    ∃ y : V, Point n y ∧ p.j.A.ev t=y.scale p.j.d ∧ Inside F target ∧ Holds F target y := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨pos,hk,d,f,h,y,py,eq,z,u⟩ := transport data pt s ok.1
  have step := ok.1
  simp only [legal,Bool.and_eq_true,vanish_iff] at step
  have div := h.trans data.once.1
  have cp := (data.cop.of_isCoprime_of_dvd_right f).symm.mul_left
    (((data.left.cop data.a).of_isCoprime_of_dvd_right div).symm)
  have cq := (data.cop.of_isCoprime_of_dvd_left d).mul_left
    (((data.right.cop data.b).of_isCoprime_of_dvd_right div).symm)
  have nz : 0<p.j.e ∧ 0<p.j.f := by
    unfold Move.d at pos
    constructor
    · by_contra! h
      rw [show p.j.e=0 by omega] at pos
      simp at pos
    · by_contra! h
      rw [show p.j.f=0 by omega] at pos
      simp at pos
  have eq1 : p.j.A.ev t=y.scale ((p.j.e:ℤ)*(p.j.f*p.j.h)) := by
    rw [← mul_assoc]; exact eq
  obtain ⟨i,a,b,k⟩ := projected nz.1 d cp step.1.1.1.2 s.l eq1 ok.2
  have eq2 : p.j.A.ev t=y.scale ((p.j.f:ℤ)*(p.j.e*p.j.h)) := by
    rw [← mul_assoc,mul_comm (p.j.f:ℤ)];exact eq
  obtain ⟨j,g,l,w⟩ := projected nz.2 f cq step.1.1.2 s.r eq2 k
  have ins : Inside F ⟨i,j,p.j.k⟩ := ⟨a,g,hk⟩
  have holds : Holds F ⟨i,j,p.j.k⟩ y := ⟨b,l,z,u⟩
  simp only [allowed,Bool.or_eq_true,decide_eq_true_eq] at w
  rcases w with w|eqt
  · exact (v _ ins w y py holds).elim
  · rw [eqt]
    exact ⟨y,py,eq,ins,holds⟩

end Coupled.Ram
