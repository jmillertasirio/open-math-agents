import Parity

/-!
# Square roots and residues

For a primitive odd representation, the three required residues can be
chosen by changing signs. The two inequalities needed for ordinary
indices are separate from this step.
-/

namespace Nona

theorem roots {n : ℕ} {t : V} (p : Rep n t) (hx : t.x%2=1) (hy : t.y%2=1)
    (hz : t.z%2=1) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%6=1 ∨ t.y%6=5) ∧ (t.z%14=5 ∨ t.z%14=9) := by
  have e : 21*t.x^2+35*t.y^2+15*t.z^2=840*(n:ℤ)+599 := (eval_target t).trans p.norm
  refine ⟨?_,?_,?_⟩
  · have r : t.x^2%5=4 := by omega
    rw [sq,Int.mul_emod] at r
    have hl : 0 ≤ t.x%5 := by omega
    have hu : t.x%5 < 5 := by omega
    interval_cases h : (t.x%5) <;> omega
  · have r : t.y^2%3=1 := by omega
    rw [sq,Int.mul_emod] at r
    have hl : 0 ≤ t.y%3 := by omega
    have hu : t.y%3 < 3 := by omega
    interval_cases h : (t.y%3) <;> omega
  · have r : t.z^2%7=4 := by omega
    rw [sq,Int.mul_emod] at r
    have hl : 0 ≤ t.z%7 := by omega
    have hu : t.z%7 < 7 := by omega
    interval_cases h : (t.z%7) <;> omega

structure Point (n : ℕ) (t : V) : Prop extends Rep n t where
  odd : t.x%2=1
  mid : t.y%6=1
  last : t.z%14=5

theorem oriented (n : ℕ) : ∃ t, Point n t := by
  obtain ⟨t,p,a,b,c⟩ := odd_rep n
  obtain ⟨_,m,l⟩ := roots p a b c
  obtain ⟨y,sy,ey⟩ : ∃ y : ℤ, Signed y t.y ∧ y%6=1 := by
    rcases m with h|h
    · exact ⟨t.y, Or.inl rfl, h⟩
    · exact ⟨-t.y, Or.inr rfl, by omega⟩
  obtain ⟨z,sz,ez⟩ : ∃ z : ℤ, Signed z t.z ∧ z%14=5 := by
    rcases l with h|h
    · exact ⟨t.z, Or.inl rfl, h⟩
    · exact ⟨-t.z, Or.inr rfl, by omega⟩
  exact ⟨⟨t.x,y,z⟩,p.change (Or.inl rfl) sy sz,a,ey,ez⟩

theorem flip {t : V} {n : ℕ} (p : Point n t) : Point n ⟨-t.x,t.y,t.z⟩ :=
  ⟨p.toRep.change (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
   by change -t.x%2=1; have := p.odd; omega,p.mid,p.last⟩

def Shifted (x y z : ℤ) := Indep ⟨10*x-3,6*y-1,14*z-5⟩

theorem indices {t : V} {n : ℕ} (p : Point n t) (h : t.x%10=3) :
    ∃ x y z : ℤ, (5*x^2-3*x)/2+(3*y^2-y)/2+(7*z^2-5*z)/2=n ∧
      Shifted x y z ∧ t.y=1-6*y ∧ t.z=5-14*z := by
  let x := (3-t.x)/10
  let y := (1-t.y)/6
  let z := (5-t.z)/14
  have a : t.x=3-10*x := by dsimp [x]; omega
  have b : t.y=1-6*y := by have := p.mid; dsimp [y]; omega
  have c : t.z=5-14*z := by have := p.last; dsimp [z]; omega
  have e : 21*t.x^2+35*t.y^2+15*t.z^2=840*(n:ℤ)+599 := (eval_target t).trans p.norm
  rw [a,b,c] at e
  have f : 5*x^2-3*x+(3*y^2-y)+(7*z^2-5*z)=2*(n:ℤ) := by linarith
  have small (u : ℤ) : u^2%2=u%2 := by have := square_four u; omega
  have := small x
  have := small y
  have := small z
  refine ⟨x,y,z,by omega,?_,b,c⟩
  intro d hx hy hz
  apply p.prim d
  · rw [a,←neg_sub]
    exact dvd_neg.mpr hx
  · rw [b,←neg_sub]
    exact dvd_neg.mpr hy
  · rw [c,←neg_sub]
    exact dvd_neg.mpr hz

theorem at_point {t : V} {n : ℕ} (p : Point n t) :
    ∃ x y z : ℤ, (5*x^2-3*x)/2+(3*y^2-y)/2+(7*z^2-5*z)/2=n ∧
      Shifted x y z ∧ t.y=1-6*y ∧ t.z=5-14*z := by
  have := p.mid
  have := p.last
  rcases (roots p.toRep p.odd (by omega) (by omega)).1 with a|a
  · exact indices p a
  · exact indices (t:=⟨-t.x,t.y,t.z⟩) (flip p) (by change -t.x%10=3; omega)

theorem generalized (n : ℕ) :
    ∃ x y z : ℤ, (5*x^2-3*x)/2+(3*y^2-y)/2+(7*z^2-5*z)/2=n ∧ Shifted x y z := by
  obtain ⟨t,pt⟩ := oriented n
  obtain ⟨x,y,z,e,g,_⟩ := at_point pt
  exact ⟨x,y,z,e,g⟩

end Nona
