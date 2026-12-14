import Joins

/-!
# First layer via a secant of a conic

For a fixed prime p give three integral forms A,B,C with
B(x)² - A(x)C(x) ≡ -2K(x) mod p. A nonzero root of -2d
forces two distinct projective parameters for which
A(x) + 2tB(x) + t²C(x) vanishes. A move at p can rule
out an entire parameter at once. We need only intersect pairs
of parameters that were not eliminated individually.
-/

namespace Oct.Shift.Lattice

def coefficients (p : ℤ) (H : M) :=
  let a := H.u
  let b := H.v
  let c := H.w
  (V.mk (b.x^2-a.x*c.x+2) (b.y^2-a.y*c.y+18) (b.z^2-a.z*c.z+140)).vanish p &&
    (V.mk (2*b.x*b.y-a.x*c.y-a.y*c.x+2)
      (2*b.x*b.z-a.x*c.z-a.z*c.x) (2*b.y*b.z-a.y*c.z-a.z*c.y)).vanish p

theorem disc {p : ℤ} {H : M} (ok : coefficients p H=true) (x : V) :
    p ∣ H.v.dot x ^ 2-H.u.dot x*H.w.dot x+2*K x := by
  simp only [coefficients,Bool.and_eq_true,vanish_iff,V.divides] at ok
  obtain ⟨⟨⟨u,r⟩,⟨v,s⟩,⟨w,t⟩⟩,⟨a,f⟩,⟨b,g⟩,⟨c,h⟩⟩ := ok
  refine ⟨u*x.x^2+v*x.y^2+w*x.z^2+a*x.x*x.y+b*x.x*x.z+c*x.y*x.z,?_⟩
  simp only [V.dot,K]
  linear_combination x.x^2*r + x.y^2*s + x.z^2*t + x.x*x.y*f + x.x*x.z*g + x.y*x.z*h

def linear (H : M) (i : ℕ) :=
  let t : ℤ := (i-1:ℕ)
  if i=0 then H.w else (H.u.add (H.v.scale (2*t))).add (H.w.scale (t^2))

theorem quadratic {F : Type*} [Field F] {a b c r : F}
    (h₂ : (2:F)≠0) (hr : r≠0) (h : b^2-a*c=r^2) :
    let f := fun i => a+2*b*i+c*i^2
    (c=0 ∧ ∃ i, f i=0) ∨ (∃ i j, i≠j ∧ f i=0 ∧ f j=0) := by
  intro f
  by_cases z : c=0
  · have hb : b≠0 := by
      intro e
      rw [e,z,mul_zero,zero_pow (by decide : 2≠0),sub_zero] at h
      exact pow_ne_zero 2 hr h.symm
    refine Or.inl ⟨z,-a/(2*b),?_⟩
    unfold f
    rw [z,zero_mul,mul_div_cancel₀ _ (mul_ne_zero h₂ hb)]
    ring
  let i := (r-b)/c
  let j := (-r-b)/c
  have ei : i*c=r-b := div_mul_cancel₀ _ z
  have ej : j*c= -r-b := div_mul_cancel₀ _ z
  refine Or.inr ⟨i,j,?_,?_,?_⟩
  · intro hij
    rw [hij] at ei
    apply mul_ne_zero h₂ hr
    linear_combination ej - ei
  · apply mul_right_cancel₀ z
    unfold f
    linear_combination (c*i+b+r)*ei - h
  · apply mul_right_cancel₀ z
    unfold f
    linear_combination (c*j+b-r)*ej - h

theorem secant {p d : ℕ} {x : V} {H : M} (b : Bad d p) (r : Ready d x)
    (ok : coefficients p H=true) :
    ∃ i j : ℕ, i≤p ∧ j≤p ∧ i≠j ∧
      (p : ℤ) ∣ (linear H i).dot x ∧ (p : ℤ) ∣ (linear H j).dot x := by
  have : Fact p.Prime := ⟨b.prime⟩
  obtain ⟨s,n,h⟩ := root_of_hit b.prime b.odd b.hit
  have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (disc ok x)
  rw [r.norm] at u
  push_cast at u h
  have e : (H.v.dot x:ZMod p)^2-(H.u.dot x:ZMod p)*(H.w.dot x:ZMod p)=s^2 := by
    linear_combination u - h
  have two : (2:ZMod p)≠0 := by
    have step := b.other
    have ne := mt (ZMod.natCast_eq_zero_iff 2 p).mp (show ¬p ∣ 2 by
      intro t; have := Nat.le_of_dvd (by decide) t;omega)
    simpa using ne
  have aff (i : ZMod p) (hi : (H.u.dot x:ZMod p)+
      2*H.v.dot x*i+H.w.dot x*i^2=0) : (p:ℤ) ∣ (linear H (i.val+1)).dot x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [linear,V.scale,V.add,V.dot]
    simp only [V.dot] at hi
    push_cast at hi
    linear_combination hi
  rcases quadratic two n e with ⟨z,i,g⟩|⟨i,j,ne,f,g⟩
  · exact ⟨0,i.val+1,by omega,i.val_lt,by omega,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp z,aff i g⟩
  refine ⟨i.val+1,j.val+1,i.val_lt,j.val_lt,?_,aff i f,aff j g⟩
  exact fun a => ne (ZMod.val_injective p (by omega))

end Oct.Shift.Lattice
