import Sphere

/-!
# A primitive odd representation by x² + y² + 5z²

Take a primitive representation of 5(40n+23) as three squares. Exactly
one of the three entries is 0 modulo 5. Divide that coordinate by 5
and divide the Gaussian integer corresponding to the other two by a
prime above 5.
-/

namespace TwiceSeven

def Q (u : V) := u.x^2 + u.y^2 + 5*u.z^2

structure Rep (n : ℕ) (t : V) : Prop where
  eq : Q t = 40*(n:ℤ)+23
  prim : Primitive t

theorem divide {u v w : ℤ} {n : ℕ} (prim : Primitive ⟨u,v,w⟩)
    (h : u^2+v^2+w^2=200*(n:ℤ)+115) (hw : (w:ZMod 5)=0) :
    ∃ t, Rep n t := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  norm_num at hz
  have f := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,hw,
    show (200:ZMod 5)=0 by decide,show (115:ZMod 5)=0 by decide,
    zero_mul,add_zero,zero_pow (by decide : 2≠0)] at f
  have test : ∀ a b : ZMod 5, a^2+b^2=0 → a+2*b=0 ∨ a-2*b=0 := by decide +kernel
  obtain ⟨r,er⟩ := prim
  change r.x*u+r.y*v+r.z*w=1 at er
  obtain ⟨t,s,ht,e,hts⟩ : ∃ t s : ℤ,
      t^2=v^2 ∧ 5 ∣ u+2*t ∧ s*t=r.y*v := by
    rcases test _ _ f with h|h
    · refine ⟨v,r.y,rfl,?_,rfl⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h
    · refine ⟨-v,-r.y,neg_sq _,?_,by ring⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [mul_neg,←sub_eq_add_neg]
      exact h
  obtain ⟨x,hx⟩ := e
  let y := t-2*x
  have ux : u=x-2*y := by dsimp [y]; omega
  have ty : t=2*x+y := by dsimp [y]; omega
  refine ⟨⟨x,y,z⟩,?_,⟨⟨r.x+2*s,s-2*r.x,5*r.z⟩,?_⟩⟩
  · change x^2+y^2+5*z^2=40*(n:ℤ)+23
    rw [←ht,ty,ux,hz] at h
    linarith
  · change (r.x+2*s)*x+(s-2*r.x)*y+5*r.z*z=1
    rw [←hts,ty,ux,hz] at er
    linear_combination er

theorem representation (n : ℕ) : ∃ t, Rep n t := by
  obtain ⟨t,p,e⟩ := primitive_sphere n
  rw [sqs] at e
  have f := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (200:ZMod 5)=0 by decide,show (115:ZMod 5)=0 by decide,zero_mul,zero_add] at f
  have test : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 ∨ b=0 ∨ c=0 := by decide +kernel
  rcases test _ _ _ f with h|h|h
  · apply divide (u:=t.y) (v:=t.z) (w:=t.x) _ (by linarith) h
    obtain ⟨r,er⟩ := p
    refine ⟨⟨r.y,r.z,r.x⟩,?_⟩
    simp only [V.dot] at er ⊢
    linarith
  · apply divide (u:=t.x) (v:=t.z) (w:=t.y) _ (by linarith) h
    obtain ⟨r,er⟩ := p
    refine ⟨⟨r.x,r.z,r.y⟩,?_⟩
    simp only [V.dot] at er ⊢
    linarith
  · exact divide (u:=t.x) (v:=t.y) (w:=t.z) p e h

theorem Rep.residues {n : ℕ} {t : V} (h : Rep n t) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%10=3 ∨ t.y%10=7) ∧ t.z%2=1 := by
  have e := h.eq
  unfold Q at e
  have f := congrArg (Int.castRingHom (ZMod 8)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 8)=0 by decide,zero_mul,zero_add] at f
  have g := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at g
  have t8 : ∀ a b c : ZMod 8, a^2+b^2+5*c^2=23 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide +kernel
  have t5 : ∀ a b : ZMod 5, a^2+b^2=23 →
      (a.val=2 ∨ a.val=3) ∧ (b.val=2 ∨ b.val=3) := by decide +kernel
  obtain ⟨ax,ay,az⟩ := t8 _ _ _ f
  obtain ⟨bx,by'⟩ := t5 _ _ g
  have := ZMod.val_intCast t.x (n:=8)
  have := ZMod.val_intCast t.y (n:=8)
  have := ZMod.val_intCast t.z (n:=8)
  have := ZMod.val_intCast t.x (n:=5)
  have := ZMod.val_intCast t.y (n:=5)
  omega

end TwiceSeven
