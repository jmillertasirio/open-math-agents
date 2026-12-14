import Tree
import Legendre

/-!
# A seed for the hexagonal and second heptagonal terms

Write 40 n + 23 = p² m. The odd square factor leaves m congruent to
7 modulo 8. In a representation of 5 m by three squares, a coordinate
is divisible by 5. Divide the other two as a Gaussian integer by a
prime over 5. Orient the three coordinates after multiplication by p.
-/

namespace Lifts.Six

def m (n : ℕ) : ℤ := 40*n+23

def Q (u : V) := u.x^2+u.y^2+5*u.z^2

structure Point (n : ℕ) (u : V) : Prop where
  norm : Q u=m n
  first : u.x%10=3
  second : u.y%10=3
  last : u.z%4=1

def Goal (n : ℕ) := ∃ u, Point n u ∧ u.z≤1 ∧ (u.x≤3 ∨ u.y≤3)

def Seed (n p : ℕ) (t : V) := Point n (t.scale p)

theorem divide {u v w : ℤ} {a : ℕ} (h : u^2+v^2+w^2=5*a)
    (hw : (w:ZMod 5)=0) : ∃ t : V, Q t=a := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  norm_num at hz
  have f := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,Int.coe_castRingHom,hw,
    show (5:ZMod 5)=0 by decide,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at f
  have test : ∀ a b : ZMod 5, a^2+b^2=0 → a+2*b=0 ∨ a-2*b=0 := by decide +kernel
  obtain ⟨t,ht,e⟩ : ∃ t : ℤ, t^2=v^2 ∧ 5 ∣ u+2*t := by
    rcases test _ _ f with h|h
    · refine ⟨v,rfl,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h
    · refine ⟨-v,neg_sq _,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [mul_neg,←sub_eq_add_neg]
      exact h
  obtain ⟨x,hx⟩ := e
  let y := t-2*x
  have ux : u=x-2*y := by dsimp [y]; omega
  have ty : t=2*x+y := by dsimp [y]; omega
  refine ⟨⟨x,y,z⟩,?_⟩
  change x^2+y^2+5*z^2=a
  rw [←ht,ty,ux,hz] at h
  linarith

theorem unscaled {a p n : ℕ} (h : p^2*a=40*n+23) : ∃ v, Q v=a := by
  have z : p^2%8=1 := by
    have r := congrArg (fun b : ℕ => b%8) h
    change (p^2*a)%8=(40*n+23)%8 at r
    rw [Nat.mul_mod,Nat.pow_mod] at r
    rw [Nat.pow_mod]
    have u : p%8=0 ∨ p%8=1 ∨ p%8=2 ∨ p%8=3 ∨ p%8=4 ∨ p%8=5 ∨ p%8=6 ∨ p%8=7 := by omega
    rcases u with u|u|u|u|u|u|u|u <;> rw [u] at r ⊢ <;> norm_num at r ⊢ <;> omega
  have l : (5*a)%8=3 := by
    have v := congrArg (fun b : ℕ => b%8) h
    change (p^2*a)%8=(40*n+23)%8 at v
    rw [Nat.mul_mod,z,one_mul,Nat.mod_mod] at v
    omega
  obtain ⟨x,y,z,e⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree (5*a) (by omega)
  have k : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=5*a := by exact_mod_cast e
  have f := congrArg (Int.castRingHom (ZMod 5)) k
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,
    show (5:ZMod 5)=0 by decide,zero_mul] at f
  have test : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 ∨ b=0 ∨ c=0 := by decide +kernel
  rcases test _ _ _ f with g|g|g
  · exact divide (u:=y) (v:=z) (w:=x) (by linarith) (by simpa using g)
  · exact divide (u:=x) (v:=z) (w:=y) (by linarith) (by simpa using g)
  · exact divide k (by simpa using g)

theorem residues {n : ℕ} {t : V} (h : Q t=m n) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%10=3 ∨ t.y%10=7) ∧ t.z%2=1 := by
  have e := h
  unfold m Q at e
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


theorem Qscale (t : V) (v : ℤ) : Q (t.scale v)=v^2*Q t := by
  simp only [Q,V.scale];ring

theorem initial {n p : ℕ} (div : p^2 ∣ 40*n+23) : ∃ v, Seed n p v := by
  obtain ⟨a,e⟩ := div
  obtain ⟨t,ht⟩ := unscaled e.symm
  have f : Q (t.scale p)=m n := by
    rw [Qscale,ht,m]
    exact_mod_cast e.symm
  obtain ⟨x,y,z⟩ := residues f
  simp only [V.scale] at x y z
  have choose (a : ℤ) (h : (a*p)%10=3 ∨ (a*p)%10=7) :
      ∃ b : ℤ, b^2=a^2 ∧ b*p%10=3 := by
    rcases h with h|h
    · exact ⟨a,rfl,h⟩
    · exact ⟨-a,neg_sq _,by rw [neg_mul];omega⟩
  obtain ⟨r,a,i⟩ := choose _ x
  obtain ⟨s,b,j⟩ := choose _ y
  obtain ⟨u,c,k⟩ : ∃ u, u^2=t.z^2 ∧ u*p%4=1 := by
    by_cases h : t.z*p%4=1
    · exact ⟨t.z,rfl,h⟩
    · exact ⟨-t.z,neg_sq _,by rw [neg_mul];omega⟩
  refine ⟨⟨r,s,u⟩,?_,i,j,k⟩
  rw [Qscale,← f,Qscale]
  simp only [Q,a,b,c]

end Lifts.Six
