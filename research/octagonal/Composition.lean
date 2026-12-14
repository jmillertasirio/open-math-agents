import Regular

/-!
# Composing the two factors

Let p be the prime having an odd half representation and q the
integral one. The mixed shapes are impossible modulo 5. The two
products with a conjugate at q give the required binary points.
-/

namespace Oct.Shift.Pairing

variable {p q : ℕ} {x y u v : ℤ}

theorem orientation (h : x%2=1) (g : y%2=1) :
    ∃ w : ℤ, w^2=x^2 ∧ w%4=y%4 := by
  by_cases e : x%4=y%4
  · exact ⟨x,rfl,e⟩
  exact ⟨-x,by ring,by omega⟩

theorem congruent (o : y%2=1) (a : x%4=y%4) (g : (u+v)%2=1) :
    (x*v+y*u)%2=1 ∧ (y*u-x*v)%2=1 ∧
    (x*u-35*y*v)%4=(x*v+y*u)%4 ∧ (x*u+35*y*v)%4=(y*u-x*v)%4 ∧
    (5*x*u-7*y*v)%4=(x*v+y*u)%4 ∧ (5*x*u+7*y*v)%4=(y*u-x*v)%4 := by
  have r : x*u%4=y*u%4 := by rw [Int.mul_emod x,Int.mul_emod y,a]
  have s : x*v%4=y*v%4 := by rw [Int.mul_emod x,Int.mul_emod y,a]
  have t : (y*v+y*u)%2=1 := by rw [←mul_add,add_comm v,Int.mul_emod,o,g];decide
  rw [mul_assoc 35,mul_assoc 5,mul_assoc 7]
  omega

theorem opposite (b : Bad (p*q)) (e : (q:ℤ)=u^2+35*v^2 ∨ (q:ℤ)=5*u^2+7*v^2) :
    (u+v)%2=1 := by
  have f := Products.odd_divisor b.eligible (dvd_mul_left q p)
  have z : ∀ w : ℤ, w^2%2=w%2 := by
    intro w
    rw [sq,Int.mul_emod]
    rcases (show w%2=0 ∨ w%2=1 by omega) with t|t <;> rw [t] <;> decide
  have a := z u
  have c := z v
  omega

theorem radical {m : ℕ} {t : V} (h : Eligible m) (a : End m t)
    (hp : p.Prime) (d : p∣m) (w : ¬p^2∣m) : ∃ r : ZMod p, r^2= -35 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e := (regular h a hp d w).2
  refine ⟨(t.x:ZMod p)/t.y,?_⟩
  have f : (t.x:ZMod p)^2+35*t.y^2=0 := by
    have j := congrArg (Int.castRingHom (ZMod p)) a.eqn
    simpa [(ZMod.natCast_eq_zero_iff _ _).mpr d] using j
  field_simp
  linear_combination f

theorem principal (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (e : 4*(p:ℤ)=x^2+35*y^2) (l : x%2=1) (o : y%2=1)
    (f : (q:ℤ)=u^2+35*v^2) : Both p q q (2*p) := by
  obtain ⟨x',h,a⟩ := orientation l o
  rw [←h] at e
  have g := opposite b (Or.inl f)
  obtain ⟨j,k,c,d,_⟩ := congruent o a g
  let t : V := ⟨x'*u-35*y*v,x'*v+y*u,0⟩
  let r : V := ⟨x'*u+35*y*v,y*u-x'*v,0⟩
  have w : (x'^2+35*y^2)*(u^2+35*v^2)=4*((p*q:ℕ):ℤ) := by rw [←e,←f,Nat.cast_mul,mul_assoc]
  push_cast at w
  have A : End (p*q) t := ⟨⟨by unfold norm;dsimp [t];linear_combination w,j,c⟩,rfl⟩
  have B : End (p*q) r := ⟨⟨by unfold norm;dsimp [r];linear_combination w,k,d⟩,rfl⟩
  have r₅ : r.x%5=t.x%5 := by dsimp [r,t];rw [mul_assoc 35];omega
  have z : weight t r=1 := by
    apply if_pos
    dsimp [r,t]
    rw [mul_assoc 35]
    omega
  have m : t.x*r.x=x'^2*q-4*p*35*v^2 := by
    dsimp [t,r]
    rw [e,f]
    ring
  apply necessary b hp hq n A B r₅
  · exact ⟨-8*u*v,by unfold det;dsimp [t,r];linear_combination 2*u*v*e⟩
  · exact ⟨2*x'*y,by unfold sum;dsimp [t,r];linear_combination -2*x'*y*f⟩
  · refine ⟨x',?_⟩
    rw [z,one_mul,m]
    push_cast
    rw [ZMod.natCast_self]
    ring
  obtain ⟨j,g⟩ := radical b.eligible A hq (dvd_mul_left _ _)
    (by rw [mul_comm];exact distinct_exp hq hp n.symm)
  refine ⟨2*v*j,?_⟩
  rw [z,mul_assoc (2*1) t.x,m]
  push_cast
  rw [ZMod.natCast_self]
  linear_combination -8*p*v^2*g

theorem secondary (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (e : 4*(p:ℤ)=5*x^2+7*y^2) (l : x%2=1) (o : y%2=1)
    (f : (q:ℤ)=5*u^2+7*v^2) : Both p q (6*q) (3*p) := by
  obtain ⟨x',h,a⟩ := orientation l o
  rw [←h] at e
  have g := opposite b (Or.inr f)
  obtain ⟨j,k,_,_,c,d⟩ := congruent o a g
  let t : V := ⟨5*x'*u-7*y*v,x'*v+y*u,0⟩
  let r : V := ⟨-(5*x'*u+7*y*v),-(y*u-x'*v),0⟩
  have w : (5*x'^2+7*y^2)*(5*u^2+7*v^2)=4*((p*q:ℕ):ℤ) := by rw [←e,←f,Nat.cast_mul,mul_assoc]
  push_cast at w
  have A : End (p*q) t := ⟨⟨by unfold norm;dsimp [t];linear_combination w,j,c⟩,rfl⟩
  have B : End (p*q) r := ⟨⟨by unfold norm;dsimp [r];linear_combination w,
    by dsimp [r];omega,by dsimp [r];omega⟩,rfl⟩
  have r₅ : r.x%5=t.x%5 := by dsimp [r,t];rw [mul_assoc 5];omega
  have z : weight t r=42 := by
    apply if_neg
    have l := minus b (point b A)
    dsimp [r,t] at *
    rw [mul_assoc 7] at *
    omega
  have m : t.x*r.x= -(5*x'^2*q)+4*p*7*v^2 := by
    dsimp [t,r]
    rw [e,f]
    ring
  apply necessary b hp hq n A B r₅
  · exact ⟨8*u*v,by unfold det;dsimp [t,r];linear_combination -2*u*v*e⟩
  · exact ⟨-2*x'*y,by unfold sum;dsimp [t,r];linear_combination 2*x'*y*f⟩
  · obtain ⟨j,g⟩ := radical b.eligible A hp (dvd_mul_right _ _) (distinct_exp hp hq n)
    refine ⟨x'*j,?_⟩
    rw [z,mul_assoc 42 t.x,m]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -6*q*x'^2*g
  refine ⟨28*v,?_⟩
  rw [z,mul_assoc (2*42) t.x,m]
  push_cast
  rw [ZMod.natCast_self]
  ring

end Oct.Shift.Pairing
