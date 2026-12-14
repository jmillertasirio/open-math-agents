import Digits

/-!
# A sieve on the second coordinate

For each binary point, consider every norm divisor u²+2v² of its
second coordinate. After excluding multiples of 3, the second
coefficient v must always be a multiple of 9. To see this, apply
the two-digit test to the original point and to two rotations.
-/

namespace Oct.Shift.Pairing

variable {m : ℕ} {t : V} {d a c u v w : ℤ}

def Pass (x r : ℤ) : Prop := (r%3=0 ∨ x%3=r%3) ∧ ¬9∣x-r

theorem digit_test (b : Bad m) (p : Base m t) {k : ℕ}
    (e : t.y=3^(k+1)*u) (f : t.z=3^(k+1)*v) : Pass t.x ((-2)^k*(u+v)) := by
  have g := digits b p e f
  have l : ((-2)^k*(u+v))%3=(u+v)%3 := by rw [Int.mul_emod,scale3];simp
  exact ⟨by omega,g.2⟩

theorem rotate (b : Bad m) (p : Base m t) (z : t.z=0) {k : ℕ}
    (e : t.y=3^(k+1)*w*d) (s : a^2+8*c^2=d^2) (g : 4∣d-a) :
    Pass t.x (((-2)^k*w)*(a+c)) := by
  let r : V := ⟨t.x,3^(k+1)*(w*a),3^(k+1)*(w*c)⟩
  have q : Base m r := by
    have j : 4∣t.y-r.y := by
      rw [e,show r.y=3^(k+1)*w*a by dsimp [r];ring,←mul_sub]
      exact dvd_mul_of_dvd_right g _
    have o := p.odd
    have h := p.same
    refine ⟨?_,by omega,by change t.x%4=r.y%4;omega⟩
    have l := p.value
    unfold norm at l ⊢
    rw [e,z] at l
    dsimp [r]
    linear_combination l+35*(3^(k+1)*w)^2*s
  rw [show (-2)^k*w*(a+c)=(-2)^k*(w*a+w*c) by ring]
  exact digit_test b q rfl rfl

theorem square3 (u : ℤ) : (3∣u ∧ u^2%3=0) ∨ (¬3∣u ∧ u^2%3=1) := by
  rw [sq,Int.mul_emod]
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with p|p|p <;> rw [p] <;> omega

theorem forced_nine {x : ℤ} (r : ¬3∣w) (j : ¬3∣u^2+2*v^2)
    (e : Pass x (w*(u^2+2*v^2)))
    (f : Pass x (w*(u^2-2*v^2+u*v)))
    (g : Pass x (w*(u^2-2*v^2+ -(u*v)))) : 9∣v := by
  have l : ¬3∣w*(u^2+2*v^2) := fun k => (Int.prime_three.dvd_or_dvd k).elim r j
  have s : (3∣u ∧ ¬3∣v) ∨ (¬3∣u ∧ 3∣v) := by
    have i := square3 u
    have t := square3 v
    omega
  rw [show w*(u^2+2*v^2)=w*u^2+2*(w*v^2) by ring] at l e
  rw [show w*(u^2-2*v^2+u*v)=w*u^2-2*(w*v^2)+w*u*v by ring] at f
  rw [show w*(u^2-2*v^2+ -(u*v))=w*u^2-2*(w*v^2)-w*u*v by ring] at g
  unfold Pass at *
  rcases s with ⟨h,_⟩|⟨hu,hv⟩
  · have a : 3∣w*u^2 := dvd_mul_of_dvd_right (dvd_pow h (by decide : 2≠0)) _
    have c : 3∣w*u*v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    omega
  have a : 9∣w*v^2 := dvd_mul_of_dvd_right (by norm_num;exact pow_dvd_pow_of_dvd hv 2) _
  have c : 3∣w*u*v := dvd_mul_of_dvd_right hv _
  have z : x%3=(w*u^2+2*(w*v^2))%3 := by omega
  have e₀ := e.2
  have e₁ := f.2
  have e₂ := g.2
  have o : 9∣w*u*v := by
    clear * - z e₀ e₁ e₂ a c
    obtain ⟨r,h⟩ : 3∣x-w*u^2 := by omega
    obtain ⟨j,y⟩ := c
    obtain ⟨i,k⟩ := a
    have c₀ : ¬3∣r := by omega
    have c₁ : ¬3∣r-j := by omega
    have c₂ : ¬3∣r+j := by omega
    rcases (show r%3=1 ∨ r%3=2 by omega) with f|f <;>
      rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with g|g|g <;> omega
  have d : ¬3∣w*u := fun k => (Int.prime_three.dvd_or_dvd k).elim r hu
  have k : IsCoprime (3:ℤ) (w*u) := Int.prime_three.coprime_iff_not_dvd.mpr d
  exact (k.pow_left (m:=2)).dvd_of_dvd_mul_left (by simpa using o)

def Rigid (y : ℤ) := ∀ u v : ℤ, ¬3∣u^2+2*v^2 → u^2+2*v^2 ∣ y → 9∣v

theorem rigid (b : Bad m) (p : Base m t) (z : t.z=0) : Rigid t.y := by
  intro u v j e
  obtain ⟨r,h⟩ := e
  have o := p.odd
  have g : 3∣t.y := by have f := b.residue p;omega
  rw [h] at g
  have a := (Int.prime_three.dvd_or_dvd g).resolve_left j
  obtain ⟨k,w,f,l⟩ := valuation (by intro m;rw [m,mul_zero] at h;omega) a
  rw [f,mul_comm (u^2+2*v^2)] at h
  have s : ¬3∣(-2)^k*w := fun n => (Int.prime_three.dvd_or_dvd n).elim
    (by have q := scale3 k;omega) l
  apply forced_nine s j (x:=t.x)
  · simpa using rotate (a:=u^2+2*v^2) (c:=0) b p z h (by ring) (by simp)
  · exact rotate b p z h (by ring) ⟨v^2,by ring⟩
  exact rotate b p z h (by ring) ⟨v^2,by ring⟩

theorem soluble (h : Eligible m) (p : Base m t) (z : t.z=0)
    (j : ¬3∣u^2+2*v^2) (d : u^2+2*v^2∣t.y) (k : ¬9∣v) : Equation m :=
  by_contradiction fun e => k (rigid ⟨h,e⟩ p z u v j d)

end Oct.Shift.Pairing
