import Seed

/-! An elementary transfer at seven. -/

namespace ElevenThree

/-- Remove common factors of seven in the binary norm, retaining its value. -/
theorem primitiveAtSeven : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
    (x≠0 ∨ y≠0) →
    ∃ u v : ℤ, u^2+u*v+v^2=x^2+x*y+y^2 ∧ (u%7≠0 ∨ v%7≠0) := by
  intro n
  induction n with
  | zero => intro x y h hn;omega
  | succ n ih =>
    intro x y h hn
    by_cases hr : x%7≠0 ∨ y%7≠0
    · exact ⟨x,y,rfl,hr⟩
    obtain ⟨a,ha⟩ : (7:ℤ) ∣ x := ⟨x/7,by omega⟩
    obtain ⟨b,hb⟩ : (7:ℤ) ∣ y := ⟨y/7,by omega⟩
    obtain ⟨u,v,he,hw⟩ := ih a b (by omega) (by omega)
    rw [ha,hb]
    by_cases hu : (8*u+3*v)%7=0
    · exact ⟨8*v+3*u,5*u-3*v,by linear_combination 49*he,by omega⟩
    · exact ⟨8*u+3*v,5*v-3*u,by linear_combination 49*he,Or.inl hu⟩

theorem hitSeven {x y z : ℤ} (h : (x+z)%7=0) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=z^2+22*(x^2+x*y+y^2) := by
  obtain ⟨t,ht⟩ : (7:ℤ) ∣ x+z := ⟨(x+z)/7,by omega⟩
  rw [show z=7*t-x by omega]
  exact ⟨x+y+t,t-y,3*t-2*x,by ring⟩

set_option maxHeartbeats 900000 in
theorem choiceSeven {x y z : ℤ} (h : x%7≠0 ∨ y%7≠0)
    (hs : let r := (z^2+22*(x^2+x*y+y^2))%7
          r=1 ∨ r=2 ∨ r=4) :
    (x+z)%7=0 ∨ (x-z)%7=0 ∨ (y+z)%7=0 ∨ (y-z)%7=0 ∨
      (x+y+z)%7=0 ∨ (x+y-z)%7=0 := by
  have table : ∀ a b c : Fin 7, let i := (a.val:ℤ); let j := (b.val:ℤ); let k := (c.val:ℤ)
      let r := (k^2+22*(i^2+i*j+j^2))%7
      i≠0 ∨ j≠0 → r=1 ∨ r=2 ∨ r=4 →
      (i+k)%7=0 ∨ (i-k)%7=0 ∨ (j+k)%7=0 ∨ (j-k)%7=0 ∨
      (i+j+k)%7=0 ∨ (i+j-k)%7=0 := by decide +kernel
  have e (a : ℤ) : ((a%7).toNat:ℤ)=a%7 := by omega
  have key := table ⟨(x%7).toNat,by omega⟩ ⟨(y%7).toNat,by omega⟩ ⟨(z%7).toNat,by omega⟩
  simp only [e] at key
  have hx := Int.mod_modEq x 7
  have hy := Int.mod_modEq y 7
  have hz := Int.mod_modEq z 7
  have he := (hz.pow 2).add ((((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)).mul_left 22)
  have key := key h (by rw [he.eq];exact hs)
  omega

theorem transferSeven {x y z m : ℤ} (h : z^2+22*(x^2+x*y+y^2)=m)
    (hn : x≠0 ∨ y≠0) (hr : m%7=1 ∨ m%7=2 ∨ m%7=4) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=m := by
  obtain ⟨a,b,he,hp⟩ := primitiveAtSeven _ x y le_rfl hn
  have he : z^2+22*(a^2+a*b+b^2)=m := by rw [he,h]
  have hh := choiceSeven (z:=z) hp (by dsimp only;rw [he];exact hr)
  rcases hh with t|t|t|t|t|t
  · rw [←he]; exact hitSeven t
  · rw [show m=(-z)^2+22*(a^2+a*b+b^2) by linear_combination -he]
    exact hitSeven (show (a + -z)%7=0 by omega)
  · rw [show m=z^2+22*(b^2+b*a+a^2) by linear_combination -he]
    exact hitSeven t
  · rw [show m=(-z)^2+22*(b^2+b*a+a^2) by linear_combination -he]
    exact hitSeven (show (b + -z)%7=0 by omega)
  · rw [show m=z^2+22*((a+b)^2+(a+b)*(-b)+(-b)^2) by linear_combination -he]
    exact hitSeven t
  · rw [show m=(-z)^2+22*((a+b)^2+(a+b)*(-b)+(-b)^2) by linear_combination -he]
    exact hitSeven (show (a+b + -z)%7=0 by omega)

theorem splitSeven {m : ℤ} (hm : 1 < m) (hr : m%7=1 ∨ m%7=2 ∨ m%7=4)
    (hp : Prepared 11 3 m) : ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=m := by
  rcases hp with ⟨x,y,z,he,-⟩|⟨x,y,z,he,r,s,t,ht⟩
  · exact ⟨x,y,z,he⟩
  apply transferSeven he _ hr
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  simp only [mul_zero, zero_add, zero_pow (by decide : (2:ℕ)≠0)] at ht he
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm z t |>.trans ht) with hz | hz <;>
    rw [hz] at he <;> norm_num at he <;> omega

end ElevenThree
