import AlongSeven

/-! Binary forms of determinant three and a choice of basis. -/

namespace ElevenThree

theorem binary : ∀ n : ℕ, ∀ a b c : ℤ, 0<a → 2 ∣ a → 2 ∣ b →
    a*b-c^2=3 → a.toNat≤n →
    ∀ x y : ℤ, ∃ s t : ℤ, a*s^2+2*c*s*t+b*t^2=2*(x^2+x*y+y^2) := by
  intro n
  induction n with
  | zero => intro a b c ha _ _ _ hn;omega
  | succ n ih =>
    intro a b c ha ha2 hb2 he hn x y
    obtain ⟨k,hk⟩ := round_ex c a ha
    let d := c+k*a
    let b' := b+2*k*c+k^2*a
    have hb2' : 2 ∣ b' := dvd_add (dvd_add hb2 (by rw [mul_assoc];exact dvd_mul_right _ _))
      (dvd_mul_of_dvd_right ha2 _)
    have ht : a*b'-d^2=3 := by unfold b' d;linear_combination he
    have hd : -a≤2*d ∧ 2*d≤a := hk
    by_cases h : 2<a
    · obtain ⟨hb',hlt⟩ := shorter (u:=b') ha (by decide : (0:ℤ)<3)
        (by nlinarith) hd (by linarith)
      obtain ⟨s,t,hs⟩ := ih b' a d hb' hb2' ha2 (by rw [mul_comm];exact ht) (by omega) x y
      unfold b' d at hs
      exact ⟨t+k*s,s,by linear_combination hs⟩
    have ha' : a=2 := by omega
    have hd' : d = -1 ∨ d=0 ∨ d=1 := by omega
    have key : ∃ s t : ℤ, a*s^2+2*d*s*t+b'*t^2=2*(x^2+x*y+y^2) := by
      rcases hd' with hm|hm|hm <;> rw [ha',hm] at ht ⊢
      · exact ⟨x,-y,by rw [show b'=2 by norm_num at ht;omega];ring⟩
      · norm_num at ht;omega
      · exact ⟨x,y,by rw [show b'=2 by norm_num at ht;omega];ring⟩
    obtain ⟨s,t,hs⟩ := key
    unfold b' d at hs
    exact ⟨s+k*t,t,by linear_combination hs⟩

theorem coprime {p : ℕ} {a : ℤ} (hp : p.Prime) (h : ¬(p:ℤ) ∣ a) :
    IsCoprime (p:ℤ) a := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_left (p:ℤ) a
  rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hd) with he|he
  · exact he
  · have hd' := Int.gcd_dvd_right (p:ℤ) a
    rw [he] at hd'
    exact (h hd').elim

theorem unimodular {x y z : ℤ} (hx : x≠0) (h : primitive x y z) :
    ∃ a b c d e f : ℤ, x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1 := by
  let g := (x.gcd y:ℤ)
  have hg : g≠0 := by unfold g;exact_mod_cast Int.gcd_ne_zero_left (b:=y) hx
  obtain ⟨X,hX⟩ : g ∣ x := Int.gcd_dvd_left x y
  obtain ⟨Y,hY⟩ : g ∣ y := Int.gcd_dvd_right x y
  let u := x.gcdA y
  let v := x.gcdB y
  have hu : g=x*u+y*v := Int.gcd_eq_gcd_ab x y
  have hv : X*u+Y*v=1 := by
    apply mul_left_cancel₀ hg
    linear_combination -hu - u*hX - v*hY
  obtain ⟨r,s,t,ht⟩ := h
  exact ⟨-v,u,0,-t*X,-t*Y,r*X+s*Y,by
    linear_combination ht - r*hX - s*hY + (r*X+s*Y)*(-hu) + z*t*hv⟩

/-- Extend the first column to a basis with the last column perpendicular
to it modulo p. -/
theorem chooseBasis {p : ℕ} (hp : p.Prime) {x y z : ℤ} (hx : x≠0) (h : primitive x y z) :
    ∃ a b c d e f j : ℤ, x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1 ∧
    11*(x*d+y*e)+3*z*f=p*j := by
  obtain ⟨a,b,c,d,e,f,he⟩ := unimodular hx h
  by_cases hd : (p:ℤ) ∣ 11*(x*d+y*e)+3*z*f
  · obtain ⟨j,hj⟩ := hd
    exact ⟨a,b,c,d,e,f,j,he,hj⟩
  obtain ⟨r,s,hs⟩ := coprime hp hd
  let l := 11*(x*a+y*b)+3*z*c
  let k := s*l
  refine ⟨d,e,f,k*d-a,k*e-b,k*f-c,-r*l,by linear_combination he,?_⟩
  unfold k l
  linear_combination (11*(x*a+y*b)+3*z*c)*hs

end ElevenThree
