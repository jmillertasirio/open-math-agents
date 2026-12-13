import Neighbor

/-! Recover the diagonal representation at every nonsquarefree index. -/

namespace ElevenThree

theorem primePrimitive {p : ℕ} (hp : p.Prime)
    {x y z : ℤ} (hw : 11*(x^2+y^2)+3*z^2=(p:ℤ)^2) : primitive x y z := by
  let g := (x.gcd y:ℤ)
  have h : IsCoprime g z := by
    rw [Int.isCoprime_iff_gcd_eq_one,Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hq'
    have hd : (q:ℤ) ∣ (g.gcd z:ℤ) := by exact_mod_cast hq'
    have h1 := hd.trans (Int.gcd_dvd_left _ _)
    have hx := h1.trans (Int.gcd_dvd_left x y)
    have hy := h1.trans (Int.gcd_dvd_right x y)
    have hz := hd.trans (Int.gcd_dvd_right _ _)
    have hd' : (q:ℤ) ∣ (p:ℤ)^2 := by
      rw [←hw]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide))) _)
        (dvd_mul_of_dvd_right (dvd_pow hz (by decide)) _)
    have he : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp <|
      Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd')
    subst q
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    have he : 11*(a^2+b^2)+3*c^2=1 := by
      apply mul_left_cancel₀ (show (p:ℤ)^2≠0 by have := hp.pos;positivity)
      linear_combination hw
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    omega
  obtain ⟨r,s,hs⟩ := h
  refine ⟨r*x.gcdA y,r*x.gcdB y,s,?_⟩
  unfold g at hs
  rw [Int.gcd_eq_gcd_ab] at hs
  linear_combination hs

theorem squareRep {p : ℕ} (hp : p.Prime)
    (h₂ : p^2%24=1) (h₁ : p^2%11=1 ∨ p^2%11=4 ∨ p^2%11=9 ∨ p^2%11=5 ∨ p^2%11=3) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=(p:ℤ)^2 := by
  by_cases h7 : 7 ∣ p
  · have he := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7
    exact ⟨1,1,3,by rw [←he];norm_num⟩
  have hr : (p^2)%7=1 ∨ (p^2)%7=2 ∨ (p^2)%7=4 := by
    rw [Nat.pow_mod]
    have h : 1≤p%7 := by omega
    have hh : p%7<7 := by omega
    interval_cases p%7 <;> norm_num
  have hlt : (1:ℤ)<(p:ℤ)^2 := by
    have := hp.two_le
    nlinarith [(show (2:ℤ)≤p by omega)]
  have key := seed h₂ h₁
  push_cast at key
  apply splitSeven hlt _ key
  exact_mod_cast hr

theorem residues {p m : ℕ} (h₂ : (p^2*m)%24=1) (h₁ : (p^2*m)%11=1) :
    p%2=1 ∧ ¬11 ∣ p ∧ p^2%24=1 ∧ m%24=1 ∧
    (p^2%11=1 ∨ p^2%11=4 ∨ p^2%11=9 ∨ p^2%11=5 ∨ p^2%11=3) ∧
    (m%11=1 ∨ m%11=4 ∨ m%11=9 ∨ m%11=5 ∨ m%11=3) := by
  have h₂' : p%2=1 ∧ p^2%24=1 ∧ m%24=1 := by
    rw [Nat.mul_mod,Nat.pow_mod] at h₂
    have ht : ∀ a b : Fin 24, (a.val^2%24*b.val)%24=1 →
        a.val%2=1 ∧ a.val^2%24=1 ∧ b.val=1 := by decide +kernel
    have h := ht ⟨p%24,by omega⟩ ⟨m%24,by omega⟩ h₂
    dsimp only at h
    rw [Nat.pow_mod]
    omega
  rw [Nat.mul_mod,Nat.pow_mod] at h₁
  have ht : ∀ a b : Fin 11, (a.val^2%11*b.val)%11=1 →
      a.val≠0 ∧ (a.val^2%11=1 ∨ a.val^2%11=4 ∨ a.val^2%11=9 ∨
        a.val^2%11=5 ∨ a.val^2%11=3) ∧
      (b.val=1 ∨ b.val=4 ∨ b.val=9 ∨ b.val=5 ∨ b.val=3) := by decide +kernel
  have h := ht ⟨p%11,by omega⟩ ⟨m%11,by omega⟩ h₁
  dsimp only at h
  refine ⟨h₂'.1,by omega,h₂'.2.1,h₂'.2.2,?_,h.2.2⟩
  simp only [Nat.pow_mod p 2 11]
  exact h.2.1

theorem repeated {N : ℕ} (h₂ : N%24=1) (h₁ : N%11=1) (hs : ¬Squarefree N) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=(N:ℤ) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,he⟩ := hs
  rw [←sq] at he
  rw [he] at h₂ h₁ ⊢
  obtain ⟨ho,hn,hp₂,hm₂,hp₁,hm₁⟩ := residues h₂ h₁
  push_cast
  rcases seed hm₂ hm₁ with ⟨x,y,z,h,-⟩|⟨x,y,z,h,-⟩
  · exact ⟨p*x,p*y,p*z,by linear_combination (p:ℤ)^2*h⟩
  · obtain ⟨u,v,w,hp'⟩ := squareRep hp hp₂ hp₁
    rw [←h]
    exact neighbor hp ho hn hp' (primePrimitive hp hp') x y z

end ElevenThree
