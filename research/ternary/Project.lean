import Binary

/-! Projection onto the orthogonal complement of a primitive square. -/

namespace ElevenThree

theorem sqEight (x : ℤ) : x^2%8 = 0 ∨ x^2%8 = 1 ∧ x%2=1 ∨ x^2%8=4 := by
  have h := ((Int.mod_modEq x 8).pow 2).eq
  have hu : 0≤x%8 := by omega
  have hv : x%8<8 := by omega
  rw [←h]
  interval_cases hx : x%8 <;> norm_num <;> omega

theorem oddTriple {p x y z : ℤ} (hp : p%2=1)
    (h : 11*(x^2+y^2)+3*z^2=p^2) : x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have sp : p^2%8=1 := by
    have h := ((Int.mod_modEq p 8).pow 2).eq
    have hu : 0≤p%8 := by omega
    have hv : p%8<8 := by omega
    rw [←h]
    interval_cases hx : p%8 <;> norm_num <;> omega
  have hx := sqEight x
  have hy := sqEight y
  have hz := sqEight z
  omega

theorem sqTwo (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem parity {x y z a b c p j : ℤ}
    (hp : p%2=1) (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (h : 11*(x*a+y*b)+3*z*c=p*j) : 2 ∣ 11*(a^2+b^2)+3*c^2-j^2 := by
  obtain ⟨hx,hy,hz⟩ := oddTriple hp hw
  have hx' : x ≡ 1 [ZMOD 2] := hx
  have hy' : y ≡ 1 [ZMOD 2] := hy
  have hz' : z ≡ 1 [ZMOD 2] := hz
  have hp' : p ≡ 1 [ZMOD 2] := hp
  have he := (((hx'.mul_right a).add (hy'.mul_right b)).mul_left 11).add
    ((hz'.mul_right c).mul_left 3)
  rw [mul_assoc 3] at h
  rw [h] at he
  have h' := ((hp'.mul_right j).symm.trans he).eq
  have ha := sqTwo a
  have hb := sqTwo b
  have hc := sqTwo c
  have hj := sqTwo j
  omega

theorem project {x y z a b c p j : ℤ}
    (hp : p%2=1) (hp' : ¬11 ∣ p)
    (hw : 11*(x^2+y^2)+3*z^2=p^2) (h : 11*(x*a+y*b)+3*z*c=p*j) :
    ∃ u : ℤ, 11*(a^2+b^2)+3*c^2-j^2=11*u ∧ 0≤u ∧ 2 ∣ u := by
  have he : p^2*(11*(a^2+b^2)+3*c^2-j^2)=
      11*(11*(x*b-y*a)^2+3*(x*c-z*a)^2+3*(y*c-z*b)^2) := by
    linear_combination -(11*(a^2+b^2)+3*c^2)*hw+(11*(x*a+y*b)+3*z*c+p*j)*h
  have h₁ : Prime (11:ℤ) := by norm_num
  have hdiv : (11:ℤ) ∣ 11*(a^2+b^2)+3*c^2-j^2 := by
    have hh : (11:ℤ) ∣ p^2*(11*(a^2+b^2)+3*c^2-j^2) := ⟨_,he⟩
    apply (h₁.dvd_or_dvd hh).resolve_left
    exact fun he' => hp' (h₁.dvd_of_dvd_pow he')
  obtain ⟨u,hu⟩ := hdiv
  have hh := parity hp hw h
  have hpn : p≠0 := by omega
  have hnn : 0≤11*(a^2+b^2)+3*c^2-j^2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hpn)
    rw [he]
    positivity
  exact ⟨u,hu,by omega,by omega⟩

end ElevenThree
