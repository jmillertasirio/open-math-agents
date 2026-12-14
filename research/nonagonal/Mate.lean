import Vectors
import Forms

/-!
# Transforming the second reduced form to a diagonal form

Write u = 2r − s and choose v = ±s with u ≡ v modulo 4.
The form in the first two variables is (u² + 7v²)/2.
The map ((u−v)/4,(u+7v)/4) gives the two new entries.
-/

namespace Nona

theorem square_four (x : ℤ) : x^2 % 4 = x%2 := by
  have hl : 0 ≤ x%4 := by omega
  have hu : x%4 < 4 := by omega
  rw [sq, Int.mul_emod]
  interval_cases h : (x%4) <;> omega

theorem mate {r s t : ℤ} {n : ℕ}
    (e : 2*r^2-2*r*s+4*s^2+7*t^2=840*(n : ℤ)+599)
    (prim : Primitive r s t) :
    ∃ a : V, eval first a = 840*(n : ℤ)+599 ∧ Indep a := by
  have rp : r%2=0 ∨ s%2=1 := by
    by_contra! bad
    have h : 2*r*s % 4 = 0 := by
      obtain ⟨k,hk⟩ : (2:ℤ) ∣ s := by omega
      exact Int.dvd_iff_emod_eq_zero.mp ⟨r*k, by rw [hk]; ring⟩
    have := square_four r
    have := square_four t
    omega
  let u := 2*r-s
  obtain ⟨v,sgn,hv⟩ : ∃ v : ℤ, (v=s ∨ v= -s) ∧ (u-v)%4=0 := by
    dsimp [u]
    rcases rp with hr|hs
    · exact ⟨-s, Or.inr rfl, by omega⟩
    · by_cases hr : r%2=0
      · exact ⟨-s, Or.inr rfl, by omega⟩
      · exact ⟨s, Or.inl rfl, by omega⟩
  let y := (u-v)/4
  let z := (u+7*v)/4
  have hy : 4*y = u-v := by dsimp [y]; omega
  have hz : 4*z = u+7*v := by dsimp [z]; omega
  have sv : v^2 = s^2 := by rcases sgn with h|h <;> simp [h]
  have val : 7*t^2+7*y^2+z^2=840*(n : ℤ)+599 := by
    have aux : 16*(7*t^2+7*y^2+z^2) = 16*(7*t^2) + 7*(4*y)^2+(4*z)^2 := by ring
    rw [hy, hz] at aux
    dsimp [u] at aux
    linarith only [aux,e,sv]
  refine ⟨⟨t,y,z⟩,?_,?_⟩
  · simpa [eval,first] using val
  intro m ht hy' hz'
  change m ∣ t at ht
  change m ∣ y at hy'
  change m ∣ z at hz'
  have hm : m ∣ 840*(n : ℤ)+599 := by
    rw [← val]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_pow hy' (by decide : 2 ≠ 0)) _))
      (dvd_pow hz' (by decide : 2 ≠ 0))
  have half {a : ℤ} (d : m ∣ 2*a) : m ∣ a := by
    apply remove_factors hm 1
    rw [show a*120^1 = 2*a*60 by ring]
    exact dvd_mul_of_dvd_left d _
  have du : m ∣ u := half (by
    rw [show 2*u = z+7*y by omega]
    exact dvd_add hz' (dvd_mul_of_dvd_right hy' _))
  have dv : m ∣ v := half (by
    rw [show 2*v = z-y by omega]
    exact dvd_sub hz' hy')
  have ds : m ∣ s := by
    rcases sgn with h|h
    · exact h ▸ dv
    · rw [h] at dv
      exact dvd_neg.mp dv
  have dr : m ∣ r := half (by
    rw [show 2*r = u+s by dsimp [u]; omega]
    exact dvd_add du ds)
  exact (primitive_abs (x := ⟨r,s,t⟩)).mpr prim m dr ds ht

theorem diagonal (n : ℕ) :
    ∃ a : V, eval first a = 840*(n : ℤ)+599 ∧ Indep a := by
  rcases twoForms n with ⟨r,s,t,e,p⟩|⟨r,s,t,e,p⟩
  · exact ⟨⟨r,s,t⟩, by simpa [eval,first] using e, primitive_abs.mpr p⟩
  · exact mate e p

end Nona
