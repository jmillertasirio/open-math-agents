import DetTwo

/-!
# A similarity that produces an even middle coordinate

The diagonal coordinates of t are (2x+y,y,2z). For each of the
two choices of sign on the second, the transformed vector has
norm 4 p² K(t). One sign makes its middle coordinate divisible by
four. The norm forces both remaining coordinates to be even.
-/

namespace Oct.Shift.Lattice.Similitude

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal
  (sqParity residues orient)

theorem odd_next {v w : V} (o : v.y%2=1) (h : polar v w=0) (e : K w%2=1) :
    w.y%2=1 := by
  by_contra hn
  have y : 2 ∣ w.y := by omega
  have t := dvd_mul_of_dvd_right y (v.x+18*v.y)
  rw [linear] at h
  simp only [normal,V.dot] at h
  have x : (2*v.x+v.y)*w.x%2=w.x%2 := by
    rw [Int.mul_emod,show (2*v.x+v.y)%2=1 by omega,one_mul,Int.emod_emod]
  have := sqParity w.x
  have := sqParity w.y
  have := dvd_mul_of_dvd_right y w.x
  unfold K at e
  have q : 2 ∣ 140*v.z*w.z := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  omega

theorem quad (u : ℤ) : u^2%4=0 ∨ u^2%4=1 := by
  rw [sq,Int.mul_emod]
  rcases (show u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 by omega)
    with h|h|h|h <;> rw [h] <;> decide

theorem halve {r : V} {s : ℤ} (h : K r=4*s) (o : 4∣r.y) :
    ∃ w : V, K w=s ∧ w.y%2=0 := by
  have x := quad r.x
  have z := quad r.z
  have := sqParity r.x
  have := sqParity r.z
  have := dvd_mul_of_dvd_right o r.x
  have := dvd_pow o (by decide : 2≠0)
  unfold K at h
  have f : r.divides 2 := ⟨by omega,by omega,by omega⟩
  obtain ⟨w,rfl⟩ := f.out
  have e : K (w.scale 2)=4*s := h
  rw [scale] at e
  simp only [V.scale] at o
  exact ⟨w,by linarith only [e],by omega⟩

def sum (v w z : V) (a b c : ℤ) := ((v.scale a).add (w.scale b)).add (z.scale c)

set_option maxHeartbeats 600000 in
theorem sum_norm {v w z : V} {p : ℤ} (a b c : ℤ)
    (x : K v=p^2) (y : K w=35*p^2) (u : K z=70*p^2)
    (e : polar v w=0) (f : polar v z=0) (g : polar w z=0) :
    K (sum v w z a b c)=p^2*(a^2+35*b^2+70*c^2) := by
  simp only [linear,normal,V.dot,K,sum,V.add,V.scale] at *
  linear_combination a^2*x+b^2*y+c^2*u+a*b*e+a*c*f+b*c*g

theorem choose_sign (t v w z : V) (a : t.y%2=1) (b : v.y%2=1) (c : w.y%2=1) :
    ∃ s : ℤ, s^2=t.y^2 ∧ 4∣(sum v w z (2*t.x+t.y) s (2*t.z)).y := by
  have i : v.y*(2*t.x+t.y)%2=1 := by
    rw [Int.mul_emod,b,show (2*t.x+t.y)%2=1 by omega];decide
  have j : w.y*t.y%2=1 := by rw [Int.mul_emod,a,c];decide
  have k : 2∣z.y*(2*t.z) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  simp only [sum,V.add,V.scale]
  by_cases h : 4∣v.y*(2*t.x+t.y)+w.y*t.y+z.y*(2*t.z)
  · exact ⟨t.y,rfl,h⟩
  exact ⟨-t.y,by ring,by rw [mul_neg];omega⟩

theorem change_parity {p : ℕ} (hp : p.Prime) (c : p.Coprime 210)
    (t : V) (o : t.y%2=1) : ∃ u : V, K u=(p:ℤ)^2*K t ∧ u.y%2=0 := by
  have cp : IsCoprime (p:ℤ) 210 := Int.isCoprime_iff_nat_coprime.mpr c
  have q : IsCoprime (p:ℤ) 140 := cp.pow_right.of_isCoprime_of_dvd_right
    (by decide : (140:ℤ)∣210^2)
  have a := Nat.odd_iff.mp (c.of_dvd_right (by decide : 2∣210)).odd_of_right
  obtain ⟨v,x,i⟩ := column hp c
  obtain ⟨w,z,e,f,y,g,u⟩ := planes (Nat.prime_iff_prime_int.mp hp) q x i
  have j := odd_next i e (by rw [y];have := sqParity p;omega)
  obtain ⟨s,hs,r⟩ := choose_sign t v w z o i j
  refine halve ?_ r
  rw [sum_norm _ _ _ x y u e f g,hs]
  unfold K
  ring

theorem repeated {m : ℕ} (a : Eligible m) (h : ¬Squarefree m) : Equation m := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,d,r⟩ := h
  rw [←sq] at r
  by_cases l : d=1
  · apply square_case a p
    rw [r,l,mul_one,Nat.cast_pow]
  obtain ⟨k,hk⟩ := a.2
  have c : p.Coprime 210 := by
    have f : (k*m).Coprime 210 := Nat.coprime_of_mul_modEq_one k (by
      rw [show k*m*k=k^2*m by ring];exact hk)
    apply f.of_dvd_left
    rw [r]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _) _
  have e : (k*p)^2*d ≡ 1 [MOD 210] := by rw [mul_pow,mul_assoc,←r];exact hk
  obtain ⟨j,q,b⟩ := residues e
  obtain ⟨t,x,o⟩ := odd_middle l j.units.1 q b
  obtain ⟨u,w,y⟩ := change_parity hp c t o
  have n : K u=m := by rw [w,x,r,Nat.cast_mul,Nat.cast_pow]
  by_contra z
  have hn : u.y≠0 ∨ u.z≠0 := by
    by_contra! t'
    exact z (square_case a u.x (by simpa [K,t'.1,t'.2] using n))
  have r' := (residues hk).1.units.1
  have := (orient (x:=u.x) (y:=u.y) (z:=u.z) n (by omega) (by omega) z hn).1
  omega

theorem shifted (n : ℕ) (h : ¬Squarefree (210*n+211)) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  have a : Eligible (210*n+211) := by
    refine ⟨by omega,1,?_⟩
    rw [one_pow,one_mul]
    show (210*n+211)%210=1%210
    omega
  obtain ⟨u,v,w,e,f⟩ := repeated a h
  push_cast at e
  exact ⟨u,v,w,by linear_combination e,f⟩

end Oct.Shift.Lattice.Similitude
