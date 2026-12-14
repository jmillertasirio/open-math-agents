import Lattice

/-!
# An odd middle coordinate above a prime square

In a putative exception every norm-d point has odd middle coordinate.
We construct an integral similarity of multiplier p² that changes this
parity. Its first column comes from the representation of p² by K.
-/

namespace Oct.Shift.Lattice.Similitude

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal
  (nonaxis prepare modThree sqParity)

theorem odd_middle {d : ℕ} (hd : d≠1) (r : (d:ℤ)%6=1)
    (c : d.Coprime 35) {s : ℕ} (e : d ≡ s^2 [MOD 35]) :
    ∃ v : V, K v=d ∧ v.y%2=1 := by
  obtain ⟨a,b,f,h,hn⟩ := nonaxis hd (Nat.odd_iff.mpr (by omega)) c e
  obtain ⟨x,y,z,k,_,u⟩ := prepare h hn
  by_cases hy : y%2=1
  · exact ⟨⟨x,y,z⟩,k,hy⟩
  have hy' : 2 ∣ y := by omega
  have hx : x%2=1 := by
    have := dvd_mul_of_dvd_right hy' x
    have := sqParity x
    have := sqParity y
    change x^2+x*y+9*y^2+70*z^2=(d:ℤ) at k
    omega
  obtain ⟨_,q⟩ := modThree k (by omega) u
  obtain ⟨t,ht,ho⟩ : ∃ t : ℤ, K ⟨3*t,y,z⟩=d ∧ t%2=1 := by
    rcases q with ⟨t,ht⟩|⟨t,ht⟩
    · subst x
      exact ⟨t,k,by omega⟩
    · refine ⟨-t,?_,by omega⟩
      change x^2+x*y+9*y^2+70*z^2=(d:ℤ) at k
      simp only [K]
      linear_combination k - (x+3*t)*ht
  refine ⟨⟨t+3*y,-t,z⟩,?_,show -t%2=1 by omega⟩
  simp only [K] at ht ⊢
  linear_combination ht

theorem column {p : ℕ} (h : p.Prime) (c : p.Coprime 210) :
    ∃ v : V, K v=(p:ℤ)^2 ∧ v.y%2=1 := by
  have hn : p^2≠1 := by nlinarith [h.two_le]
  have a := Nat.odd_iff.mp (c.of_dvd_right (by decide : 2∣210)).odd_of_right
  have b : ¬(3:ℤ) ∣ p := by
    have f := Nat.prime_three.coprime_iff_not_dvd.mp
      (c.of_dvd_right (by decide : 3∣210)).symm
    exact_mod_cast f
  have r : ((p^2:ℕ):ℤ)%6=1 := by
    push_cast
    have := sqParity p
    have := sq3 p
    omega
  obtain ⟨v,k,t⟩ := odd_middle hn r ((c.of_dvd_right (by decide : 35∣210)).pow_left 2)
    (s:=p) (Nat.ModEq.refl _)
  exact ⟨v,by simpa only [Nat.cast_pow] using k,t⟩

def normal (v : V) : V := ⟨2*v.x+v.y,v.x+18*v.y,140*v.z⟩

theorem linear (v w : V) : polar v w=(normal v).dot w := by
  simp only [polar,normal,K,V.dot,V.add]
  ring

theorem positive (v : V) : 0≤K v := by
  unfold K
  nlinarith only [sq_nonneg (2*v.x+v.y),sq_nonneg v.y,sq_nonneg v.z]

theorem primitive {p : ℤ} {v : V} (hp : p≠0) (c : IsCoprime p 140)
    (e : K v=p^2) (o : v.y%2=1) : ¬(normal v).divides p := by
  intro u
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hz⟩ := u
  simp only [normal] at ha hb hz
  have c' := c.of_isCoprime_of_dvd_right (by decide : (35:ℤ)∣140)
  have hv : v.divides p := by
    refine ⟨c'.dvd_of_dvd_mul_left ⟨18*a-b,?_⟩,
      c'.dvd_of_dvd_mul_left ⟨2*b-a,?_⟩,c.dvd_of_dvd_mul_left hz⟩
    · linear_combination 18*ha-hb
    · linear_combination 2*hb-ha
  obtain ⟨w,rfl⟩ := hv.out
  rw [scale] at e
  have hw : K w=1 := mul_left_cancel₀ (pow_ne_zero 2 hp) (e.trans (mul_one _).symm)
  have h : w.y≠0 := by
    intro z
    simp [V.scale,z] at o
  unfold K at hw
  nlinarith only [hw,show 1≤w.y^2 from sq_pos_of_ne_zero h,
    sq_nonneg w.z,sq_nonneg (2*w.x+w.y)]

end Oct.Shift.Lattice.Similitude
