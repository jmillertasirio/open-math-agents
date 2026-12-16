import Approximation
import AllSplit

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

lemma criterion {z D E Q P t : ℕ} (ht : 0 < t) (hD : D = 2^t)
    (f : Mesh (D : ℤ) E Q P) (ed : E ∣ D) (dv : Q ∣ D)
    (hb : ∃ j : ℕ, D^2*E = 2^j) (hw : ∃ j : ℕ, D*P = 2^j)
    (kd : 1024*Q ≤ D*P) (hz' : z ≤ 8*(D^2*E)^2) :
    Criterion (D^2*E) Q (D*P) 64 z := by
  have qp : 32 ≤ Q := by exact_mod_cast f.qp
  have bot : D^2*E ≤ D*P*(D*P) := by
    rw [show D*P*(D*P) = D^2*P^2 by ring]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast f.bot)
  have top : D*P*(D*P) ≤ 2*(D^2*E) := by
    rw [show D*P*(D*P) = D^2*P^2 by ring,show 2*(D^2*E) = D^2*(2*E) by ring]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast f.top)
  refine ⟨by decide,hz',by omega,kd,bot,top,hb,hw,?_⟩
  intro A a w oa ha ha' ow hz _
  obtain ⟨x,y,hx,hx',hy,cg,l,u⟩ := product_nat ht hD f ed dv oa ha ha' ow hz hz'
  refine ⟨x,y,by omega,hx',hy,cg,l,u,?_⟩
  have m : 64*(D^2*E)^2/Q ≤ 2*(D^2*E)^2 := by
    apply Nat.div_le_of_le_mul
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have large : 9*(D^2*E) ≤ 8*(A*x) := calc
    _ ≤ 9*(D*P*(D*P)) := Nat.mul_le_mul_left _ bot
    _ = D*P*(9*(D*P)) := by ring
    _ ≤ A*(8*x) := Nat.mul_le_mul ha hx
    _ = _ := by ring
  have h := Nat.pow_le_pow_left large 2
  rw [mul_pow,mul_pow 8,sq (A*x)] at h
  norm_num at h
  omega

/-- For a large midpoint, choose B so that 2 B² ≤ z < 8 B². Set
D to the first power of two at least the cube root of B and E = B/D².
This keeps the quadratic identity valid at every dyadic scale. -/
lemma scale {z : ℕ} (hz : 144^18 < z) :
    ∃ B Q W : ℕ, 2*B^2 ≤ z ∧ B^2 ≤ 2^38*Q^18 ∧ Criterion B Q W 64 z := by
  let b := Nat.log 4 (z/2)
  let t := (b+2)/3
  let e := b-2*t
  let k := (e-3)/3
  let p := (e+1)/2
  have big : 60 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega)
  have ex : t*2+e = b ∧ 0 < t ∧ e ≤ t ∧ 5 ≤ k ∧ k ≤ t ∧ 3+k*3 ≤ e ∧
      4+k ≤ p ∧ 10+k ≤ t+p ∧ e ≤ p*2 ∧ p*2 ≤ 1+e ∧ b*2 ≤ 38+k*18 := by
    unfold k p e t
    omega
  obtain ⟨eq,ht,ed,hk,kt,cube,size,kd,bot,top,endpt⟩ := ex
  have pos : z/2 ≠ 0 := by omega
  have sqB : ((2:ℕ)^b)^2 = 4^b := by rw [← pow_mul,mul_comm b,pow_mul]; rfl
  have lo : 2*(2^b)^2 ≤ z := by
    rw [sqB,mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self _ pos)
  have hi : z ≤ 8*(2^b)^2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (z/2)
    rw [pow_succ] at h
    rw [sqB]
    change z/2 < 4^b*4 at h
    omega
  refine ⟨2^b,2^k,2^t*2^p,lo,?_,?_⟩
  · rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) endpt
  have hb : ((2:ℕ)^t)^2*2^e = 2^b := by rw [← pow_mul,← pow_add,eq]
  have w : (2:ℕ)^t*2^p = 2^(t+p) := (pow_add _ _ _).symm
  have hq : 32 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hqd : 8*((2:ℕ)^k)^3 ≤ 2^e := by
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) cube
  have hqp : 16*(2:ℕ)^k ≤ 2^p := by
    rw [show (16:ℕ) = 2^4 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) size
  have hkd : 1024*(2:ℕ)^k ≤ 2^t*2^p := by
    rw [show (1024:ℕ) = 2^10 by decide,← pow_add,w]
    exact Nat.pow_le_pow_right (by decide) kd
  have hdp : 2^e ≤ ((2:ℕ)^p)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) bot
  have htop : ((2:ℕ)^p)^2 ≤ 2*2^e := by
    rw [← pow_mul,show 2*2^e = (2:ℕ)^(1+e) by rw [pow_add 2 1 e,pow_one]]
    exact Nat.pow_le_pow_right (by decide) top
  have mesh : Mesh (↑((2:ℕ)^t)) (↑((2:ℕ)^e)) (↑((2:ℕ)^k)) (↑((2:ℕ)^p)) :=
    ⟨by positivity,by exact_mod_cast hq,by exact_mod_cast hqd,by exact_mod_cast hqp,
      by exact_mod_cast hdp,by exact_mod_cast htop⟩
  rw [← hb]
  exact criterion ht rfl mesh (pow_dvd_pow 2 ed) (pow_dvd_pow 2 kt) ⟨b,hb⟩ ⟨t+p,w⟩ hkd
    (by rwa [hb])

end Refined

end PracticalOrbit
