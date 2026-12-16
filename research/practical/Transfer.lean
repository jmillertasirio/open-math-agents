import PracticalSplit

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- Common interface for the two approximations. B is the modulus, W
is the target seed size and the error is at most c B²/K. -/
structure Criterion (B K W c z : ℕ) : Prop where
  cmin : 48 ≤ c
  room : z ≤ 8*B^2
  kp : 0 < K
  kd : 1024*K ≤ W
  bot : B ≤ W*W
  top : W*W ≤ 2*B
  hd : ∃ t : ℕ, B = 2^t
  seed : ∃ s : ℕ, W = 2^s
  approx : ∀ {A a w : ℕ}, Odd a → W ≤ A → 15*A ≤ 16*W → Odd w →
    0 < z → c*B^2/K < z → ∃ x y : ℕ, W ≤ x ∧ x ≤ 4*W ∧ 0 < y ∧
      a*x*y ≡ w [MOD B] ∧ z ≤ 2*A*x*y ∧ K*(2*A*x*y) ≤ K*z + c*B^2 ∧
      z + c*B^2/K ≤ 8*(A*x*(A*x))

lemma Sizes.toCriterion {D K P z : ℕ} (f : Sizes D K P) (hz' : z ≤ D^6) :
    Criterion (D^3) K (D*P) 348 z := by
  have hk : 4 ≤ K := by exact_mod_cast f.frame.hk
  have kp : K^2 ≤ P := by exact_mod_cast f.frame.kp
  have dp : D ≤ P^2 := by exact_mod_cast f.frame.dp
  have pd : P*K^2 ≤ D := by exact_mod_cast f.frame.pd
  have top : P^2 ≤ 2*D := by exact_mod_cast f.frame.top
  have kd : 1024*K ≤ D*P := calc
    _ ≤ K^5*K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 5)
    _ = (K^2*K^2)*K^2 := by ring
    _ ≤ (P*K^2)*P := by gcongr
    _ ≤ D*P := Nat.mul_le_mul_right _ pd
  have bot : D^3 ≤ D*P*(D*P) := by
    rw [show D*P*(D*P) = D^2*P^2 by ring,pow_succ D 2]
    exact Nat.mul_le_mul_left _ dp
  have high : D*P*(D*P) ≤ 2*D^3 := by
    rw [show D*P*(D*P) = D^2*P^2 by ring,show 2*D^3 = D^2*(2*D) by ring]
    exact Nat.mul_le_mul_left _ top
  obtain ⟨k,hp,hD⟩ := f.hd
  have e : (D^3)^2 = D^6 := by ring
  refine ⟨by decide,by omega,by omega,kd,bot,high,⟨k*3,by rw [hD,pow_mul]⟩,f.seed,?_⟩
  intro A a w oa ha ha' ow hz small
  obtain ⟨x,y,hx,hx',hy,co,l,u⟩ := near_nat hp hD f.frame f.dv oa ha (by omega) ow hz hz'
  rw [e] at small ⊢
  refine ⟨x,y,hx,hx',hy,co,l,u,?_⟩
  have h := bot.trans (Nat.mul_le_mul ha hx)
  have le : D^6 ≤ A*x*(A*x) := by rw [← e,sq]; gcongr
  omega

/-- When the common power g of two is small, remove it in the congruence
but keep it in the seed sizes and in the product estimate. -/
theorem split_low {z B K W c g w h : ℕ} (ow : Odd w) (hz : 0 < z)
    (f : Criterion B K W c z)
    (hg : g = 2^h) (eq : z = g*w) (low : 1024*g ≤ W) : Near z (c*B^2/K) := by
  by_cases small : z ≤ c*B^2/K
  · exact (near_trivial hz).mono small
  obtain ⟨k,hD⟩ := f.hd
  have pos : 0 < g := by rw [hg]; positivity
  obtain ⟨a, ha, ha', oa, ra⟩ := close_seed pos low
  obtain ⟨x,y,hx,hx',hy,co,l,u,room⟩ := f.approx oa ha ha' ow hz (by omega)
  have gb : B ≤ g*B := Nat.le_mul_of_pos_left _ pos
  have rb : Ready (2*(g*B)) := by rw [hg, hD]; exact ready_dilate (ready_double _) _
  have rag : Ready (2*(g*a)) := by rw [hg]; exact ready_dilate ra _
  have rx := ready_extend rag (r := x) (by omega) (by omega)
  have bigger : z ≤ 8*(g*B*(g*B)) :=
    f.room.trans (by rw [sq]; gcongr)
  apply from_product (y := y) rx rb room bigger (by omega)
  · rw [eq, mul_assoc g a, mul_assoc g]
    exact co.mul_left' g
  · rwa [← mul_assoc, ← mul_assoc]
  have hk := f.kp
  have bound : 2*(g*a)*x*y - z ≤ c*B^2/K := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm, Nat.mul_sub]
    omega
  rw [← mul_assoc, ← mul_assoc]
  omega

end Split

end PracticalOrbit
