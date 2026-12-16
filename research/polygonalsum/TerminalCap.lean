import TerminalResidues
import Capacity

/-!
# Practical summands at the terminal periods

The exponent of two can drop all the way down to one in the practical
summand. Keep its exact divisor sum and scale the divisors of 3^4.
-/
namespace PentagonalTail
namespace Terminal
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

theorem den_pos (a : ℕ) : 0 < den a := by unfold den; positivity

theorem dyadic_sum (a : ℕ) : (∑ d ∈ (2^a : ℕ).divisors, d) = 2^(a+1)-1 := by
  have h (n : ℕ) : (∑ i ∈ Finset.range (n+1), 2^i) + 1 = 2*2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega
  rw [Nat.sum_divisors_prime_pow Nat.prime_two,pow_succ']
  exact Nat.eq_sub_of_add_eq (h a)

theorem ternary_sum {b : ℕ} (hb : 4 ≤ b) :
    121*3^b ≤ 81*(∑ d ∈ (3^b : ℕ).divisors,d) := by
  have h : (∑ d ∈ (3^4 : ℕ).divisors,d) = 121 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have he : 3^(b-4)*3^4 = (3:ℕ)^b := by rw [← pow_add, Nat.sub_add_cancel hb]
  have hs := sigma_mul_lower (3^(b-4)) (3^4) (by positivity) (by decide)
  rw [he,h] at hs
  have ht := Nat.mul_le_mul_left 81 hs
  rw [show 81*(3^(b-4)*121) = 121*3^b by
    calc
      _ = 121*(3^(b-4)*3^4) := by ring
      _ = _ := by rw [he]] at ht
  exact ht

theorem sigma_bound {a b m : ℕ} (ha : 2 ≤ a) (hb : 4 ≤ b) (hm : 2*m = 2^a*3^b) :
    6*num a*m ≤ den a*(∑ d ∈ m.divisors, d) := by
  have h₂ : 2^a = 2*(2:ℕ)^(a-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have he : m = 2^(a-1)*3^b :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hm,h₂,Nat.mul_assoc])
  have hcop : Nat.Coprime (2^(a-1)) (3^b) := Nat.Coprime.pow _ _ (by decide)
  rw [he,Nat.Coprime.sum_divisors_mul hcop,dyadic_sum,
    Nat.sub_add_cancel (by omega : 1 ≤ a)]
  unfold num den
  have hs := Nat.mul_le_mul_left (6*(2^a-1)*2^(a-1)) (ternary_sum hb)
  rw [h₂] at hs ⊢
  nlinarith only [hs]

theorem from_period {n K X k a b m : ℕ} (hx : Supply n K X)
    (ha : 2 ≤ a) (hb : 4 ≤ b) (hm : 2*m = 2^a*3^b) (hu : m ≤ 4*K)
    (hr : k ≡ K+X [MOD 2*m]) (hk : polygonal k < n)
    (hsize : 2*den a*(n-polygonal k) ≤ 3*num a*(2*m)^2) :
    IsRepresentable n := by
  have he : m = 2^(a-1)*3^b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm,← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hp : IsPractical m := he.symm ▸ practical_smooth _ _ (by omega)
  have hmod : polygonal (K+X) ≡ n [MOD m] := by rw [he] at hu ⊢; exact hx _ _ hu
  obtain ⟨u,heq⟩ := (Nat.modEq_iff_dvd' hk.le).mp ((poly_mod hr).trans hmod)
  have ht := Nat.mul_le_mul_left m (sigma_bound ha hb hm)
  have hprod : 2*den a*(m*u) ≤ 2*den a*(m*(∑ d ∈ m.divisors,d)) := by
    rw [← heq]
    nlinarith only [hsize,ht]
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hprod
    (Nat.mul_pos (by decide : 0 < 2) (den_pos _))) hp.1
  have hu' : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at heq
    omega
  exact ⟨m*u,k,practical_mul hp hu' (by omega), by omega⟩

theorem forbidden {n K X a b p D : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (ha : 2 ≤ a) (ht : 4 ≤ b)
    (hp : p = 2^a*3^b) (hu : p ≤ 8*K) (hd : D ≤ K)
    (hsize : den a*K^2 ≤ num a*p^2 ∨ 2*den a*K*D ≤ num a*p^2) :
    X%p + D < p := by
  let m := 2^(a-1)*3^b
  have he : 2*m = p := by
    dsimp [m]
    rw [hp,← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hpos : 0 < p := by rw [hp]; positivity
  have hr := Nat.mod_lt X hpos
  by_contra! hle
  have h : p ≤ K+X%p := by omega
  let k := K+X%p-p
  have hk : k < K := by dsimp [k]; omega
  have hkd : K-k ≤ D := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    rw [he]
    have ht' : k ≡ K+X%p [MOD p] := (Nat.mod_eq_sub_mod h).symm
    exact ht'.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply from_period hx ha ht (he.trans hp) (by omega) hcong (hb.2.2 k hk)
  rw [he]
  rcases hsize with h₀ | h₁
  · have h₂ : 2*(n-polygonal k) ≤ 3*K^2 := by
      have hn := hb.2.1
      have ht' := twice_add K
      rw [sq]
      nlinarith only [hn,ht',Nat.sub_le n (polygonal k),Nat.zero_le K]
    nlinarith only [Nat.mul_le_mul_left (den a) h₂,h₀]
  · have h₂ := (small_from_boundary hb hk).trans (Nat.mul_le_mul_left (3*K) hkd)
    nlinarith only [Nat.mul_le_mul_left (den a) h₂,h₁]

end Terminal
end PentagonalTail
