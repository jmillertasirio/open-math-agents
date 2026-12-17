import FactorLayers
import TerminalBridge

/-!
# The final periods with a prescribed factor

A terminal period can have only two factors of two. Its half is still
at least K/32, which ensures that the smooth part can absorb c.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal
open Terminal

theorem terminal_period {n K X k a b m c : ℕ} (hc : 0 < c) (hx : Roots n K c X)
    (hsz : Supported K c) (hl : K ≤ 32*m)
    (ha : 2 ≤ a) (hb : 4 ≤ b) (hm : 2*m = c*(2^a*3^b)) (hu : m ≤ 4*K)
    (hr : k ≡ K+X [MOD 2*m]) (hk : polygonal k < n)
    (hsize : 2*den a*(n-polygonal k) ≤ 3*num a*(2*m)^2) :
    Realizes n c (K+X) := by
  let t := 2^(a-1)*3^b
  have he : 2*t = 2^a*3^b := by
    unfold t
    rw [← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have he' : m = c*t := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
    rw [hm,Nat.mul_left_comm 2 c,he])
  have ht : IsPractical t := practical_smooth _ _ (by omega)
  have hp : IsPractical m := by
    rw [he'] at hl ⊢
    exact hsz t ht (by omega)
  have hc' : 162*c ∣ m := by rw [he']; exact common (by omega) hb
  have hmod : polygonal (K+X) ≡ n [MOD m] := by rw [he'] at hu ⊢; exact hx _ _ hu
  obtain ⟨u,heq⟩ := (Nat.modEq_iff_dvd' hk.le).mp ((poly_mod hr).trans hmod)
  have hsig : 6*num a*m ≤ den a*(∑ d ∈ m.divisors, d) := by
    rw [he']
    have h := Nat.mul_le_mul_left c (sigma_bound ha hb he)
    have h' := Nat.mul_le_mul_left (den a) (sigma_mul_lower c t hc ht.1)
    nlinarith only [h,h']
  have hmul := Nat.mul_le_mul_left m hsig
  have hprod : 2*den a*(m*u) ≤ 2*den a*(m*(∑ d ∈ m.divisors,d)) := by
    rw [← heq]
    nlinarith only [hsize,hmul]
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hprod
    (Nat.mul_pos (by decide : 0 < 2) (den_pos _))) hp.1
  have hu' : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at heq
    omega
  exact ⟨m*u,k,practical_mul hp hu' (by omega),dvd_mul_of_dvd_left hc' _,by omega,
    hr.of_dvd (dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hc') _)⟩

theorem terminal_forbidden {n K X a b p D c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hl : K ≤ 16*p) (hx : Roots n K c X)
    (bad : ¬Realizes n c (K+X)) (ha : 2 ≤ a) (ht : 4 ≤ b)
    (hp : p = c*(2^a*3^b)) (hu : p ≤ 8*K) (hd : D ≤ K)
    (hsize : den a*K^2 ≤ num a*p^2 ∨ 2*den a*K*D ≤ num a*p^2) :
    X%p + D < p := by
  let m := c*(2^(a-1)*3^b)
  have he : 2*m = p := by
    dsimp [m]
    rw [hp,Nat.mul_left_comm 2 c,← Nat.mul_assoc 2,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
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
  apply terminal_period hc hx hsz (by omega) ha ht (he.trans hp) (by omega) hcong (hb.2.2 k hk)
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

theorem lower_period {k K w i j : ℕ} (hk : Bucket k) (hu : K < upper k*w)
    (hi : 1 ≤ i) (hi' : i ≤ 126) (hj : j ≤ depth k i) :
    K ≤ 16*(w*(size k i / 2^j)) := by
  have hp : upper k ≤ size k i := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have ht := (param hk (by omega : r < 126)).2.2.1
    have hm : ∀ a, num a ≤ den a := by intro a; unfold num den; omega
    have h := ht.trans (Nat.mul_le_mul_right _ (hm _))
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left h (den_pos _))
  have hle : 2^j ≤ 16 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) ((le_min_iff.mp hj).1 : j ≤ 4)
  rw [Nat.mul_left_comm,Nat.mul_comm w]
  exact hu.le.trans (Nat.mul_le_mul_right _ (hp.trans
    ((half_size hi hj).2.symm.trans_le (Nat.mul_le_mul_right _ hle))))

end Factor
end PentagonalTail
