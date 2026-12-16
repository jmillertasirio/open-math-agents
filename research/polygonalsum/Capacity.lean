import Indices

/-!
# Sufficient size bounds

If a smooth period is twice m, then m divides the remainder. The condition
for the multiplication lemma is automatic up to m times the sum of its divisors.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421
open OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

theorem sigma_large (a b : ℕ) (ha : 6 ≤ a) (hb : 4 ≤ b) :
    147 * (2^a * 3^b) ≤ 50 * ∑ d ∈ (2^a * 3^b : ℕ).divisors, d := by
  have hd : 5184 ∣ 2^a * 3^b := Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
  have hp : 0 < 2^a * 3^b := by positivity
  obtain ⟨t,ht⟩ := hd
  rw [Nat.mul_comm 5184] at ht
  rw [ht] at hp ⊢
  have hw : (∑ d ∈ (5184:ℕ).divisors, d) = 15367 := by
    rw [show 5184 = 2^6*3^4 by decide,
      Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow 6 4 (show Nat.Coprime 2 3 by decide)),
      Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have hh := sigma_mul_lower t 5184 (by omega) (by decide)
  rw [hw] at hh
  omega

theorem practical_congruent {n K X m k : ℕ} (hx : Supply n K X)
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = 2^a * 3^b)
    (hu : m ≤ 4*K) (hr : k ≡ K+X [MOD 2*m]) (hk : polygonal k < n)
    (hsize : 50*(n-polygonal k) ≤ 147*m^2) :
    IsRepresentable n := by
  obtain ⟨a,b,ha,hb,he⟩ := hm
  have hp : IsPractical m := he.symm ▸ practical_smooth a b (by omega)
  have hs : 147*m ≤ 50*∑ d ∈ m.divisors, d := by rw [he]; exact sigma_large _ _ ha hb
  have hmod : polygonal (K+X) ≡ n [MOD m] := by rw [he] at hu ⊢; exact hx a b hu
  obtain ⟨u,heq⟩ := (Nat.modEq_iff_dvd' hk.le).mp ((poly_mod hr).trans hmod)
  have ht := Nat.mul_le_mul_left m hs
  have hprod : 50 * (m*u) ≤ 50 * (m * ∑ d ∈ m.divisors, d) := by
    rw [← heq]
    nlinarith only [hsize,ht]
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hprod (by decide)) hp.1
  have hu' : 0 < u := by
    by_contra! h
    rw [show u=0 by omega, mul_zero] at heq
    omega
  exact ⟨m*u,k,practical_mul hp hu' (by omega), by omega⟩

theorem small_from_boundary {n K k : ℕ} (hb : Boundary n K) (hk : k < K) :
    n-polygonal k ≤ 3*K*(K-k) := by
  have hh := twice_add K
  have ht := twice_add k
  have hkn := hb.2.2 k hk
  have hn := hb.2.1
  rw [Nat.mul_sub_left_distrib]
  have h₁ : 3*K*k ≤ 3*K*K := Nat.mul_le_mul_left _ hk.le
  have h₂ : 3*K*k + 3*K*k ≤ 3*K*K + 3*k*k := by nlinarith only [sq_nonneg ((K:ℤ)-k)]
  omega

/-- The main period is so large that its least index must reach K. -/
theorem cap_main {n K X m : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n)
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = 2^a * 3^b)
    (hu : m ≤ 4*K) (hl : 5*K ≤ 7*m) :
    K + X%(2*m) < 2*m := by
  have hmpos : 0 < m := by have := hb.1; omega
  have hr := Nat.mod_lt X (show 0 < 2*m by omega)
  by_contra! hle
  let k := K + X%(2*m) - 2*m
  have hk : k < K := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    have hd : k ≡ K + X%(2*m) [MOD 2*m] := (Nat.mod_eq_sub_mod hle).symm
    exact hd.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply practical_congruent hx hm hu hcong (hb.2.2 k hk)
  have ht := twice_add K
  have hf := Nat.pow_le_pow_left hl 2
  have hn := hb.2.1
  nlinarith only [ht,hf,hn,Nat.sub_le n (polygonal k),Nat.zero_le K]

/-- For a smaller period use the distance to its next multiple. -/
theorem cap_tail {n K X m D : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n)
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = 2^a * 3^b)
    (hu : m ≤ 4*K) (hd : D ≤ K) (hsize : 50*K*D ≤ 49*m^2) :
    X%(2*m) + D < 2*m := by
  have hp : 0 < m := by obtain ⟨a,b,_,_,rfl⟩ := hm; positivity
  have hr := Nat.mod_lt X (show 0 < 2*m by omega)
  by_contra! hl
  have hle : 2*m ≤ K + X%(2*m) := by omega
  let k := K + X%(2*m) - 2*m
  have hk : k < K := by dsimp [k]; omega
  have hkd : K-k ≤ D := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    have ht : k ≡ K + X%(2*m) [MOD 2*m] := (Nat.mod_eq_sub_mod hle).symm
    exact ht.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply practical_congruent hx hm hu hcong (hb.2.2 k hk)
  have ht := (small_from_boundary hb hk).trans (Nat.mul_le_mul_left (3*K) hkd)
  nlinarith only [ht,hsize]

end PentagonalTail
