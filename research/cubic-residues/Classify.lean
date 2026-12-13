import Support

/-!
Consequences for the conjecture on the number of cubes modulo k.
The case split in classify follows OMA.R_oeis_a123365_R1.main_of
from Left to Solve. Here the assumptions apply only to the single
input k, so a bound on k or on its number of prime divisors is allowed.
-/

namespace CubicResidues

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1
open Finset

def Expected (k : ℕ) : Prop := k=1 ∨ k.Prime ∧ k%6=1

theorem classify (k : ℕ)
    (h1 : 1 < k → (∀ q, q.Prime → q ∣ k → q%3=2) → 3*cubes k ≠ k+2)
    (h2 : ∀ p m, k=p*m → p.Prime → p%3=1 → 1 < m →
      (∀ q, q.Prime → q ∣ m → q%3=2) → (p+2)*cubes m ≠ p*m+2) :
    (1 ≤ k ∧ 3*cubes k=k+2) ↔ Expected k := by
  unfold Expected
  constructor
  · rintro ⟨hk1, heq⟩
    by_contra hne
    push Not at hne
    have hk2 : 1 < k := by omega
    have hk3 : k % 3 = 1 := by omega
    by_cases hall : ∀ q, q.Prime → q ∣ k → q % 3 = 2
    · exact h1 hk2 hall heq
    push Not at hall
    obtain ⟨p, hp, hpk, hp2⟩ := hall
    have hp3 := prime_mod_three p k hp hpk hk3 hp2
    have hp7 := prime_ge_seven p hp hp3
    obtain ⟨e, m, he, hm, rfl, hcop⟩ := split_pow p k hp (by omega) hpk
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        simp at hk1
      · exact h
    rw [L3_cubes_mul _ _ hcop] at heq
    have hcm := L2_cubes_le m hm0
    rcases Nat.lt_or_ge e 2 with he1 | he2
    · obtain rfl : e = 1 := by omega
      rw [pow_one] at heq hk3 hpk hne
      have hcp := cubes_prime p hp hp3
      have heq' : (p + 2) * cubes m = p * m + 2 := by nlinarith
      rcases Nat.lt_or_ge 1 m with hm1 | hm1
      · by_cases hall2 : ∀ q, q.Prime → q ∣ m → q % 3 = 2
        · exact h2 p m (by rw [pow_one]) hp hp3 hm1 hall2 heq'
        push Not at hall2
        obtain ⟨q, hq, hqm, hq2⟩ := hall2
        have hq3 := prime_mod_three q (p * m) hq (Dvd.dvd.mul_left hqm p) hk3 hq2
        have hq7 := prime_ge_seven q hq hq3
        obtain ⟨f, n, hf, hn, rfl, hcop2⟩ := split_pow q m hq (by omega) hqm
        have hn0 : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            simp at hm0
          · exact h
        rw [L3_cubes_mul _ _ hcop2] at heq'
        have hcq := cubes_pp_le' q f hq hq3 hf
        have hcn := L2_cubes_le n hn0
        have hQ : 7 ≤ q ^ f := le_trans hq7 (by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ f := Nat.pow_le_pow_right hq.pos hf)
        generalize q ^ f = Q at hcq hQ heq'
        generalize cubes Q = a at hcq heq'
        generalize cubes n = b at hcn heq'
        have h2 : (p + 2) * (3 * a) * b ≤ (p + 2) * (Q + 2) * n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcq) hcn
        have h3' : (p + 2) * (Q + 2) ≤ 3 * (p * Q) := by nlinarith
        have h4 : (p + 2) * (Q + 2) * n ≤ 3 * (p * Q) * n := Nat.mul_le_mul_right _ h3'
        nlinarith
      · obtain rfl : m = 1 := by omega
        have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        exact hne.2 (by simpa using hp) (by simp only [mul_one]; omega)
    · have hb := cubes_pp_le p e hp hp3 he2
      have : 3 * cubes (p ^ e) * cubes m ≤ p ^ e * m :=
        Nat.mul_le_mul (show 3 * cubes (p ^ e) ≤ p ^ e by omega) hcm
      nlinarith
  · rintro (rfl | ⟨hp, h6⟩)
    · exact ⟨le_rfl, by rw [L1_cubes_one]⟩
    · exact ⟨hp.one_lt.le, cubes_prime k hp (by omega)⟩


theorem mixedCount (k p m : ℕ) (form : k=p*m) (hp : p.Prime) (hp3 : p%3=1)
    (hm : 1 < m) (labels : ∀ q, q.Prime → q ∣ m → q%3=2) :
    k.primeFactors.card=m.primeFactors.card+1 := by
  have h : p ∉ m.primeFactors := by
    intro mem
    have := labels p hp (Nat.mem_primeFactors.mp mem).2.1
    omega
  rw [form,Nat.primeFactors_mul hp.ne_zero (by omega),hp.primeFactors,
    singleton_union,card_insert_of_notMem h]

/-- A123365 holds for every modulus with at most three distinct prime
divisors. There is no bound on its prime powers or its size. -/
theorem atMostThree (k : ℕ) (count : k.primeFactors.card ≤ 3) :
    (1 ≤ k ∧ 3*cubes k=k+2) ↔ k=1 ∨ k.Prime ∧ k%6=1 := by
  apply classify
  · intro hn labels hit
    rcases inertMinimum k hn labels hit with h|h <;> omega
  · intro p m form hp hp3 hm labels hit
    have := mixedCount k p m form hp hp3 hm labels
    have lower := (mixedMinimum p m hp hp3 hm labels hit).1
    omega

#print axioms atMostThree

end CubicResidues
