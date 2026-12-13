import PrimeRange

namespace CubicResidues
open Finset
open OMA.S_oeis_a123365 (cubes)

/-- A counterexample supported entirely on primes 2 modulo 3 has at
least eleven distinct prime divisors. In the odd case at least 22,385
distinct primes are necessary. The bounds on n are checked using the
products of the squares of the primes, with no logarithmic approximation. -/
theorem inertMinimum (n : ℕ) (hn : 1 < n)
    (labels : ∀ p, p.Prime → p ∣ n → p%3=2) (hit : 3*cubes n=n+2) :
    (2 ∣ n ∧ 11 ≤ n.primeFactors.card ∧ 10^29 < n) ∨
    (Odd n ∧ 22385 ≤ n.primeFactors.card ∧ 10^235271 < n) := by
  have low := belowThird n hn labels hit
  have sq (p : ℕ) (mem : p ∈ n.primeFactors) (odd : p ≠ 2) :
      p^2 ≤ p^n.factorization p := by
    obtain ⟨pr,hd,hz⟩ := Nat.mem_primeFactors.mp mem
    have e := (pr.pow_dvd_iff_le_factorization hz).mp (needSquare n hn labels hit p pr odd hd)
    exact Nat.pow_le_pow_right pr.pos e
  have eligible (p : ℕ) (mem : p ∈ n.primeFactors) (odd : p ≠ 2) :
      p.Prime ∧ p%6=5 := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp mem
    have res := labels _ pr hd
    have := pr.eq_two_or_odd
    exact ⟨pr,by omega⟩
  have eqn := Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  by_cases two : 2 ∣ n
  · left
    let s := n.primeFactors.erase 2
    have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,by omega⟩
    have eligible' (p : ℕ) (h : p ∈ s) : p.Prime ∧ p%6=5 :=
      eligible p (mem_erase.mp h).2 (mem_erase.mp h).1
    have mass : (∏ p ∈ s, weight p) ≤ (7:ℚ)/12 := by
      rw [← mul_prod_erase _ weight mem] at low
      rw [show weight 2=4/7 by norm_num [weight]] at low
      dsimp [s]
      linarith only [low]
    obtain ⟨len,prod⟩ := threshold 71 4 7 12 (by decide) (by decide) (by decide)
      shortCertificate.2.1 s eligible' mass
    rw [shortCertificate.1] at len
    have cnt : s.card=n.primeFactors.card-1 := card_erase_of_mem mem
    have sz : 2*(∏ p ∈ s, p^2) ≤ n := by
      have h2 : 2^1 ∣ n := by simpa using two
      have one := (Nat.prime_two.pow_dvd_iff_le_factorization (show n≠0 by omega)).mp h2
      rw [← mul_prod_erase _ (fun p => p^n.factorization p) mem] at eqn
      apply le_trans _ eqn.ge
      apply Nat.mul_le_mul
      · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) one
      · exact prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p h => sq p (mem_erase.mp h).2 (mem_erase.mp h).1)
    refine ⟨two,by omega,lt_of_lt_of_le shortCertificate.2.2 ?_⟩
    rw [mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ prod) sz
  · right
    have ok (p : ℕ) (mem : p ∈ n.primeFactors) : p ≠ 2 := by
      rintro rfl
      exact two (Nat.mem_primeFactors.mp mem).2.1
    obtain ⟨len,prod⟩ := threshold 542063 17 1 3 (by decide) (by decide) (by decide)
      (by rw [one_mul]; exact longCertificate.2.1) n.primeFactors
      (fun p h => eligible p h (ok p h)) (by simpa using low.le)
    rw [longCertificate.1] at len
    have sz : (∏ p ∈ n.primeFactors, p^2) ≤ n := by
      apply le_trans _ eqn.ge
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => sq p h (ok p h))
    exact ⟨Nat.odd_iff.mpr (by omega), len, lt_of_lt_of_le longCertificate.2.2 (prod.trans sz)⟩

#print axioms inertMinimum

end CubicResidues
