import FixedSupport

namespace CubicResidues.Interval

open OMA.S_oeis_a123365 (cubes)
open Finset

private def firstNine : Finset ℕ := {5,11,17,23,29,41,47,53,59}

private theorem less71 (q : ℕ) (hq : q.Prime) (res : q%6=5) (h : q < 71) : q ∈ firstNine := by
  have all : ∀ r : Fin 71, (r:ℕ).Prime → (r:ℕ)%6=5 → (r:ℕ) ∈ firstNine := by decide +kernel
  exact all ⟨q,h⟩ hq res

private theorem less140 (q : ℕ) (hq : q.Prime) (res : q%6=5) (h : q < 140) : q ∈ pool := by
  have all : ∀ r : Fin 140, (r:ℕ).Prime → (r:ℕ)%6=5 → (r:ℕ) ∈ pool := by decide +kernel
  exact all ⟨q,h⟩ hq res

private theorem mass :
    (7:ℚ)/12 ≤ weight 140 * ∏ p ∈ firstNine, weight p := by
  norm_num [firstNine,weight]

/-- If there are exactly ten odd prime divisors, they all lie below 140.
The other nine already use up almost all the permitted density. -/
theorem limit {s : Finset ℕ} (eqn : s.card=10)
    (labels : ∀ p ∈ s, p.Prime ∧ p%6=5)
    (low : (∏ p ∈ s, weight p) < (7:ℚ)/12) : ∀ q ∈ s, q ∈ pool := by
  intro q hq
  obtain ⟨pr,res⟩ := labels q hq
  apply less140 q pr res
  by_contra! high
  have comp : (∏ p ∈ firstNine, weight p) ≤ ∏ p ∈ s.erase q, weight p := by
    apply compareWeights _ _ 71
    · have h : ∀ p ∈ firstNine, p < 71 := by decide +kernel
      exact h
    · intro p hp
      obtain ⟨m,miss⟩ := mem_sdiff.mp hp
      obtain ⟨prime,rem⟩ := labels p (mem_erase.mp m).2
      exact le_of_not_gt fun h => miss (less71 p prime rem h)
    · rw [card_erase_of_mem hq,eqn]
      decide +kernel
  rw [← mul_prod_erase _ weight hq] at low
  exact low.not_ge (mass.trans (mul_le_mul (weightMono high) comp
    (prod_nonneg fun p _ => weightNonneg p) (weightNonneg _)))

end CubicResidues.Interval

namespace CubicResidues

open OMA.S_oeis_a123365 (cubes)
open Finset

/-- Every nontrivial solution supported only on inert primes needs
at least twelve distinct prime divisors, with no bound on exponents. -/
theorem twelve (n : ℕ) (hn : 1 < n)
    (labels : ∀ q, q.Prime → q ∣ n → q%3=2) (hit : 3*cubes n=n+2) :
    12 ≤ n.primeFactors.card := by
  rcases inertMinimum n hn labels hit with even|odd
  · by_contra! small
    obtain ⟨div,card,size⟩ := even
    let s := n.primeFactors.erase 2
    have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,div,by omega⟩
    have cnt : s.card=10 := by dsimp [s]; rw [card_erase_of_mem two]; omega
    have ok : ∀ q ∈ s, q.Prime ∧ q%6=5 := by
      intro q hq
      obtain ⟨ne,h⟩ := mem_erase.mp hq
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      have := labels q pr hd
      have := pr.eq_two_or_odd
      exact ⟨pr,by omega⟩
    have low : (∏ q ∈ s, weight q) < (7:ℚ)/12 := by
      have a := belowThird n hn labels hit
      rw [← mul_prod_erase _ weight two,show weight 2=4/7 by norm_num [weight]] at a
      dsimp [s]
      linarith only [a]
    have sub := Interval.limit cnt ok low
    obtain ⟨ps,nd,mem,check⟩ := Interval.extract (acc:=[2]) sub
      (fun p hp => by simpa using (mem_erase.mp hp).1) (by simp) (by rw [cnt]; exact Interval.eleven)
    have eq : ps.toFinset=n.primeFactors := by
      rw [mem]
      simp [s,insert_erase two]
    exact Interval.ratioCertificate hn labels hit size ps nd eq check
  · omega

#print axioms twelve
end CubicResidues
