import JoinEvenHigher
import JoinEvenSquare
import JoinOddPair

namespace CubicResidues

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1

/-- The two independent even cases discharge their merged parent together. -/
theorem evenExponents : OMA.R_oeis_a123365_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1.main
    OMA.solutionEvenSquare OMA.solutionEvenHigher

/-- The entire mixed branch with exactly two distinct inert primes. -/
theorem twoInert : OMA.R_oeis_a123365_R1_H2_R1.H1 :=
  OMA.R_oeis_a123365_R1_H2_R1_H1_R1.main evenExponents OMA.solutionOddPair

/-- Any nontrivial solution of the mixed equation needs at least three
distinct primes in the inert cofactor. -/
theorem mixedMinimum (p b : ℕ) (hp : p.Prime) (hp3 : p%3=1) (hb : 1 < b)
    (labels : ∀ q, q.Prime → q ∣ b → q%3=2) (eqn : (p+2)*cubes b=p*b+2) :
    3 ≤ b.primeFactors.card ∧ Odd b ∧
    ∀ q ∈ b.primeFactors, q%6=5 ∧ q^2 ∣ b ∧ p+3 ≤ 2*q := by
  have factor := OMA.R_oeis_a123365_R1_H2_R1.restrictions p b hp hp3 hb labels eqn
  have seven := prime_ge_seven _ hp hp3
  have odd : Odd b := by
    by_contra hn
    have div : 2 ∣ b := by rw [Nat.odd_iff] at hn; omega
    have limit := (factor 2 Nat.prime_two div).2
    omega
  have remn : ∀ q : ℕ, q.Prime → q ∣ b → q%3=2 ∧ q^2 ∣ b ∧ p < 2*q :=
    fun q hq hd => ⟨labels q hq hd, factor q hq hd⟩
  have nontriv := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ b)).mp
    (OMA.R_oeis_a123365_R1_H2_R1.notPrimePower p b hp hp3 hb labels eqn)
  have count : 1 < b.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr nontriv
  have exc : b.primeFactors.card ≠ 2 := fun two => twoInert p b hp hp3 hb odd remn two eqn
  refine ⟨by omega,odd,?_⟩
  intro q hq
  obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨res,pow,bd⟩ := remn q pr div
  have := pr.eq_two_or_odd
  exact ⟨by omega,pow,by omega⟩

#print axioms twoInert
#print axioms mixedMinimum

end CubicResidues
