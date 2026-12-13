import SieveCost
import Comparison

namespace CubicResidues

open Finset

def roster (B : ℕ) : ℕ → ℕ → Finset ℕ
  | 0,n => if passes B (6*n+5) then {6*n+5} else ∅
  | d+1,n => roster B d n ∪ roster B d (n+2^d)

theorem memRoster (B d n p : ℕ) :
    p ∈ roster B d n ↔ ∃ i : ℕ, n ≤ i ∧ i < n+2^d ∧ p=6*i+5 ∧ passes B p=true := by
  induction d generalizing n with
  | zero =>
    rw [roster,pow_zero]
    by_cases h : passes B (6*n+5)=true
    · rw [if_pos h,mem_singleton]
      constructor
      · rintro rfl
        exact ⟨n,le_rfl,by omega,rfl,h⟩
      · rintro ⟨i,lo,hi,eq,_⟩
        omega
    · rw [if_neg h]
      constructor
      · simp
      · rintro ⟨i,lo,hi,rfl,pass⟩
        rw [show i=n by omega] at pass
        contradiction
  | succ d ih =>
    rw [roster,mem_union,ih,ih,pow_succ]
    constructor
    · rintro (⟨i,lo,hi,val,t⟩|⟨i,lo,hi,val,t⟩) <;> exact ⟨i,by omega,by omega,val,t⟩
    · rintro ⟨i,lo,hi,val,t⟩
      by_cases h : i<n+2^d
      · exact Or.inl ⟨i,lo,h,val,t⟩
      · exact Or.inr ⟨i,by omega,by omega,val,t⟩

theorem evaluate (B d n : ℕ) :
    tally B d n = ((roster B d n).card,
      ∏ p ∈ roster B d n, p^2, ∏ p ∈ roster B d n, (p^2+p+1)) := by
  induction d generalizing n with
  | zero => by_cases h : passes B (6*n+5)=true <;> simp [tally,roster,h,pow_two]
  | succ d ih =>
    have disj : Disjoint (roster B d n) (roster B d (n+2^d)) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨i,_,hi,eq,_⟩ := (memRoster _ _ _ _).mp hp
      obtain ⟨j,hj,_,eq',_⟩ := (memRoster _ _ _ _).mp hp'
      omega
    simp only [tally,roster,ih,card_union_of_disjoint disj,prod_union disj]

theorem initialSegment (B d : ℕ) (size : B ≤ 6*2^d+5) (s : Finset ℕ)
    (ok : ∀ p ∈ s, p.Prime ∧ p%6=5) :
    (∀ p ∈ roster B d 0, p<B) ∧ (∀ p ∈ s \ roster B d 0, B ≤ p) := by
  constructor
  · intro p hp
    obtain ⟨_,_,_,_,t⟩ := (memRoster _ _ _ _).mp hp
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.1
  · intro p hp
    obtain ⟨mem,missing⟩ := mem_sdiff.mp hp
    obtain ⟨pr,res⟩ := ok p mem
    by_contra! bad
    have cop := pr.coprime_factorial_of_lt
      (show min (p-1) 736 < p by omega)
    apply missing
    rw [memRoster]
    refine ⟨p/6,by omega,by omega,by omega,?_⟩
    simp [passes,bad,cop.gcd_eq_one]

theorem checkedProduct (B d a b : ℕ) (positive : 0 < b)
    (cert : a*(tally B d 0).2.2 < b*(tally B d 0).2.1) :
    (a:ℚ)/b < ∏ p ∈ roster B d 0, weight p := by
  rw [evaluate] at cert
  change a*(∏ p ∈ roster B d 0, (p^2+p+1)) < b*(∏ p ∈ roster B d 0, p^2) at cert
  unfold weight
  rw [prod_div_distrib,div_lt_div_iff₀ (by positivity)
    (prod_pos (fun p _ => by positivity)),mul_comm _ (b:ℚ)]
  exact_mod_cast cert

/-- The computed support bounds use all admissible primes in increasing order.
The same estimates hold when any of those primes are replaced by larger ones. -/
theorem threshold (B d a b : ℕ) (bp : 1 ≤ B) (size : B ≤ 6*2^d+5) (pos : 0 < b)
    (cert : a*(tally B d 0).2.2 < b*(tally B d 0).2.1)
    (s : Finset ℕ) (ok : ∀ p ∈ s, p.Prime ∧ p%6=5)
    (test : (∏ p ∈ s, weight p) ≤ (a:ℚ)/b) :
    (tally B d 0).1 < s.card ∧ B^2*(tally B d 0).2.1 ≤ ∏ p ∈ s, p^2 := by
  obtain ⟨lt,ge⟩ := initialSegment B d size s ok
  have card : (roster B d 0).card < s.card := by
    by_contra! h
    exact not_lt_of_ge (le_trans (compareWeights s _ B lt ge h) test)
      (checkedProduct B d a b pos cert)
  rw [evaluate]
  exact ⟨card,compareSize s _ B bp lt ge card⟩

end CubicResidues
