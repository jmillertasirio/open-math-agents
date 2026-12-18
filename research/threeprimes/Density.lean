import Sieve

namespace ThreePrimes

open Finset

def Candidate (s : ℕ) : Prop := 3 < s ∧ s % 12 ≠ 0 ∧ s % 12 ≠ 4

def Covered (s : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p ∣ s-2 ∧ q ∣ s-2

theorem covered_tail (law : Laws) {s : ℕ} (hc : Candidate s) (h : Covered s) :
    FiniteExceptions s := by
  obtain ⟨p,q,hp,hq,hp',hneq,hpD,hqD⟩ := h
  obtain ⟨hs,hs0,hs4⟩ := hc
  have hpq := (Nat.coprime_primes hp hq).mpr hneq.ne
  have hd := hpq.mul_dvd_of_dvd_of_dvd hpD hqD
  by_cases he : (s-2)%2 = 1
  · have := odd_sides law (b := s-2) (by omega) (Nat.odd_iff.mpr he) hp hq hneq.ne hd
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ s)] at this
  let a := (s-2)/2
  have ha : 2*a+2 = s := by dsimp [a]; omega
  have h2 : (p*q).Coprime 2 := ((Nat.coprime_primes hp Nat.prime_two).mpr
    (by omega)).mul_left ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega))
  have hd' : p*q ∣ a := h2.dvd_of_dvd_mul_left (by rwa [show 2*a = s-2 by omega])
  rw [← ha]
  by_cases ha' : a%2 = 0
  · have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha'
    apply even_sides law (by omega) hp hq (by omega) (by omega) hneq.ne
    rw [mul_assoc]
    exact h2.symm.mul_dvd_of_dvd_of_dvd h2a hd'
  have h3 : (p*q).Coprime 3 := ((Nat.coprime_primes hp Nat.prime_three).mpr
    (by omega)).mul_left ((Nat.coprime_primes hq Nat.prime_three).mpr (by omega))
  apply triple_odd law (by omega) (Nat.odd_iff.mpr (by omega)) hp hq (by omega) (by omega) hneq.ne
  rw [mul_assoc]
  exact h3.symm.mul_dvd_of_dvd_of_dvd (by omega) hd'

theorem hits_block {s X : ℕ} {t : Finset ℕ} (h : s ∈ range X) (hs : 3 < s)
    (ht : ∀ p ∈ t, Nat.Prime p) (hmiss : s ∉ skipped (∏ p ∈ t, p) X) :
    ∃ p ∈ t, p ∣ s-2 := by
  by_contra! hn
  exact hmiss (mem_filter.mpr ⟨h,hs,Nat.Coprime.prod_left
    (fun p hp => (ht p hp).coprime_iff_not_dvd.mpr (hn p hp))⟩)

open scoped Classical in
/-- Every positive tolerance 1/k works for the fraction of side counts missed
by our two blocks of primes, independently of the local theorem. -/
theorem almost_covered (k : ℕ) :
    ∃ N, ∀ X ≥ N, k * #{s ∈ range X | 3 < s ∧ ¬ Covered s} ≤ X := by
  classical
  obtain ⟨t,ht,ht'⟩ := thin_block (4*k) 5
  obtain ⟨u,hu,hu'⟩ := thin_block (4*k) (t.sup id+1)
  let P := ∏ p ∈ t, p
  let Q := ∏ q ∈ u, q
  have hp : 0 < P := prod_pos fun p h => (ht p h).1.pos
  have hq : 0 < Q := prod_pos fun q h => (hu q h).1.pos
  refine ⟨max P Q,?_⟩
  intro X hx
  have hsub : {s ∈ range X | 3 < s ∧ ¬ Covered s} ⊆ skipped P X ∪ skipped Q X := by
    intro s hs
    obtain ⟨hx',hs',hno⟩ := mem_filter.mp hs
    by_contra h
    rw [mem_union,not_or] at h
    obtain ⟨p,hpt,hd⟩ := hits_block hx' hs' (fun p hp => (ht p hp).1) h.1
    obtain ⟨q,hqu,hd'⟩ := hits_block hx' hs' (fun q hq => (hu q hq).1) h.2
    have hl : p ≤ t.sup id := le_sup (f := id) hpt
    exact hno ⟨p,q,(ht p hpt).1,(hu q hqu).1,(ht p hpt).2,
      lt_of_le_of_lt hl (hu q hqu).2,hd,hd'⟩
  have h1 := skipped_small hp (le_trans (le_max_left _ _) hx) ht'
  have h2 := skipped_small hq (le_trans (le_max_right _ _) hx) hu'
  apply le_trans (Nat.mul_le_mul_left k ((card_le_card hsub).trans (card_union_le _ _)))
  linarith

open scoped Classical in
/-- Among s < X, the candidates in Conjecture 13 that fail its conclusion
have natural density zero, assuming the local theorem. -/
theorem almost_all (law : Laws) (k : ℕ) :
    ∃ N, ∀ X ≥ N, k * #{s ∈ range X | Candidate s ∧ ¬ FiniteExceptions s} ≤ X := by
  classical
  obtain ⟨N,hN⟩ := almost_covered k
  refine ⟨N,fun X hx => le_trans (Nat.mul_le_mul_left k (card_le_card ?_)) (hN X hx)⟩
  intro s hs
  obtain ⟨hs,hc,hno⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,hc.1,fun h => hno (covered_tail law hc h)⟩

open scoped Classical in
theorem candidates_many {X : ℕ} (hx : 12 ≤ X) :
    X ≤ 4 * #{s ∈ range X | Candidate s} := by
  classical
  have h : X/3 ≤ #{s ∈ range X | Candidate s} := by
    rw [← card_range (X/3)]
    apply card_le_card_of_injOn (fun i => 2*i+5)
    · intro i hi
      have := mem_range.mp hi
      rw [mem_coe,mem_filter,mem_range]
      change 2*i+5 < X ∧ Candidate (2*i+5)
      unfold Candidate
      omega
    intro i _ j _ h
    change 2*i+5 = 2*j+5 at h
    omega
  omega

open scoped Classical in
/-- Relative density with the denominator restricted to the conjectured side counts. -/
theorem relative (law : Laws) (k : ℕ) :
    ∃ N, ∀ X ≥ N, k * #{s ∈ range X | Candidate s ∧ ¬ FiniteExceptions s}
      ≤ #{s ∈ range X | Candidate s} := by
  obtain ⟨N,hN⟩ := almost_all law (4*k)
  refine ⟨max 12 N,?_⟩
  intro X hx
  have h := (hN X ((le_max_right _ _).trans hx)).trans
    (candidates_many ((le_max_left _ _).trans hx))
  rw [mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end ThreePrimes
