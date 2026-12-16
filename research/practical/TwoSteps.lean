import Triple

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- The divisors up to 8 sum to only 7. -/
lemma obstruction {p : ℕ} (big : 40 ≤ p) (mo : p%24 = 18)
    (five : (p+2)%5 ≠ 0) (seven : (p+2)%7 ≠ 0) : ¬ IsPractical (p+2) := by
  intro good
  obtain ⟨s,sub,eq⟩ := good.2 8 (by decide) (by omega)
  have small : s ⊆ {1,2,4} := by
    intro i hi
    have h := sub hi
    have pos := Nat.pos_of_mem_divisors h
    have dv := Nat.dvd_of_mem_divisors h
    have le : i ≤ 8 := (member_bound hi).trans_eq eq
    interval_cases i <;> first | decide | omega
  have sum := Finset.sum_le_sum_of_subset (f := id) small
  simp [eq] at sum

lemma residues {x : ℕ} (hx : 4 ≤ x) (px : IsPractical x) :
    4 ∣ x ∨ x%12 = 6 := or_iff_not_imp_left.mpr (mod_practical px hx)

/-- The pair p and p−10 brackets the midpoint p−5. The pair p+12 and
p−10 brackets p+1. At both midpoints every closer pair is excluded. -/
theorem two_steps {p : ℕ} (big : 40 ≤ p) (mo : p%24 = 18)
    (five : (p+2)%5 ≠ 0) (seven : (p+2)%7 ≠ 0)
    (good : IsPractical (p-10) ∧ IsPractical p ∧ IsPractical (p+12)) :
    q (p-6) = p ∧ a (p-6) = p ∧ q p = p+12 ∧ a p = p+12 := by
  obtain ⟨low,mid,up⟩ := good
  have first : q (p-6) = p := by
    obtain ⟨lb,ub,hx,hy⟩ := q_comp (n := p-6) mid low (by omega)
    have l := residues (by omega) hx
    have r := residues (by omega) hy
    omega
  have second : q p = p+12 := by
    obtain ⟨lb,ub,hx,hy⟩ := q_comp (n := p) up low (by omega)
    have l := residues (by omega) hx
    have r := residues (by omega) hy
    have ne : q p ≠ p+2 := fun e => obstruction big mo five seven (e ▸ hx)
    omega
  exact ⟨first,by rw [a,first,if_neg (by omega)],second,by rw [a,second,if_neg (by omega)]⟩

theorem consecutive (N : ℕ) :
    ∃ n : ℕ, N < n ∧ n % 24 = 12 ∧ q n = n+6 ∧ a n = n+6 ∧
      q (a n) = n+18 ∧ a (a n) = n+18 := by
  let p := center (term N)
  have big : N+9 ≤ term N := term_large _
  have high : term N+40 ≤ p := center_large (by omega)
  obtain ⟨mo,five,seven⟩ := center_mod N
  obtain ⟨q1,a1,q2,a2⟩ := two_steps (by omega : 40 ≤ p) mo five seven (three_practical N)
  refine ⟨p-6,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [a1,q2]; omega
  rw [a1,a2]; omega

end Runs

end PracticalOrbit
