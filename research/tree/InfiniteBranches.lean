import PatternChecks
import Skip

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

lemma larger (b : ℕ) : 10500 + b < target (sequence b) := by
  have l := size b
  have pos : 0 < 5*sequence b-2 := by omega
  exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (sequence b-1) pos)

lemma like_sample (b : ℕ) : Similar 10000 (target (sequence b)) (target sample) := by
  intro i hi le
  have a := size b
  have m := stable b hi le
  exact (m.sub_right (by omega) (by decide +kernel)).mul
    ((m.mul_left 5).sub_right (by omega) (by decide +kernel))

/-- The four practical vertices and their actual outgoing edges. -/
def Pattern (q : ℕ) : Prop :=
  26 < q ∧
  (∀ p, q-26 ≤ p → p < q+24 →
    (IsPractical p ↔ p = q-26 ∨ p = q-14 ∨ p = q-2 ∨ p = q)) ∧
  q+214 ≤ h (q-26) ∧ h (q-14) = q ∧ h (q-2) = q ∧ q+196 ≤ h q

lemma pattern_at (b : ℕ) : Pattern (target (sequence b)) := by
  let q := target (sequence b)
  have big : 10500+b < q := larger b
  have sample_big : 10500 < target sample := by decide +kernel
  have s : Similar 10000 q (target sample) := like_sample b
  have pos : IsPractical (q-26) ∧ IsPractical (q-14) ∧
      IsPractical (q-2) ∧ IsPractical q := four (regular b)
  obtain ⟨p26,p14,p2,p0⟩ := pos
  have sa := s.minus (show 26 ≤ q by omega) (by omega)
  have sb := s.minus (show 14 ≤ q by omega) (by omega)
  have first := late p26 (by omega) (by omega) sa skip_before
  have mid := late p14 (by omega) (by omega) sb skip_merge
  have last := late p0 (by omega) (by omega) s skip_after
  have c := (compare (p := q-14) p0 p26 (by omega)).2.2
  have d := compare (p := q-2) p0 p2 (by omega)
  change Pattern q
  refine ⟨by omega,?_,by omega,by omega,?_,by omega⟩
  · intro p low high
    constructor
    · intro hp
      let k := p-(q-26)
      have eq : q-26+k = p := by unfold k; omega
      have lt : k < 50 := by omega
      have t := List.all_eq_true.mp clear k (List.mem_range.mpr lt)
      simp only [Bool.or_eq_true,decide_eq_true_eq] at t
      rcases t with f|f
      · omega
      have bad := deficit (sa.plus k) (by omega) f
      rw [eq] at bad
      exact (bad hp).elim
    rintro (e|e|e|e)
    · exact e.symm ▸ p26
    · exact e.symm ▸ p14
    · exact e.symm ▸ p2
    exact e.symm ▸ p0
  have up := d.2.2
  have gt := d.1
  have ev := Cert.even d.2.1 (by omega)
  have eq := Cert.even p0 (by omega)
  omega

/-- Arbitrarily far out, two consecutive practical vertices jump
directly to the next one. The preceding vertex jumps over all three. -/
theorem infinitely_often (B : ℕ) : ∃ q > B, Pattern q :=
  ⟨_,by have := larger B; omega,pattern_at B⟩

theorem infinitely_many : {q | Pattern q}.Infinite :=
  Set.infinite_of_forall_exists_gt fun b => by
    obtain ⟨q,hq,p⟩ := infinitely_often b
    exact ⟨q,p,hq⟩

end Branching

end PracticalTree
