import Close

/-!
# Practical numbers plus ordinary pentagonal numbers

This is the pentagonal case of Conjecture 13 in Somu and Tran,
On sums of practical numbers and polygonal numbers, JIS 27 (2024).
The precise largest exception in OEIS A373421 is a separate question.
-/

namespace PentagonalTail
open OMA.S_oeis_a373421

/-- A bound for the density step gives a bound for the last possible exception. -/
theorem tail_of_hits {D : ℕ} (hD : ∀ d ≥ D, Hit d) (n : ℕ)
    (hn : polygonal (max (2^200*3^67) (ratioBound*D)) < n) :
    IsRepresentable n := by
  by_contra h
  obtain ⟨K,hb⟩ := boundary_exists n (by omega)
  have hk : max (2^200*3^67) (ratioBound*D) < K := by
    by_contra! hu
    exact (not_lt_of_ge (hb.2.1.trans (pentagonal_monotone hu))) hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  obtain ⟨B,hB,hlo,hhi⟩ := last_layer h₁.le
  obtain ⟨X,d,hx,hd,hs⟩ := separated hb h hB hlo
  have hlarge : D ≤ d := le_trans
    (Nat.le_of_mul_le_mul_left ((h₂.trans hhi).le) (by decide : 0 < ratioBound)) hd
  exact hit_contradiction hb hx h hB hhi hd hs (hD d hlarge)

/-- All sufficiently large natural numbers are practical plus ordinary pentagonal. -/
theorem eventual : ∃ N : ℕ, ∀ n ≥ N, IsRepresentable n := by
  obtain ⟨D,hD⟩ := eventual_hit
  exact ⟨polygonal (max (2^200*3^67) (ratioBound*D)) + 1, fun n hn =>
    tail_of_hits hD n hn⟩

/-- The positive exceptions in A373421 form a finite set. -/
theorem finite : Set.Finite {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} := by
  obtain ⟨N,hN⟩ := eventual
  apply (Set.finite_Iio N).subset
  intro n hn
  exact lt_of_not_ge fun hu => hn.2 (hN n hu)

end PentagonalTail
