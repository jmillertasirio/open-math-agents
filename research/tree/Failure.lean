import PairSum

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- a is the practical part of a candidate n in the generator.
The verifier needs only a positive divisor and the displayed tests. -/
def bad (n a : ℕ) : Bool :=
  let t := pairSum a a.sqrt + 1
  let b := n/a
  decide (0 < a ∧ n%a = 0 ∧ t < b ∧ Nat.gcd b (min t b.sqrt).factorial = 1)

lemma failure {n a : ℕ} (h : bad n a) : ¬ IsPractical n := by
  unfold bad at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨pos,dv,lt,cop⟩ := h
  intro pr
  have full : IsPractical (a*(n/a)) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv)]
  exact no_large_cofactor full pos (Nat.lt_succ_of_le (pair_bound pos)) lt cop

end Cert

end PracticalTree
