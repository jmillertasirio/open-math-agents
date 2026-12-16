import Band

open OMA.S_oeis_a222603

namespace PracticalTree

/-- The two hypotheses describe finite lists of practical numbers,
with an eventual bound for the first and only unboundedly many
successful scales for the second. -/
theorem connected
    (bound : ∃ K, ∀ k : ℕ, K ≤ k → Budget k)
    (cross : ∀ K : ℕ, ∃ k, K ≤ k ∧ Mix k) :
    ∀ x y : ℕ, IsPractical x → IsPractical y → H.Reachable x y := by
  obtain ⟨K,test⟩ := bound
  intro x y px py
  obtain ⟨k,big,mix⟩ := cross (K+x+y+1)
  have : k ≤ k^2 := Nat.le_self_pow (by decide) _
  exact prefix_connected (test k (by omega)) mix px py (by omega) (by omega)

end PracticalTree
