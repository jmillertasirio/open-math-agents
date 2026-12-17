import Singleton
import OMAStatements.S_oeis_a055171
import OMAStatements.S_oeis_a055174
import OMAStatements.S_oeis_a055180
import OMAStatements.S_oeis_a055183

/-!
The stage lists below are the functions from the project's five statements.
All proofs work from their definitions.
-/

namespace Inventory

def Estimate (f : ℕ → List ℕ) : Prop :=
  (∀ t k, 464^(4^k) ≤ 16*t → t+12+k ≤ (f t).toFinset.card) ∧
  (∀ a, 8 ≤ a → ∃ i, a ≤ i ∧ i ≤ a + 2320*((f a).toFinset.card+1)^4 ∧
    (f i).toFinset.card + 2 ≤ (f (i+1)).toFinset.card)

set_option maxHeartbeats 2400000 in
theorem sixteen {p : ℕ} (hp : 0 < p) (hl : p ≤ 5) : 28 ≤ N [p] 16 := by
  interval_cases p <;> decide +kernel

theorem five {p : ℕ} (hp : 0 < p) (hl : p ≤ 5) : Estimate (run [p]) := by
  constructor
  · intro t k ht
    have h := (initial hp (by decide : 8 ≤ 16) (by omega)).1
    exact rate (g := 12) h (by rw [start_max]; decide) (sixteen hp hl) ht
  · intro a ha
    obtain ⟨h, hn⟩ := initial hp ha (by omega)
    exact pair h (tiny h (by rw [start_max]; decide) hn)

theorem a055171 : Estimate OMA.S_oeis_a055171.stage := by
  have he : OMA.S_oeis_a055171.stage = run [1] := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_oeis_a055171.stage, run, ih]; rfl
  rw [he]
  exact five (by decide) (by decide)

theorem a055174 : Estimate OMA.S_oeis_a055174.stage := by
  have he : OMA.S_oeis_a055174.stage = run [2] := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_oeis_a055174.stage, run, ih]; rfl
  rw [he]
  exact five (by decide) (by decide)

theorem a055177 : Estimate OMA.S_oeis_a055177.stage := by
  have he : OMA.S_oeis_a055177.stage = run [3] := by
    funext n
    exact (singleton n).symm
  rw [he]
  exact five (by decide) (by decide)

theorem a055180 : Estimate OMA.S_oeis_a055180.stage := by
  have he : OMA.S_oeis_a055180.stage = run [4] := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_oeis_a055180.stage, run, ih]; rfl
  rw [he]
  exact five (by decide) (by decide)

theorem a055183 : Estimate OMA.S_oeis_a055183.stage := by
  have he : OMA.S_oeis_a055183.stage = run [5] := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_oeis_a055183.stage, run, ih]; rfl
  rw [he]
  exact five (by decide) (by decide)

end Inventory
