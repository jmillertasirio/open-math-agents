import Fold

namespace Inventory

set_option maxHeartbeats 800000 in
/-- The synchronized counts for this seed break down when 10 reappears. -/
theorem ten_example :
    let xs := [10, 10, 11, 11, 12, 12]
    (run xs 10).count 1 = 0 ∧ (run xs 11).count 1 = 1 := by
  decide +kernel

-- Example from @jaykobdetar's OEIS A055174 project note (2026-12-13).
def evens : List ℕ := [1, 1, 1, 1, 2]

def model (n x : ℕ) :=
  if x = 1 then 2*n+4
  else if x = 2*n+2 then 1
  else if 0 < x ∧ x ≤ 2*n ∧ x%2 = 0 then 2*n+2-x
  else 0

def source (n x : ℕ) :=
  if x = 1 then 2*n+2
  else if x = 2*n+4 then 1
  else 2*n+2-x

def reported (n x : ℕ) : Prop :=
  x = 1 ∨ x = 2*n+4 ∨ (0 < x ∧ x ≤ 2*n ∧ x%2 = 0)

instance (n x : ℕ) : Decidable (reported n x) := by unfold reported; infer_instance

theorem model_inv (n x y : ℕ) :
    (0 < model n y ∧ model n y = x) ↔ reported n x ∧ y = source n x := by
  unfold model reported source
  split_ifs <;> omega

theorem even_hits {n : ℕ} (ih : ∀ y, C evens n y = model n y) (x : ℕ) :
    (hits evens n x).card = if reported n x then 1 else 0 := by
  have he : hits evens n x = if reported n x then {source n x} else ∅ := by
    ext y
    rw [hits, Finset.mem_filter, active, ih, model_inv]
    split <;> simp_all
  rw [he]
  split <;> simp

theorem even_count (n x : ℕ) : C evens n x = model n x := by
  induction n generalizing x with
  | zero =>
    simp [C, run, evens, model, List.count_cons]
    split_ifs <;> omega
  | succ n ih =>
    rw [step, even_hits ih, ih]
    by_cases h : reported n x
    · rw [if_pos h]
      unfold reported at h
      simp only [active, ih]
      unfold model
      split_ifs <;> omega
    · rw [if_neg h]
      unfold reported at h
      simp only [active, ih]
      unfold model
      split_ifs <;> omega

theorem even_support (n x : ℕ) :
    x ∈ run evens n ↔ x = 1 ∨ (0 < x ∧ x ≤ 2*n+2 ∧ x%2 = 0) := by
  rw [← List.count_pos_iff]
  change 0 < C evens n x ↔ _
  rw [even_count]
  unfold model
  split_ifs <;> omega

theorem skips_odd (n k : ℕ) : 2*k + 3 ∉ run evens n := by
  rw [even_support]
  omega

end Inventory
