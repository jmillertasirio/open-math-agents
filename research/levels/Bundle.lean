import Scaled

/-!
# Intervals of orders for the rounded calculation
-/

namespace Levels.Sweep

def lo (d : ℕ) := d * (if d < 334 then 4096 else 30000)
def Row (d : ℕ) := Part d (lo d) 1000000001
def Block (a b : ℕ) := ∀ d, a ≤ d → d < b → Row d

theorem merge {a b c : ℕ} (x : Block a b) (y : Block b c) : Block a c := by
  intro d u v
  rcases lt_or_ge d b with h|h
  · exact x d u h
  exact y d h v

theorem singleton {d : ℕ} (h : Row d) : Block d (d + 1) := by
  intro n u v
  have : n = d := by omega
  exact this.symm ▸ h

def run (d n : ℕ) :=
  test d (n % 65536) ((n>>>16) % 65536) ((n>>>32) % 65536)
    ((n>>>48) % 65536) (n>>>64) (lo d) 1000000001

def check (d : ℕ) : List ℕ → Bool
  | [] => true
  | n::ns => run d n && check (d + 1) ns

theorem grouped {d : ℕ} (ns : List ℕ) (h : check d ns) : Block d (d + ns.length) := by
  induction ns generalizing d with
  | nil =>
    intro j a b
    simp at b
    omega
  | cons n ns ih =>
    obtain ⟨f, g⟩ := Bool.and_eq_true_iff.mp h
    have z := merge (singleton (verified (show test d (n % 65536) ((n>>>16) % 65536) ((n>>>32) % 65536)
      ((n>>>48) % 65536) (n>>>64) (lo d) 1000000001 from f))) (ih g)
    rw [List.length_cons, ←add_assoc, add_right_comm]
    exact z

end Levels.Sweep
