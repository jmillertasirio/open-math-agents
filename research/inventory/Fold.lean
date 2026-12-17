import OMAStatements.S_oeis_a055177

/-!
Count dynamics for the exact list recurrence used in the statement.
-/

namespace Inventory

open OMA.S_oeis_a055177
open Finset

def run (seed : List ℕ) : ℕ → List ℕ
  | 0 => seed
  | n + 1 => run seed n ++ nextSegment (run seed n)

theorem singleton (n : ℕ) : run [3] n = stage n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, stage, ih]

variable (s : List ℕ) (n x : ℕ)

def S : Finset ℕ := (run s n).toFinset

def C := (run s n).count x

def hits : Finset ℕ := (S s n).filter fun y => C s n y = x

theorem active : x ∈ S s n ↔ 0 < C s n x := by
  simp [S, C, List.count_pos_iff]

-- Loop invariant as in reductions/oeis-a055171.R1.lean.
theorem unique (xs : List ℕ) : xs.eraseDups.Nodup := by
  suffices ∀ ys done : List ℕ, done.Nodup →
      (List.eraseDupsBy.loop (· == ·) ys done).Nodup from this xs [] List.nodup_nil
  intro ys
  induction ys with
  | nil => simp [List.eraseDupsBy.loop]
  | cons y ys ih =>
    intro done h
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih _ h
    · rename_i hy
      have : y ∉ done := by
        intro hm
        have hm' : done.any (y == ·) = true := List.any_eq_true.mpr ⟨y, hm, by simp⟩
        simp [hm'] at hy
      exact ih _ (List.nodup_cons.mpr ⟨this, h⟩)

theorem step :
    C s (n + 1) x = C s n x + (if x ∈ S s n then 1 else 0) + (hits s n x).card := by
  suffices aux : ∀ ys : List ℕ, ys.Nodup →
      (ys.flatMap fun y => [y, C s n y]).count x =
        (if x ∈ ys then 1 else 0) + (ys.toFinset.filter fun y => C s n y = x).card by
    have h := aux _ (unique (run s n))
    have he : (run s n).eraseDups.toFinset = S s n := by ext; simp [S]
    simp only [he, List.mem_eraseDups] at h
    change (run s (n + 1)).count x = _
    rw [run, List.count_append]
    change C s n x + _ = _
    unfold nextSegment
    rw [show (fun y => [y, (run s n).count y]) = (fun y => [y, C s n y]) from rfl]
    rw [h, add_assoc]
    simp [hits, S]
  intro ys hy
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hne, hnodup⟩ := List.nodup_cons.mp hy
    have hn : y ∉ ys.toFinset.filter fun z => C s n z = x := by simp [hne]
    rw [List.flatMap_cons, List.count_append, ih hnodup, List.toFinset_cons,
      Finset.filter_insert]
    by_cases hxy : y = x <;> by_cases hcy : C s n y = x <;>
      simp [hxy, hcy, Ne.symm, List.count_cons, hn] <;> grind

end Inventory
