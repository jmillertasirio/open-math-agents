import Fold

/-!
Each active count increases strictly. As soon as the largest count exceeds
all present labels, each step adds at least one new label.
-/

namespace Inventory

open Finset

variable (s : List ℕ) (n : ℕ)

def N := (S s n).card

def M := (S s n).sup (C s n)

variable {s n} {i j x y : ℕ}

theorem grow (h : x ∈ S s n) : C s n x < C s (n+1) x := by
  rw [step, if_pos h]
  omega

theorem monoC (h : i ≤ j) : C s i x ≤ C s j x := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [step]; omega

theorem monoS (h : i ≤ j) : S s i ⊆ S s j := by
  intro x hx
  exact (active ..).mpr (((active ..).mp hx).trans_le (monoC h))

theorem age (h : x ∈ S s i) (hij : i ≤ j) :
    C s i x + (j-i) ≤ C s j x := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := grow (monoS hj h)
    omega

theorem strictC (h : x ∈ S s i) (hij : i < j) : C s i x < C s j x :=
  (grow h).trans_le (monoC hij)

theorem next (h : x ∈ S s n) : C s n x ∈ S s (n+1) := by
  have ne : 0 < (hits s n (C s n x)).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨h, rfl⟩⟩
  rw [active, step]
  omega

theorem reports (h : x ∈ S s (n+1)) (hn : x ∉ S s n) :
    ∃ y ∈ S s n, C s n y = x := by
  rw [active, step, if_neg hn] at h
  rw [active] at hn
  have pos : 0 < (hits s n x).card := by omega
  exact card_pos.mp pos |>.imp fun _ hy => mem_filter.mp hy

theorem bound (s : List ℕ) (n x : ℕ) : C s n x ≤ M s n := by
  by_cases h : x ∈ S s n
  · exact le_sup h
  · rw [active] at h; omega

theorem maximum (h : (S s n).Nonempty) : ∃ x ∈ S s n, C s n x = M s n := by
  obtain ⟨x, hx, he⟩ := exists_mem_eq_sup (S s n) h (C s n)
  exact ⟨x, hx, he.symm⟩

theorem increase (h : (S s n).Nonempty) : M s n < M s (n+1) := by
  obtain ⟨x, hx, he⟩ := maximum h
  rw [← he]
  exact (grow hx).trans_le (bound ..)

theorem writeMax (h : (S s n).Nonempty) : M s n ∈ S s (n+1) := by
  obtain ⟨x, hx, he⟩ := maximum h
  rw [← he]
  exact next hx

/-- Every label is positive and strictly below the current maximum. -/
structure Ready (s : List ℕ) (n : ℕ) : Prop where
  one : 1 ∈ S s n
  pos : ∀ x ∈ S s n, 0 < x
  below : ∀ x ∈ S s n, x < M s n

namespace Ready

theorem ne (h : Ready s n) : (S s n).Nonempty := ⟨1, h.one⟩

theorem fresh (h : Ready s n) : M s n ∉ S s n := fun hm => lt_irrefl _ (h.below _ hm)

theorem succ (h : Ready s n) : Ready s (n+1) := by
  refine ⟨monoS (Nat.le_succ _) h.one, ?_, ?_⟩
  · intro x hx
    by_cases old : x ∈ S s n
    · exact h.pos _ old
    obtain ⟨y, hy, rfl⟩ := reports hx old
    exact (active ..).mp hy
  · intro x hx
    refine lt_of_le_of_lt ?_ (increase h.ne)
    by_cases old : x ∈ S s n
    · exact (h.below _ old).le
    obtain ⟨y, _, rfl⟩ := reports hx old
    exact bound ..

theorem later (h : Ready s i) (hij : i ≤ j) : Ready s j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih.succ

theorem strictM (h : Ready s i) (hij : i < j) : M s i < M s j :=
  (h.later hij.le).below _ (monoS hij (writeMax h.ne))

theorem stepN (h : Ready s n) : N s n + 1 ≤ N s (n+1) := by
  have hsub : insert (M s n) (S s n) ⊆ S s (n+1) :=
    insert_subset (writeMax h.ne) (monoS (Nat.le_succ _))
  simpa only [N, card_insert_of_notMem h.fresh] using card_le_card hsub

theorem surplus (h : Ready s i) (hij : i ≤ j) : N s i + j ≤ N s j + i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => have := (h.later hj).stepN; omega

theorem gap (h : Ready s n) : N s n < M s n := by
  have sub : S s n ⊆ Ico 1 (M s n) := fun x hx => mem_Ico.mpr ⟨h.pos _ hx, h.below _ hx⟩
  have z := card_le_card sub
  rw [Nat.card_Ico] at z
  have := h.below _ h.one
  unfold N
  omega

end Ready

end Inventory
