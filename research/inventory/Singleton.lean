import Rename
import Scale

/-!
Every positive singleton crosses its initial label and enters the
regime where the growth theorem applies. A record can fail to give
a new label only when it is the initial label itself.
-/

namespace Inventory

open Finset

variable {p i a t k : ℕ}

theorem singleton_label (hp : 0 < p) {x : ℕ} (h : x ∈ S [p] i) :
    0 < x ∧ (x = p ∨ x < M [p] i) := by
  induction i with
  | zero => simp [S, run] at h; subst x; exact ⟨hp, Or.inl rfl⟩
  | succ i ih =>
    have hi := increase (singleton_ne p i)
    by_cases hx : x ∈ S [p] i
    · obtain ⟨hx', he | hm⟩ := ih hx
      · exact ⟨hx', Or.inl he⟩
      exact ⟨hx', Or.inr (hm.trans hi)⟩
    obtain ⟨y, hy, rfl⟩ := reports h hx
    exact ⟨(active ..).mp hy, Or.inr ((bound ..).trans_lt hi)⟩

theorem prepared (hp : 0 < p) (hi : 0 < i) (hm : p < M [p] i) : Ready [p] i := by
  refine ⟨?_, fun x hx => (singleton_label hp hx).1, ?_⟩
  · have h := next (singleton_present p 0)
    have he : C [p] 0 p = 1 := by simp [C, run]
    rw [he] at h
    exact monoS hi h
  · intro x hx
    rcases (singleton_label hp hx).2 with he | he
    · exact he.symm ▸ hm
    exact he

theorem before_after (hp : 0 < p) (i : ℕ) :
    N [p] i + (if p < M [p] i then 1 else 0) + 1 ≤
    N [p] (i+1) + (if p < M [p] (i+1) then 1 else 0) := by
  have inc := increase (singleton_ne p i)
  by_cases he : M [p] i = p
  · have h : N [p] i ≤ N [p] (i+1) := card_le_card (monoS (Nat.le_succ _))
    split_ifs <;> omega
  have hn : M [p] i ∉ S [p] i := by
    intro hx
    exact (singleton_label hp hx).2.elim he (lt_irrefl _)
  have h := card_le_card (insert_subset (writeMax (singleton_ne p i)) (monoS (Nat.le_succ _)))
  rw [card_insert_of_notMem hn, ← N, ← N] at h
  split_ifs <;> omega

theorem room (hp : 0 < p) (ha : 7 ≤ a) (hl : 12 ≤ p) :
    a+3 ≤ N [p] a := by
  suffices a+4 ≤ N [p] a + (if p < M [p] a then 1 else 0) by split at this <;> omega
  induction a, ha using Nat.le_induction with
  | base => rw [large_seed hl]; omega
  | succ i _ ih => have := before_after hp i; omega

set_option maxHeartbeats 1600000 in
theorem small_seed (hp : 0 < p) (hl : p < 12) : 10 ≤ N [p] 8 ∧ p < M [p] 8 := by
  interval_cases p <;> decide +kernel

theorem initial (hp : 0 < p) (ha : 8 ≤ a) (hpa : p ≤ a) :
    Ready [p] a ∧ a+2 ≤ N [p] a := by
  refine ⟨prepared hp (by omega) (hpa.trans_lt (singleton_max p a)), ?_⟩
  rcases lt_or_ge p 12 with hl | hl
  · obtain ⟨hn, hm⟩ := small_seed hp hl
    have := (prepared hp (by decide) hm).surplus ha
    omega
  have := room hp (by omega : 7 ≤ a) hl
  omega

theorem start_max (p : ℕ) : M [p] 0 = 1 := by
  simp [M, S, C, run]

/-- Quantitative growth, for every positive singleton and every k. -/
theorem all_seeds (hp : 0 < p)
    (ht : (16*(max 8 p+3))^(4^k) ≤ 16*t) : t+2+k ≤ N [p] t := by
  obtain ⟨hr, hn⟩ := initial hp (le_max_left 8 p) (le_max_right 8 p)
  exact rate hr (by rw [start_max]; decide) hn ht

/-- Infinitely many stages add at least two labels, for every positive start. -/
theorem every_start (hp : 0 < p) (n : ℕ) :
    ∃ i ≥ n, N [p] i + 2 ≤ N [p] (i+1) := by
  obtain ⟨hr, hn⟩ := initial hp (le_max_left 8 p) (le_max_right 8 p)
  exact infinitely_many_pairs hr (by rw [start_max]; decide) hn n

end Inventory
