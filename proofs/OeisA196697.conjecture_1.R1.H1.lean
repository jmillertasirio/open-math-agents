import OMAReductions.R_OeisA196697_conjecture_1_R1

-- Step OeisA196697.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA196697.conjecture_1.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (k m : ℕ) (hk : k < n := by norm_num)
    (hm : m = 2 ^ n + 2 ^ k + 1 ∨ m = 2 ^ n + 2 ^ k - 1 ∨ m = 2 ^ n - 2 ^ k + 1 ∨ m = 2 ^ n - 2 ^ k - 1 := by norm_num)
    (hp : m.Prime := by norm_num) :
    0 < OeisA196697.a n := by
  unfold OeisA196697.a
  dsimp only
  apply Finset.card_pos.2
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hp⟩⟩
  rcases hm with h | h | h | h <;> simp [h]

theorem OMA.solution : OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 0 2, q 0 2, q 1 11, q 1 19, q 1 31, q 1 67, q 1 131, q 1 257, q 1 509, q 1 1021,
    q 2 2053, q 1 4099, q 1 8191, q 1 16381, q 1 32771, q 1 65539, q 1 131071, q 1 262147,
    q 1 524287, q 1 1048573, q 3 2097143, q 1 4194301]
