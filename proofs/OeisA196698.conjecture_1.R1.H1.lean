import OMAReductions.R_OeisA196698_conjecture_1_R1

-- Step OeisA196698.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA196698.conjecture_1.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (k m : ℕ) (hk : k < n := by norm_num)
    (hm : m = 3 ^ n + 3 ^ k + 1 ∨ m = 3 ^ n + 3 ^ k - 1 ∨ m = 3 ^ n - 3 ^ k + 1 ∨ m = 3 ^ n - 3 ^ k - 1 := by norm_num)
    (hp : m.Prime := by norm_num) :
    0 < OeisA196698.a n := by
  unfold OeisA196698.a
  dsimp only
  apply Finset.card_pos.2
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hp⟩⟩
  rcases hm with h | h | h | h <;> simp [h]

theorem OMA.solution : OMA.R_OeisA196698_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 0 5, q 0 11, q 0 29, q 0 83, q 0 241, q 0 727, q 2 2179, q 0 6563, q 0 19681,
    q 0 59051, q 3 177173, q 4 531521, q 2 1594331, q 0 4782971]
