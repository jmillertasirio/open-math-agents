import OMAReductions.R_OeisA218656_conjecture_1_R1

-- Step OeisA218656.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA218656.conjecture_1.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (x : ℕ) (h1 : 1 ≤ x := by norm_num) (h2 : x ≤ n := by norm_num)
    (hp : Nat.Prime (x ^ 4 + (2 * n + 1 - x) ^ 4) := by norm_num) :
    0 < OeisA218656.a n := by
  unfold OeisA218656.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩, by rw [if_pos hp]; norm_num⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 1, q 1, q 1, q 2, q 2, q 2, q 4, q 1, q 2, q 1, q 3, q 1, q 4, q 1, q 6, q 7, q 1, q 3,
    q 2, q 3, q 2, q 8, q 1, q 1, q 2, q 2, q 1, q 1, q 2, q 2, q 2, q 7, q 8, q 11, q 3, q 2, q 1,
    q 5, q 3, q 1, q 1, q 13, q 2, q 1, q 1, q 2, q 8, q 6, q 2, q 3, q 3, q 4, q 1, q 3, q 5, q 3,
    q 14, q 7, q 1, q 3]
