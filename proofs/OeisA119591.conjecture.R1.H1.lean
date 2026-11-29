import OMAReductions.R_OeisA119591_conjecture_R1

-- Step OeisA119591.conjecture.R1.H1: hypothesis H1 of reduction OeisA119591.conjecture.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it. Every n in [2, 19] has a
-- prime 2 n ^ k - 1 with k = 1, 2 or 4.

theorem w {n : ℕ} (k : ℕ) (h : 0 < k ∧ (2 * n ^ k - 1).Prime := by norm_num) :
    ∃ k > 0, (2 * n ^ k - 1).Prime := ⟨k, h⟩

theorem OMA.solution : OMA.R_OeisA119591_conjecture_R1.H1 := by
  intro n _ _
  interval_cases n
  exacts [w 1, w 1, w 1, w 4, w 1, w 1, w 2, w 1, w 1, w 2, w 1, w 2, w 4, w 1, w 1, w 2, w 2, w 1]
