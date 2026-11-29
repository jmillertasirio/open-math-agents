import OMAReductions.R_OeisA231201_conjecture_R1

-- Step OeisA231201.conjecture.R1.H1: hypothesis H1 of reduction OeisA231201.conjecture.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it. For each n in [2, 60] some
-- x makes 2 ^ x + (n - x) prime; `norm_num` checks each witness.

theorem w {n : ℕ} (x : ℕ) (h : 0 < x ∧ 0 < n - x ∧ n = x + (n - x) ∧ (2 ^ x + (n - x)).Prime := by norm_num) :
    OeisA231201.A n := ⟨x, n - x, h⟩

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1.H1 := by
  intro n _ _
  interval_cases n
  exacts [w 1, w 2, w 1, w 2, w 1, w 4, w 3, w 2, w 1, w 2, w 1, w 6, w 3, w 2, w 1, w 2, w 1, w 4,
    w 5, w 2, w 1, w 8, w 3, w 4, w 3, w 2, w 1, w 2, w 1, w 4, w 3, w 8, w 5, w 2, w 1, w 10, w 3,
    w 2, w 1, w 2, w 1, w 6, w 5, w 2, w 1, w 4, w 3, w 4, w 11, w 2, w 1, w 20, w 3, w 4, w 3,
    w 2, w 1, w 2, w 1]
