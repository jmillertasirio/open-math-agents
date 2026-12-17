import Bounded

/-!
Iterate a fourth-power bound on the *size* at the next increase in surplus.
The resulting lower bound is logarithmic in the logarithm of the stage number.
-/

namespace Inventory

variable {s : List ℕ} {a g b k : ℕ}

theorem tiny (h : Ready s a) (hg : M s 0 < g) (hn : a+g ≤ N s a) :
    M s a < 2*N s a := by
  have := max_cap h.ne (Nat.zero_le a)
  omega

/-- Do not require that the first increase is small. If it is larger
than necessary, the next few steps of induction can use the same stage. -/
theorem advance (h : Ready s a) (hg : M s 0 < g) (hn : a+g ≤ N s a) :
    ∃ j, Ready s j ∧ j+(g+1) ≤ N s j ∧ j+(g+1)+1 ≤ 4096*(a+g+1)^4 := by
  have hx : a + g + 1 ≤ (a+g+1)^4 := Nat.le_self_pow (by decide) _
  have hy : 1 ≤ a + g + 1 := by omega
  rcases hn.eq_or_lt with he|he
  · obtain ⟨i, hi, hi', hm⟩ := pair h (tiny h hg hn)
    have := h.surplus hi
    rw [← he] at hi'
    exact ⟨i+1, h.later (by omega), by omega, by omega⟩
  exact ⟨a, h, by omega, by omega⟩

theorem milestone (h : Ready s a) (hg : M s 0 < g) (hn : a+g ≤ N s a) (k : ℕ) :
    ∃ j, Ready s j ∧ j+(g+k) ≤ N s j ∧
      16*(j+(g+k)+1) ≤ (16*(a+g+1))^(4^k) := by
  induction k with
  | zero => exact ⟨a, h, by simpa, by simp⟩
  | succ k ih =>
    obtain ⟨i, hi, hm, hs⟩ := ih
    obtain ⟨j, hj, hu, ht⟩ := advance hi (show M s 0 < g+k by omega) hm
    refine ⟨j, hj, by omega, ?_⟩
    rw [pow_succ 4, pow_mul, ← add_assoc g k]
    calc
      _ ≤ 16*(4096*(i+(g+k)+1)^4) := Nat.mul_le_mul_left 16 ht
      _ = (16*(i+(g+k)+1))^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hs _

theorem rate (h : Ready s a) (hg : M s 0 < g) (hn : a+g ≤ N s a)
    (hb : (16*(a+g+1))^(4^k) ≤ 16*b) :
    b+g+k ≤ N s b := by
  obtain ⟨j, hj, hu, ht⟩ := milestone h hg hn k
  have := hj.surplus (show j ≤ b by omega)
  omega

theorem infinitely_many_pairs (h : Ready s a) (hg : M s 0 < g) (hn : a+g ≤ N s a)
    (start : ℕ) : ∃ i ≥ start, N s i + 2 ≤ N s (i+1) := by
  let j := max a start
  have ha : a ≤ j := le_max_left _ _
  have hs : start ≤ j := le_max_right _ _
  have hn' : j + g ≤ N s j := by have := h.surplus ha; omega
  have hj := h.later ha
  obtain ⟨i, hi, _, hp⟩ := pair hj (tiny hj hg hn')
  exact ⟨i, hs.trans hi, hp⟩

end Inventory
