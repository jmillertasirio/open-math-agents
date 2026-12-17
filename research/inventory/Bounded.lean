import Slow

/-!
An explicit deadline for another stage with two or more new labels.
-/

namespace Inventory

variable {s : List ℕ} {a b r : ℕ}

namespace Span

theorem first_tie (h : Span s a b) (hm : M s a < 2*N s a)
    (long : a + 6*(N s a+1)^2 < b) :
    ∃ i, a ≤ i ∧ i ≤ a + 6*(N s a+1)^2 ∧ ¬ Solo s i ∧
      ∀ j, a ≤ j → j < i → Solo s j := by
  classical
  obtain ⟨i, hi, hsb, hn⟩ := h.tie hm long
  have exists_tie : ∃ j, a ≤ j ∧ ¬ Solo s j := ⟨i, hi, hn⟩
  obtain ⟨ha, ht⟩ := Nat.find_spec exists_tie
  have hu := Nat.find_min' exists_tie (m := i) ⟨hi, hn⟩
  refine ⟨_, ha, hu.trans hsb, ht, ?_⟩
  intro j hj hlt
  by_contra hh
  exact Nat.find_min exists_tie hlt ⟨hj, hh⟩

theorem tail_bound (h : Span s a b) (hm : M s a < 2*N s a)
    (har : a ≤ r) (hr : r ≤ a + 6*(N s a+1)^2) (tied : ¬ Solo s r)
    (solo : ∀ j, a ≤ j → j < r → Solo s j) (hrb : r+1+N s a+2 ≤ b) :
    b - (N s a + 2) - (r+1) ≤ 2304*(N s a+1)^4 := by
  let stop := b - (N s a+2)
  have hstop : r+1 ≤ stop := by unfold stop; omega
  have hs := (h.part (show a ≤ r+1 by omega) (show stop ≤ b by unfold stop; omega)).slow
    hstop (fun j h1 h2 => h.straight har tied h1 (by unfold stop at h2; omega))
  have read := h.ready.later (show a ≤ r+1 by omega)
  have fast := (h.part le_rfl (show r ≤ b by omega)).double solo har le_rfl
  have hmax := max_cap read.ne (show a ≤ r+1 by omega)
  have hmin := bound s (r+1) 1
  exact quartic (h.linear (i := r+1) (by omega) (by omega)) (by omega) (by omega)
    read.gap (by omega) (by omega) hs

/-- With n distinct labels and maximum count below 2n, a run adding
one new label at every step has length at most 2320 (n+1)^4. -/
theorem length (h : Span s a b) (hm : M s a < 2*N s a) :
    b ≤ a + 2320*(N s a+1)^4 := by
  have pad : 6*(N s a+1)^2 + N s a + 3 ≤ 16*(N s a+1)^4 := by
    have h1 : (N s a+1)^2 ≤ (N s a+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  by_cases long : a + 6*(N s a+1)^2 < b
  · obtain ⟨i, hi, hu, ht, hsolo⟩ := h.first_tie hm long
    by_cases hb : i+1+N s a+2 ≤ b
    · have := h.tail_bound hm hi hu ht hsolo hb
      omega
    omega
  omega

end Span

theorem pair (h : Ready s a) (hm : M s a < 2*N s a) :
    ∃ i, a ≤ i ∧ i ≤ a + 2320*(N s a+1)^4 ∧ N s i + 2 ≤ N s (i+1) := by
  by_contra! hn
  let stop := a + 2320*(N s a+1)^4 + 1
  have span : Span s a stop := by
    refine ⟨h, fun i hi hstop => ?_⟩
    have := hn i hi (by unfold stop at hstop; omega)
    have := (h.later hi).stepN
    omega
  have := span.length hm
  unfold stop at this
  omega

theorem gain (h : Ready s a) (hm : M s a < 2*N s a)
    (hb : a + 2320*(N s a+1)^4 < b) :
    N s a + b < N s b + a := by
  obtain ⟨i, hi, hu, hp⟩ := pair h hm
  have := h.surplus hi
  have := (h.later (show a ≤ i+1 by omega)).surplus (show i+1 ≤ b by omega)
  omega

end Inventory
