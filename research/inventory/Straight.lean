import Fast

namespace Inventory

open Finset

variable {s : List ℕ} {a b i j r x : ℕ}

namespace Span

/-- Between consecutive records no label can occur during the span. -/
theorem no_gap_label (h : Span s a b) (hai : a ≤ i) (hib : i < b)
    (hx : x ∈ S s b) (hlt : M s i < x) : M s (i+1) ≤ x := by
  have hn : x ∉ S s (i+1) := by
    rw [h.only hai hib, mem_insert]
    exact not_or.mpr ⟨hlt.ne', fun ho => (h.ready.later hai).below _ ho |>.not_ge hlt.le⟩
  obtain ⟨k, hk, hb, hu, hv⟩ := began hib hx hn
  rw [h.only (by omega) hb, mem_insert] at hu
  have he := hu.resolve_right hv
  rw [he]
  rcases hk.eq_or_lt with heq | hlt'
  · exact le_of_eq (congrArg (M s) heq)
  exact ((h.ready.later (show a ≤ i+1 by omega)).strictM hlt').le

/-- The row of 1 visits every intervening integer after a tie. -/
theorem consecutive (h : Span s a b) (har : a ≤ r) (hr : ¬ Solo s r)
    (hrj : r < j) (hjb : j ≤ b) :
    C s j 1 + (r+1) = C s (r+1) 1 + j := by
  induction j, hrj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hi := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have ht := h.tied har (show r ≤ k by omega) (by omega) hr
    have hs := h.tied_rise (show a ≤ k by omega) (by omega) ht
    change C s (k+2) 1 + _ = _
    omega

/-- Once the tied tail starts, the records advance by one as well,
except possibly for the final N(a)+2 transitions. -/
theorem straight (h : Span s a b) (har : a ≤ r) (hr : ¬ Solo s r)
    (hri : r < i) (hib : i + N s a + 2 < b) : M s (i+1) = M s i + 1 := by
  let j := i + N s a + 1
  have hai : a ≤ i := by omega
  have hj : i < j := by unfold j; omega
  have hjb : j+1 < b := by unfold j; omega
  obtain ⟨y, hy, he⟩ := maximum (h.ready.later hai).ne
  have size := h.linear (show a ≤ j by omega) (by omega)
  have caught : M s i ≤ C s j 1 := by
    rw [← he]
    exact catch_up h.ready.one hy (by unfold j at *; omega)
  have low : C s (r+1) 1 ≤ M s i :=
    (monoC hri).trans (bound s i 1)
  have pos := h.consecutive har hr (show r < j by omega) (by omega)
  let t := r+1 + (M s i + 1 - C s (r+1) 1)
  have hrt : r < t := by unfold t; omega
  have htb : t < b := by unfold t; omega
  have heq : C s t 1 = M s i + 1 := by
    have h1 := h.consecutive har hr hrt htb.le
    unfold t at *
    omega
  have mem : M s i + 1 ∈ S s b := by
    rw [← heq]
    exact monoS htb (next (h.ready.later (show a ≤ t by omega)).one)
  exact le_antisymm (h.no_gap_label hai (by omega) mem (by omega))
    (increase (h.ready.later hai).ne)

end Span

end Inventory
