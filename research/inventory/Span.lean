import Delay

/-!
Intervals during which there is exactly one new label at each step.
All leaders remain leaders throughout such an interval.
-/

namespace Inventory

open Finset

variable {s : List ℕ} {a b i j x y : ℕ}

/-- When the terminal support is small, old rows cannot fall too far
behind even the most advanced row, as measured by a delay in stages. -/
theorem catch_up (hx : x ∈ S s a) (hy : y ∈ S s i)
    (lag : N s b - (b-a) < b-i) : C s i y ≤ C s b x := by
  by_contra! hu
  have hsub : outputs s i b y ⊆ S s b \ outputs s a b x := by
    intro z hz
    refine mem_sdiff.mpr ⟨out_subset hy hz, ?_⟩
    intro hh
    obtain ⟨p, hp, _, hpz⟩ := out_mem.mp hz
    obtain ⟨q, _, hq, hqz⟩ := out_mem.mp hh
    have := monoC (s := s) (x := y) hp
    have := monoC (s := s) (x := x) hq.le
    omega
  have := card_le_card hsub
  rw [out_card hy, missed hx] at this
  omega

structure Span (s : List ℕ) (a b : ℕ) : Prop where
  ready : Ready s a
  unit : ∀ i, a ≤ i → i < b → N s (i+1) = N s i + 1

/-- The new record at stage i is printed by exactly one row. -/
def Solo (s : List ℕ) (i : ℕ) : Prop := (hits s i (M s i)).card = 1

theorem leaders (h : Ready s i) : 0 < (hits s i (M s i)).card := by
  obtain ⟨x, hx, he⟩ := maximum h.ne
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩

theorem new_count (h : Ready s i) :
    C s (i+1) (M s i) = (hits s i (M s i)).card := by
  have hn := h.fresh
  rw [step, if_neg hn]
  rw [active] at hn
  omega

namespace Span

theorem part (h : Span s a b) (hai : a ≤ i) (hjb : j ≤ b) : Span s i j where
  ready := h.ready.later hai
  unit k h1 h2 := h.unit k (hai.trans h1) (h2.trans_le hjb)

theorem linear (h : Span s a b) (hai : a ≤ i) (hib : i ≤ b) :
    N s i = N s a + (i-a) := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hi ih => rw [h.unit i hi hib, ih (by omega)]; omega

theorem only (h : Span s a b) (hai : a ≤ i) (hib : i < b) :
    S s (i+1) = insert (M s i) (S s i) := by
  have r := h.ready.later hai
  symm
  apply eq_of_subset_of_card_le (insert_subset (writeMax r.ne) (monoS (Nat.le_succ _)))
  rw [card_insert_of_notMem r.fresh]
  exact (h.unit i hai hib).le

theorem old_or_max (h : Span s a b) (hai : a ≤ i) (hib : i < b)
    (hx : x ∈ S s i) : C s i x ∈ S s i ∨ C s i x = M s i := by
  have := next hx
  rw [h.only hai hib, mem_insert] at this
  exact this.symm

theorem persist (h : Span s a b) (hai : a ≤ i) (hib : i+1 < b) :
    hits s i (M s i) ⊆ hits s (i+1) (M s (i+1)) := by
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  have hm := monoS (Nat.le_succ _) hx
  apply mem_filter.mpr
  refine ⟨hm, ?_⟩
  apply (h.old_or_max (by omega) hib hm).resolve_left
  intro hold
  rw [h.only hai (by omega), mem_insert] at hold
  have := grow hx
  rcases hold with h1 | h1
  · omega
  · have := (h.ready.later hai).below _ h1
    omega

theorem tied (h : Span s a b) (hai : a ≤ i) (hij : i ≤ j) (hjb : j < b)
    (hi : ¬ Solo s i) : ¬ Solo s j := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hj ih =>
    have h1 := card_le_card (h.persist (hai.trans hj) hjb)
    have h2 := leaders (h.ready.later (hai.trans hj))
    have h3 := ih (by omega)
    unfold Solo at *
    omega

theorem solo_rise (h : Span s a b) (hai : a ≤ i) (hi : Solo s i) :
    C s (i+1) 1 + 2 ≤ C s (i+2) 1 := by
  have r := h.ready.later hai
  have e : C s (i+1) (M s i) = 1 := (new_count r).trans hi
  have pos : 0 < (hits s (i+1) 1).card :=
    card_pos.mpr ⟨_, mem_filter.mpr ⟨writeMax r.ne, e⟩⟩
  rw [show i+2 = (i+1)+1 by rfl, step s (i+1), if_pos r.succ.one]
  omega

theorem tied_rise (h : Span s a b) (hai : a ≤ i) (hib : i < b) (hi : ¬ Solo s i) :
    C s (i+2) 1 = C s (i+1) 1 + 1 := by
  have r := h.ready.later hai
  have empty : hits s (i+1) 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hm, he⟩ := mem_filter.mp hx
    rw [h.only hai hib, mem_insert] at hm
    rcases hm with rfl | ho
    · exact hi ((new_count r).symm.trans he)
    · have := grow ho
      rw [active] at ho
      omega
  rw [step s (i+1), if_pos r.succ.one, empty]
  simp

end Span

end Inventory
