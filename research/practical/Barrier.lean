import Caps

open OMA.S_oeis_a198472

namespace PracticalOrbit

/-- An interval on the rising residue class. Every relevant split can be
made inside the same upper endpoint, without needing the nearest split. -/
def Barrier (p b : ℕ) : Prop :=
  p ≤ b ∧ 2 * b ≤ 3 * p ∧ ∀ x, p ≤ x → x ≤ b → IsPractical x → x % 12 = 6 →
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

/-- A barrier gives descent after the first halving, starting one step before p. -/
theorem descent_of_barrier {n p b : ℕ} (hn : 633 ≤ n)
    (hp : a n = p) (rise : n < p) (h : Barrier p b) : Falls n n := by
  obtain ⟨pb, scale, split⟩ := h
  rcases a_cases (by omega : 4 ≤ n) with ⟨_, _, _, _, _⟩ | ⟨eq, _, pp, pm⟩
  · omega
  have qb := q_bound hn
  have bl : b < 2 * n := by omega
  apply go_up (by omega)
  suffices aux : ∀ t x, b - x = t → p ≤ x → x ≤ b →
      IsPractical x → x % 12 = 6 → Falls x n by
    exact aux _ (a n) rfl (by omega) (by omega) pp pm
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x xt px xb rx mod
    obtain ⟨u, v, pu, pv, sum, ub, vb⟩ := split x px xb rx mod
    have qx := (q_comp pu pv sum).2.1
    rcases a_cases (by omega : 4 ≤ x) with ⟨d, _⟩ | ⟨qe, lt, pt, mt⟩
    · exact down_now (by omega) d (by omega)
    exact go_up lt (ih (b - a x) (by omega) (a x) rfl (by omega) (by omega) pt mt)

/-- The two remaining arithmetic conditions concern only finite intervals. -/
def CloseSplits : Prop :=
  ∀ x : ℕ, 633 ≤ x → IsPractical x → x % 12 = 6 →
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧
      u ≤ x + 4 * Nat.sqrt x ∧ v ≤ x + 4 * Nat.sqrt x

def Endpoints : Prop :=
  ∀ p : ℕ, 633 ≤ p → IsPractical p → p % 12 = 6 →
    ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧
      ∀ x : ℕ, p ≤ x → x ≤ b → b < x + 4 * Nat.sqrt x →
        IsPractical x → x % 12 = 6 →
        ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

theorem barrier_of_splits (h₁ : CloseSplits) (h₂ : Endpoints) {p : ℕ}
    (hp : 633 ≤ p) (pp : IsPractical p) (mp : p % 12 = 6) :
    ∃ b, Barrier p b := by
  obtain ⟨b, pb, bp, e⟩ := h₂ p hp pp mp
  refine ⟨b, pb, bp, ?_⟩
  intro x px xb rx mx
  by_cases t : b < x + 4 * Nat.sqrt x
  · exact e x px xb t rx mx
  obtain ⟨u, v, pu, pv, eq, lo, hi⟩ := h₁ x (by omega) rx mx
  exact ⟨u, v, pu, pv, eq, by omega, by omega⟩

theorem first_drop (h₁ : CloseSplits) (h₂ : Endpoints) {n : ℕ}
    (lo : 5 ≤ n) : Falls n n := by
  by_cases base : n ≤ 632
  · exact small_drop lo base
  rcases a_cases (by omega : 4 ≤ n) with ⟨d, _⟩ | ⟨_, up, pr, mm⟩
  · exact down_now (by omega) d (q_ready (by omega : 4 ≤ n)).2.1
  obtain ⟨b, hb⟩ := barrier_of_splits h₁ h₂ (by omega : 633 ≤ a n) pr mm
  exact descent_of_barrier (by omega) rfl up hb

theorem reach_of_drop (B : ℕ) (drops : ∀ n : ℕ, 5 ≤ n → n ≤ B → Falls n n)
    {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ B) : ∃ j : ℕ, a^[j] n = 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 4
    · exact ⟨0, e⟩
    obtain ⟨j, _, _, low, _, lt⟩ := drops n (by omega) hi
    obtain ⟨k, hk⟩ := ih _ lt low (by omega)
    exact ⟨k + (j + 1), by rw [Function.iterate_add_apply, hk]⟩

theorem small_all {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 632) :
    ∃ j : ℕ, a^[j] n = 4 :=
  reach_of_drop 632 (fun _ h e => small_drop h e) lo hi

theorem sufficient (h₁ : CloseSplits) (h₂ : Endpoints) :
    ∀ m : ℕ, 4 ≤ m → ∃ j : ℕ, a^[j] m = 4 :=
  fun m hm => reach_of_drop m (fun _ lo _ => first_drop h₁ h₂ lo) hm le_rfl

end PracticalOrbit
