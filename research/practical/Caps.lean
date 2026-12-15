import Step

open OMA.S_oeis_a198472

namespace PracticalOrbit

def covers (l h b : ℕ) : Bool :=
  (List.range b).all fun n =>
    if l ≤ n ∧ (n ≤ h ∨ (n % 12 = 6 ∧ n ≠ 222)) then
      (List.range (b - n - 1)).any fun j =>
        short (n + j + 1) && short (n + 1 - j)
    else true


lemma cap_bound {l h b n : ℕ} (c : covers l h b = true)
    (lo : l ≤ n) (hi : n < b)
    (cond : n ≤ h ∨ (n % 12 = 6 ∧ n ≠ 222)) : q n < b := by
  have hh := List.all_eq_true.mp c n (List.mem_range.mpr hi)
  simp only [if_pos (show l ≤ n ∧ (n ≤ h ∨ (n % 12 = 6 ∧ n ≠ 222))
    from ⟨lo, cond⟩)] at hh
  obtain ⟨j, jlt, bits⟩ := List.any_eq_true.mp hh
  have lt := List.mem_range.mp jlt
  obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp bits
  have pos := (short_ready y).1
  have eq : n + j + 1 + (n + 1 - j) = 2 * (n + 1) := by omega
  have le := (q_comp (short_ready x) (short_ready y) eq).2.1
  omega

/-- The trajectory strictly increases up to time j. The step out of time j
is a halving to an even integer in [4,L). -/
def Falls (n L : ℕ) : Prop :=
  ∃ j : ℕ, (∀ i < j, a^[i] n < a^[i+1] n) ∧ 4 ∣ q (a^[j] n) ∧
    4 ≤ a^[j+1] n ∧ 2 ∣ a^[j+1] n ∧ a^[j+1] n < L

lemma down_now {n L : ℕ} (hn : 4 ≤ n) (d : 4 ∣ q n) (le : q n < 2 * L) :
    Falls n L := by
  obtain ⟨lo, ev⟩ := a_even hn
  have lt : a n < L := by rw [a, if_pos d]; omega
  exact ⟨0, fun _ h => by omega, d, lo, ev, lt⟩

lemma go_up {n L : ℕ} (lt : n < a n) (step : Falls (a n) L) : Falls n L := by
  obtain ⟨j, h, d, lo, ev, hi⟩ := step
  refine ⟨j + 1, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact lt
    simpa only [Function.iterate_succ_apply a i n, Function.iterate_succ_apply a (i+1) n]
      using h i (Nat.lt_of_succ_lt_succ hi)
  · rw [Function.iterate_succ_apply]
    exact d
  rw [Function.iterate_succ_apply a (j + 1)]
  exact ⟨lo, ev, hi⟩

lemma through_cap {l h b n : ℕ} (c : covers l h b = true) (base : 4 ≤ l)
    (hi : h < b) (sz : b ≤ 2 * l) (lo : l ≤ n) (hn : n ≤ h) :
    Falls n n := by
  suffices aux : ∀ t x : ℕ, b - x = t → n ≤ x → x < b →
      (x ≤ h ∨ (x % 12 = 6 ∧ x ≠ 222)) → Falls x n by
    exact aux _ n rfl le_rfl (by omega) (.inl hn)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x xt start xb ok
    have bound := cap_bound c (by omega : l ≤ x) xb ok
    rcases a_cases (by omega : 4 ≤ x) with ⟨d, _⟩ | ⟨eq, lt, p, res⟩
    · exact down_now (by omega) d (by omega)
    have ne : a x ≠ 222 := fun e => exceptional (e ▸ p)
    exact go_up lt (ih (b - a x) (by omega) (a x) rfl (by omega) (by omega)
      (.inr ⟨res, ne⟩))

set_option maxHeartbeats 3000000 in
/-- The finite part uses only upper bounds on q, without computing its minimum. -/
theorem small_drop {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 632) :
    Falls n n := by
  by_cases h0 : n ≤ 6
  · exact through_cap (l := 5) (h := 6) (b := 10) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : n ≤ 8
  · exact through_cap (l := 7) (h := 8) (b := 14) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : n ≤ 10
  · exact through_cap (l := 9) (h := 10) (b := 18) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : n ≤ 18
  · exact through_cap (l := 11) (h := 18) (b := 22) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : n ≤ 32
  · exact through_cap (l := 19) (h := 32) (b := 38) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : n ≤ 58
  · exact through_cap (l := 33) (h := 58) (b := 66) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : n ≤ 82
  · exact through_cap (l := 59) (h := 82) (b := 90) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : n ≤ 118
  · exact through_cap (l := 83) (h := 118) (b := 138) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : n ≤ 218
  · exact through_cap (l := 119) (h := 218) (b := 234) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : n ≤ 398
  · exact through_cap (l := 219) (h := 398) (b := 426) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)
  exact through_cap (l := 399) (h := 632) (b := 738) (by decide +kernel)
      (by decide) (by decide) (by decide) (by omega) (by omega)

end PracticalOrbit
