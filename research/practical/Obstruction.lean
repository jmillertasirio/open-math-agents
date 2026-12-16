import Sparse

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Drift

lemma above_four {n : ℕ} (hn : 4 ≤ n) (i : ℕ) : 4 ≤ a^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (a_even ih).1

/-- Whenever an orbit has yet to drop below n, an initial interval of
length proportional to n^(1/24) must consist exclusively of rises. -/
theorem early_rise {n t : ℕ} (hn : 4 ≤ n) (high : ∀ i, i ≤ t → n ≤ a^[i] n)
    (short : 36*jump*t < height n) : ∀ i, i < t → a^[i] n < a^[i+1] n := by
  have zero : halves n t = 0 := by
    by_contra! h
    have le := Nat.le_mul_of_pos_right (height n) (Nat.pos_of_ne_zero h)
    exact short.not_ge (le.trans (above_start high))
  intro i hi
  rw [Function.iterate_succ_apply']
  rcases a_cases (above_four hn i) with ⟨d, _⟩ | ⟨_, e, _⟩
  · unfold halves at zero
    have pos : 0 < ((Finset.range t).filter (fun j => 4 ∣ q (a^[j] n))).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, d⟩⟩
    omega
  exact e

/-- The least counterexample would start above the proved base range.
It must obey the counting estimate for *every* prefix, with no additive
allowance for the initial height. -/
theorem counterexample (bad : ¬ ∀ m : ℕ, 4 ≤ m → ∃ j : ℕ, a^[j] m = 4) :
    ∃ n : ℕ, 633 ≤ n ∧ (∀ i : ℕ, n ≤ a^[i] n) ∧
      (∀ t, height n * halves n t ≤ 36*jump*t) ∧
      (∀ t, 36*jump*t < height n → ∀ i, i < t → a^[i] n < a^[i+1] n) := by
  classical
  push Not at bad
  let n := Nat.find bad
  obtain ⟨lo, avoid⟩ : 4 ≤ n ∧ ∀ j, a^[j] n ≠ 4 := Nat.find_spec bad
  have lb : 633 ≤ n := by
    by_contra! h
    obtain ⟨j,hj⟩ := small_all lo (by omega)
    exact avoid j hj
  have high (i : ℕ) : n ≤ a^[i] n := by
    refine Nat.find_min' bad ⟨above_four lo i, fun j eq => avoid (j+i) ?_⟩
    rwa [Function.iterate_add_apply]
  exact ⟨n,lb,high,fun _ => above_start (fun i _ => high i),
    fun _ => early_rise lo (fun i _ => high i)⟩

end Drift

end PracticalOrbit
