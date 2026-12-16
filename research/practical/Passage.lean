import Travel

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- A first halving that fails to descend must be preceded by a
passage through the entire scale from n to at least 3n/2. -/
lemma pass {n : ℕ} (hn : 633 ≤ n) (above : ∀ i, n ≤ a^[i] n) :
    ∃ t : ℕ, t ≤ n ∧ 3*n ≤ 2*a^[t] n ∧
      ∀ i, i < t → 2*a^[i] n < 3*n ∧ a^[i] n < a^[i+1] n := by
  have rise (i : ℕ) (low : 2*a^[i] n < 3*n) : a^[i] n < a^[i+1] n := by
    have h := hn.trans (above i)
    have hi := above (i+1)
    rw [Function.iterate_succ_apply'] at hi ⊢
    rcases a_cases (by omega : 4 ≤ a^[i] n) with ⟨_,eq,_⟩ | ⟨_,up,_⟩
    · have := q_bound h
      omega
    exact up
  have reach : ∃ t : ℕ, t ≤ n ∧ 3*n ≤ 2*a^[t] n := by
    by_contra! no
    have grow (i : ℕ) (le : i ≤ n) : n+i ≤ a^[i] n := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := ih (by omega)
        have := rise i (no i (by omega))
        omega
    have := grow n le_rfl
    have := no n le_rfl
    omega
  let t := Nat.find reach
  obtain ⟨le,high⟩ : t ≤ n ∧ 3*n ≤ 2*a^[t] n := Nat.find_spec reach
  refine ⟨t,le,high,fun i hi => ?_⟩
  have low : 2*a^[i] n < 3*n := lt_of_not_ge (fun ge => Nat.find_min reach hi ⟨by omega,ge⟩)
  exact ⟨low,rise i low⟩

/-- One initial run in a least counterexample would have to contain
many long rises, simultaneously for all admissible thresholds h. -/
theorem required_run (bad : ¬ ∀ m : ℕ, 4 ≤ m → ∃ j : ℕ, a^[j] m = 4) :
    ∃ n t : ℕ, 633 ≤ n ∧ t ≤ n ∧ 3*n ≤ 2*a^[t] n ∧
      (∀ i, i < t → 2*a^[i] n < 3*n ∧ a^[i] n < a^[i+1] n) ∧
      (∀ h, 4 ≤ h → period h^2 ≤ n → Drift.height n ≤ 356360 * longCount h n t) := by
  obtain ⟨n,hn,above,_⟩ := Drift.counterexample bad
  obtain ⟨t,le,high,all⟩ := pass hn above
  exact ⟨n,t,hn,le,high,all, fun _ hh hp =>
    travel hh (by omega) le_rfl hp (fun i hi => (all i hi).1) high⟩

/-- A threshold growing like log(n)/log(log(n)) is allowed. -/
lemma admissible {h n : ℕ} (hn : n ≠ 0) (large : 32 ≤ Nat.log 2 n)
    (small : h ≤ Nat.log 2 n / (32*(Nat.log 2 (Nat.log 2 n)+1))) :
    period h ^ 2 ≤ n := by
  let l := Nat.log 2 n
  let b := Nat.log 2 l + 1
  have hb : 1 ≤ b := by unfold b; omega
  have under : h ≤ l := small.trans (Nat.div_le_self _ _)
  have lim : 32*b*h ≤ l := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 32*b)).mp small
  have a : Nat.log 2 h + 1 ≤ b := Nat.add_le_add_right (Nat.log_mono_right under) _
  have le : 8*cutoff h*2 ≤ l := by
    have := Nat.mul_le_mul_right h a
    rw [mul_assoc] at lim
    unfold cutoff
    change 32 ≤ l at large
    omega
  refine (Nat.pow_le_pow_left (lcm_bound _) _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_log_le_self _ hn)

end Gaps

end PracticalOrbit
