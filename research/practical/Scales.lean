import Balance

open OMA.S_oeis_a198472

namespace PracticalOrbit

lemma ready_extend {m r : ℕ} (h : Ready (2 * m)) (hr : 0 < r) (le : r ≤ 4 * m) :
    Ready (2 * (m * r)) := by
  rw [← mul_assoc]
  exact h.mul hr (by omega)

lemma scale_two {n : ℕ} (hn : 3075 ≤ n) :
    ∃ A : ℕ, 1 < A ∧ Ready (2 * A) ∧ Nat.Coprime 105 A ∧
      3 * (A * A) + 3 ≤ n ∧ n + 1 ≤ 6 * (A * A) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases high : 12300 ≤ n
    · obtain ⟨A, ha, r, co, lo, hi⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨A * 2, by omega, ready_extend r (by decide) (by omega),
        co.mul_right (by decide), ?_⟩
      rw [show A * 2 * (A * 2) = 4 * (A * A) by ring]
      omega
    have base : Ready (2 * 4) := ready_two_pow 3
    by_cases first : n < 6144
    · exact ⟨32, by decide, ready_two_pow 6, by decide, by omega, by omega⟩
    by_cases second : n < 11616
    · exact ⟨44, by decide, ready_extend (r := 11) base (by decide) (by decide),
        by decide, by omega, by omega⟩
    exact ⟨52, by decide, ready_extend (r := 13) base (by decide) (by decide),
      by decide, by omega, by omega⟩

lemma scale_three {n : ℕ} (hn : 6078 ≤ n) :
    ∃ B : ℕ, 1 < B ∧ Ready (2 * B) ∧ (∃ i : ℕ, B ∣ 105 ^ i) ∧
      3 * (B * B) + 3 ≤ n ∧ n + 1 ≤ 6 * (B * B) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases high : 54702 ≤ n
    · obtain ⟨B, hb, r, ⟨i, hi⟩, lo, up⟩ := ih (n / 9) (by omega) (by omega)
      refine ⟨B * 3, by omega, ready_extend r (by decide) (by omega),
        ⟨i + 1, by rw [pow_succ]; exact Nat.mul_dvd_mul hi (by decide)⟩, ?_⟩
      rw [show B * 3 * (B * 3) = 9 * (B * B) by ring]
      omega
    have base : Ready (2 * 9) := ready_three_pow 2
    by_cases first : n < 12150
    · exact ⟨45, by decide, ready_extend (r := 5) base (by decide) (by decide),
        ⟨2, by decide⟩, by omega, by omega⟩
    by_cases second : n < 23814
    · exact ⟨63, by decide, ready_extend (r := 7) base (by decide) (by decide),
        ⟨2, by decide⟩, by omega, by omega⟩
    by_cases third : n < 39366
    · exact ⟨81, by decide, ready_three_pow 4, ⟨4, by decide⟩, by omega, by omega⟩
    have t : Ready (2 * 15) := ready_extend (m := 3) (r := 5)
      (ready_three_pow 1) (by decide) (by decide)
    exact ⟨105, by decide, ready_extend (r := 7) t (by decide) (by decide),
      ⟨1, by decide⟩, by omega, by omega⟩

lemma q_far {n : ℕ} (hn : 6078 ≤ n) : 3 * q n ≤ 4 * n := by
  obtain ⟨A, ha, ra, ca, la, ua⟩ := scale_two (by omega : 3075 ≤ n)
  obtain ⟨B, hb, rb, ⟨i, di⟩, lb, ub⟩ := scale_three hn
  have lo : 3 * (A * B) + 3 ≤ n := by
    rcases le_total A B with h | h
    · have := Nat.mul_le_mul_right B h
      omega
    have := Nat.mul_le_mul_left A h
    omega
  exact q_close ha hb ra rb (Nat.Coprime.of_dvd_left di (ca.pow_left i)) lo (by omega) (by omega)

/-- A global one-step bound, including starts of either parity. -/
theorem q_bound {n : ℕ} (hn : 633 ≤ n) : 3 * q n ≤ 4 * n := by
  by_cases tail : 6078 ≤ n
  · exact q_far tail
  have h2 : Ready (2 * 2) := ready_two_pow 2
  have h3 : Ready (2 * 3) := ready_three_pow 1
  have h4 : Ready (2 * 4) := ready_two_pow 3
  have h14 : Ready (2 * 14) := ready_extend (r := 7) h2 (by decide) (by decide)
  have h15 : Ready (2 * 15) := ready_extend (r := 5) h3 (by decide) (by decide)
  have h20 : Ready (2 * 20) := ready_extend (r := 5) h4 (by decide) (by decide)
  have h21 : Ready (2 * 21) := ready_extend (r := 7) h3 (by decide) (by decide)
  have h28 : Ready (2 * 28) := ready_extend (r := 7) h4 (by decide) (by decide)
  have h33 : Ready (2 * 33) := ready_extend (r := 11) h3 (by decide) (by decide)
  have h40 : Ready (2 * 40) := ready_extend (r := 10) h4 (by decide) (by decide)
  by_cases a : n < 1358
  · exact q_close (A := 15) (B := 14) (by decide) (by decide) h15 h14
      (by decide) (by omega) (by omega) (by omega)
  by_cases b : n < 2780
  · exact q_close (A := 21) (B := 20) (by decide) (by decide) h21 h20
      (by decide) (by omega) (by omega) (by omega)
  by_cases c : n < 5348
  · exact q_close (A := 33) (B := 28) (by decide) (by decide) h33 h28
      (by decide) (by omega) (by omega) (by omega)
  exact q_close (A := 40) (B := 33) (by decide) (by decide) h40 h33
    (by decide) (by omega) (by omega) (by omega)

end PracticalOrbit
