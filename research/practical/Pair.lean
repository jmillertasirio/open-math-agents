import Scale

open OMA.S_oeis_a198472

namespace PracticalOrbit

/-- A positive representative, including the case of a zero residue. -/
lemma residue {A B : ℕ} (hA : 1 < A) (co : B.Coprime A) (z : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ≤ A ∧ B * v ≡ z [MOD A] := by
  obtain ⟨w, _, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime co hA
  have inv : B * w ≡ 1 [MOD A] := hw.trans (Nat.mod_eq_of_lt hA).symm
  have rep : B * (w * z % A) ≡ z [MOD A] := by
    calc
      _ ≡ B * (w * z) [MOD A] := (Nat.mod_modEq _ _).mul_left _
      _ ≡ z [MOD A] := by rw [← mul_assoc]; simpa using inv.mul_right z
  by_cases hz : w * z % A = 0
  · refine ⟨A, by omega, le_rfl, ?_⟩
    rw [hz, mul_zero] at rep
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans rep
  exact ⟨_, Nat.pos_of_ne_zero hz, (Nat.mod_lt _ (by omega : 0 < A)).le, rep⟩

/-- Split 2z using practical multiples of two coprime denominators. -/
theorem split_at {A B z : ℕ} (hA : 1 < A) (ra : Ready (2 * A)) (rb : Ready (2 * B))
    (co : B.Coprime A) (size : A ≤ 4 * B) (lo : A * B < z) (hi : z ≤ 4 * (A * A)) :
    ∃ x y : ℕ, 2 * A ≤ x ∧ 2 * B ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z := by
  obtain ⟨v, hv, vle, res⟩ := residue hA co z
  have small : B * v < z := lt_of_le_of_lt
    ((Nat.mul_le_mul_left B vle).trans_eq (mul_comm _ _)) lo
  obtain ⟨u, eu⟩ := (Nat.modEq_iff_dvd' small.le).mp res
  have sum : A * u + B * v = z := by omega
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at sum; omega
  have ule : u ≤ 2 * (2 * A) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [show A * (2 * (2 * A)) = 4 * (A * A) by ring]
    omega
  refine ⟨2 * A * u, 2 * B * v, Nat.le_mul_of_pos_right _ hu, Nat.le_mul_of_pos_right _ hv,
    ready_iff.mp (ra.mul hu ule), ready_iff.mp (rb.mul hv (by omega)), ?_⟩
  rw [mul_assoc, mul_assoc 2 B, ← mul_add, sum]

theorem large_split {z : ℕ} (hz : 16 ≤ z) :
    ∃ x y : ℕ, 6 ≤ x ∧ 6 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z ∧
      z < 9 * (y * y) ∧ z < x * x := by
  let a := Nat.log 4 z
  let A : ℕ := 2 ^ a
  have ha : 2 ≤ a := Nat.le_log_of_pow_le (by decide) hz
  have hA : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hsq : A * A = 4 ^ a := by rw [show 4 = (2 : ℕ) * 2 by rfl, mul_pow]
  have az : A * A ≤ z := hsq.trans_le (Nat.pow_log_le_self _ (by omega))
  have za : z < 4 * (A * A) := by
    rw [hsq, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let b := Nat.log 3 A
  let B : ℕ := 3 ^ b
  have hb : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using (show 3 ≤ A by omega))
  have hB : 3 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 3) hb
  have ble : B ≤ A := Nat.pow_log_le_self _ (by omega)
  have ab : A < 3 * B := by
    rw [mul_comm, ← show 3 ^ (b + 1) = B * 3 from pow_succ _ _]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have co : B.Coprime A := ((show Nat.Coprime 3 2 by decide).pow_left b).pow_right a
  have ba : B < A := lt_of_le_of_ne ble fun e => by
    rw [e, Nat.coprime_self] at co
    omega
  have lo := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ba (by omega : 0 < A)) az
  have ra : Ready (2 * A) := by rw [mul_comm]; exact ready_two_pow (a + 1)
  obtain ⟨x, y, hx, hy, px, py, sum⟩ :=
    split_at (by omega : 1 < A) ra (ready_three_pow b) co (by omega) lo za.le
  refine ⟨x, y, by omega, by omega, px, py, sum, ?_, ?_⟩
  · nlinarith [Nat.mul_self_le_mul_self (show 2 * A ≤ 3 * y by omega)]
  · nlinarith [Nat.mul_self_le_mul_self hx]

/-- A pair avoiding 1 and 2, for every midpoint from 6 onwards. -/
theorem pair {z : ℕ} (hz : 6 ≤ z) :
    ∃ x y : ℕ, 4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * z := by
  by_cases h : 16 ≤ z
  · obtain ⟨x, y, hx, hy, px, py, eq, _⟩ := large_split h
    exact ⟨x, y, by omega, by omega, px, py, eq⟩
  by_cases e : z = 6
  · have p : IsPractical 6 := ready_iff.mp (ready_three_pow 1)
    exact ⟨6, 6, by decide, by decide, p, p, by omega⟩
  obtain ⟨x, y, hx, hy, px, py, eq⟩ := split_at (z := z) (by decide : 1 < 2)
    (ready_two_pow 2) (ready_three_pow 1) (by decide : Nat.Coprime 3 2)
    (by decide) (by omega) (by omega)
  exact ⟨x, y, hx, by omega, px, py, eq⟩

theorem pair_even : ∀ n : ℕ, 4 < n → 2 ∣ n → ∃ x y : ℕ,
    4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * (n + 1) :=
  fun n hn _ => pair (by omega)

end PracticalOrbit
