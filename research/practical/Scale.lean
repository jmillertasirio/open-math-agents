import OMAStatements.S_oeis_a198472

open OMA.S_oeis_a198472

namespace PracticalOrbit

/-- The interval of sums obtained after allowing the divisor m itself. -/
def Ready (m : ℕ) : Prop :=
  0 < m ∧ ∀ k, k < 2 * m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k

lemma member_bound {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) :
    d ≤ ∑ e ∈ s, e :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd

lemma ready_iff {m : ℕ} : Ready m ↔ IsPractical m := by
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun k _ hk => h k (by omega)⟩
  rintro ⟨hm, h⟩
  have base : ∀ k, k ≤ m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k := by
    rintro (_ | k) hk
    · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
    exact h _ (by omega) hk
  refine ⟨hm, fun k hk => ?_⟩
  by_cases e : k < m
  · exact base k e.le
  obtain ⟨s, hs, eq⟩ := base (k - m) (by omega)
  have hms : m ∉ s := fun mem => by have := member_bound mem; omega
  refine ⟨insert m s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩) hs, ?_⟩
  rw [Finset.sum_insert hms, eq]
  omega

lemma ready_one : Ready 1 := by
  refine ⟨by decide, fun k hk => ?_⟩
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_refl _, by decide⟩),
    Finset.sum_singleton _ _⟩

/-- Use divisors below r for the remainder and multiples of r for the quotient. -/
theorem Ready.extend {m r : ℕ} (hm : Ready m) (hr : 0 < r)
    (digits : ∀ k, k < r → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k) :
    Ready (m * r) := by
  have pos := Nat.mul_pos hm.1 hr
  refine ⟨pos, fun k hk => ?_⟩
  have rem := Nat.mod_lt k hr
  obtain ⟨s, hs, eqs⟩ := digits _ rem
  obtain ⟨t, ht, eqt⟩ := hm.2 (k / r)
    ((Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_assoc]))
  have disj : Disjoint s (t.image (fun d => r * d)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd he
    obtain ⟨e, hte, rfl⟩ := Finset.mem_image.mp he
    have low := Nat.le_mul_of_pos_right r (Nat.pos_of_mem_divisors (ht hte))
    have high := member_bound hd
    omega
  refine ⟨s ∪ t.image (fun d => r * d), ?_, ?_⟩
  · intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, pos.ne'⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hs hd)).1 _
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    rw [mul_comm m r]
    exact mul_dvd_mul_left _ (Nat.mem_divisors.mp (ht he)).1
  · rw [Finset.sum_union disj, Finset.sum_image, eqs, ← Finset.mul_sum, eqt]
    · exact Nat.mod_add_div _ _
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h

theorem Ready.mul {m r : ℕ} (hm : Ready m) (hr : 0 < r) (le : r ≤ 2 * m) :
    Ready (m * r) :=
  hm.extend hr (fun k hk => hm.2 k (hk.trans_le le))

lemma ready_two_pow (a : ℕ) : Ready (2 ^ a) := by
  induction a with
  | zero => exact ready_one
  | succ a ih =>
    rw [pow_succ]
    exact ih.mul (by decide) (by have := ih.1; omega)

lemma ready_three_pow (b : ℕ) : Ready (2 * 3 ^ b) := by
  induction b with
  | zero => exact ready_two_pow 1
  | succ b ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul (by decide) (by
      have : 0 < 3 ^ b := by positivity
      omega)

end PracticalOrbit
