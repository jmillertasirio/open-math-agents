import Scales

open OMA.S_oeis_a198472

namespace PracticalOrbit

lemma even_practical {x : ℕ} (p : IsPractical x) (hx : 2 ≤ x) : 2 ∣ x := by
  obtain ⟨s, sub, sm⟩ := p.2 2 (by decide) hx
  by_contra h
  have ss : s ⊆ {1} := by
    intro d mem
    have pos := Nat.pos_of_mem_divisors (sub mem)
    have ne : d ≠ 2 := fun e => h (e ▸ Nat.dvd_of_mem_divisors (sub mem))
    have := member_bound mem
    exact Finset.mem_singleton.mpr (by omega)
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  simp [sm] at le

lemma mod_practical {x : ℕ} (p : IsPractical x) (hx : 4 ≤ x) (h : ¬ 4 ∣ x) :
    x % 12 = 6 := by
  have two := even_practical p (by omega)
  suffices three : 3 ∣ x by omega
  by_contra bad
  obtain ⟨s, sub, sm⟩ := p.2 4 (by decide) hx
  have ss : s ⊆ {1, 2} := by
    intro d mem
    have pos := Nat.pos_of_mem_divisors (sub mem)
    have dvd := Nat.dvd_of_mem_divisors (sub mem)
    have ne3 : d ≠ 3 := fun e => bad (e ▸ dvd)
    have ne4 : d ≠ 4 := fun e => h (e ▸ dvd)
    have := member_bound mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  norm_num [sm] at le

lemma a_cases {n : ℕ} (hn : 4 ≤ n) :
    (4 ∣ q n ∧ a n = q n / 2 ∧ 4 ≤ a n ∧ 2 ∣ a n ∧ a n < n) ∨
    (a n = q n ∧ n < a n ∧ IsPractical (a n) ∧ a n % 12 = 6) := by
  obtain ⟨lt, gt, px, _⟩ := q_ready hn
  by_cases d : 4 ∣ q n
  · left
    rw [a, if_pos d]
    omega
  right
  rw [a, if_neg d]
  exact ⟨rfl, lt, px, mod_practical px (by omega) d⟩

lemma a_even {n : ℕ} (hn : 4 ≤ n) : 4 ≤ a n ∧ 2 ∣ a n := by
  rcases a_cases hn with ⟨_, _, lo, ev, _⟩ | ⟨_, lt, _, res⟩
  · exact ⟨lo, ev⟩
  omega

lemma exceptional : ¬ IsPractical 222 := by
  intro p
  obtain ⟨s, sub, sm⟩ := p.2 13 (by decide) (by decide)
  have ss : s ⊆ {1, 2, 3, 6} := by
    intro d mem
    have lo := Nat.pos_of_mem_divisors (sub mem)
    have dvd := Nat.dvd_of_mem_divisors (sub mem)
    have hi : d ≤ 13 := (member_bound mem).trans_eq sm
    interval_cases d <;> first | decide | norm_num at dvd
  have le := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ss
  norm_num [sm] at le

lemma seventy_eight : Ready 78 := by
  apply Ready.extend (m := 6) (r := 13) (ready_three_pow 1) (by decide)
  intro k hk
  by_cases lt : k < 12
  · exact (ready_three_pow 1).2 k lt
  have e : k = 12 := by omega
  subst k
  exact ⟨{1, 2, 3, 6}, by decide, by decide⟩

/-- Ten bases suffice to exhibit the small pairs, together with 78. -/
def short (x : ℕ) : Bool :=
  x == 78 || [6, 8, 12, 16, 18, 20, 28, 30, 54, 66].any fun m =>
    0 < x && x % m == 0 && x ≤ 2 * m * m

lemma short_ready {x : ℕ} (h : short x = true) : IsPractical x := by
  simp only [short, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨m, hm, ⟨⟨lo, div⟩, hi⟩⟩
  · exact h.symm ▸ ready_iff.mp seventy_eight
  have r : Ready m := by
    have p6 : Ready 6 := ready_three_pow 1
    have p8 : Ready 8 := ready_two_pow 3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p6
    · exact p8
    · exact p6.mul (r := 2) (by decide) (by decide)
    · exact ready_two_pow 4
    · exact ready_three_pow 2
    · exact (ready_two_pow 2).mul (r := 5) (by decide) (by decide)
    · exact (ready_two_pow 2).mul (r := 7) (by decide) (by decide)
    · exact p6.mul (r := 5) (by decide) (by decide)
    · exact ready_three_pow 3
    exact p6.mul (r := 11) (by decide) (by decide)
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero div
  have pos : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at lo; omega
  rw [mul_comm (2 * m)] at hi
  exact ready_iff.mp (r.mul pos (Nat.le_of_mul_le_mul_left hi r.1))

end PracticalOrbit
