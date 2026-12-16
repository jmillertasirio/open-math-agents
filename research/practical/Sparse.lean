import Drift

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Drift

/-- Number of halvings among the first t steps. -/
noncomputable def halves (n t : ℕ) :=
  ((Finset.range t).filter (fun i => 4 ∣ q (a^[i] n))).card

/-- A lower bound H on the height from time b onwards controls how
many halvings can occur. We charge the first b times separately. -/
lemma count_cost {n t H b : ℕ}
    (high : ∀ i, b ≤ i → i < t → H ≤ height (a^[i] n)) :
    H * halves n t ≤ H*b + ∑ i ∈ Finset.range t, loss (a^[i] n) := by
  have le : ∀ i ∈ Finset.range t, (if 4 ∣ q (a^[i] n) then H else 0) ≤
      (if i < b then H else 0) + loss (a^[i] n) := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    have h := high i
    unfold loss
    split_ifs <;> grind
  have h := Finset.sum_le_sum le
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  have sub : ((Finset.range t).filter (fun i => i < b)) ⊆ Finset.range b :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have c := Finset.card_le_card sub
  rw [Finset.card_range] at c
  unfold halves
  rw [mul_comm H]
  exact h.trans (Nat.add_le_add_right ((Nat.mul_le_mul_right _ c).trans_eq (mul_comm _ _)) _)

lemma count_bound {n t H b : ℕ}
    (high : ∀ i, b ≤ i → i < t → H ≤ height (a^[i] n)) :
    H * halves n t + 36*height (a^[t] n) ≤ H*b + 36*height n + 36*jump*t := by
  have := count_cost high
  have := budget n t
  omega

/-- For a return to the starting height or above, the starting term
cancels. In particular this applies to any cycle started at its minimum. -/
theorem above_start {n t : ℕ} (high : ∀ i, i ≤ t → n ≤ a^[i] n) :
    height n * halves n t ≤ 36*jump*t := by
  have h := count_bound (H := height n) (b := 0) (t := t) (n := n)
    (fun i _ hi => height_mono (high i hi.le))
  have := height_mono (high t le_rfl)
  omega

/-- If the orbit escapes to infinity, its halving frequency tends to zero.
The statement uses integer inequalities, including the rounding of time. -/
theorem escape_sparse {n : ℕ} (esc : ∀ M, ∃ b, ∀ i, b ≤ i → M ≤ a^[i] n)
    (r : ℕ) : ∃ t₀, ∀ t, t₀ ≤ t → r * halves n t ≤ t := by
  let H := r*(36*jump)+1
  obtain ⟨b,hb⟩ := esc (H^24)
  refine ⟨r*(H*b + 36*height n), fun t ht => ?_⟩
  have high : ∀ i, b ≤ i → i < t → H ≤ height (a^[i] n) :=
    fun i hi _ => (Nat.le_nthRoot_iff (by decide : 24 ≠ 0)).mpr (hb i hi)
  have h : H * halves n t ≤ H*b + 36*height n + 36*jump*t :=
    (Nat.le_add_right _ _).trans (count_bound high)
  apply Nat.le_of_mul_le_mul_left _ (by unfold H; omega : 0 < H)
  calc
    H*(r*halves n t) = r*(H*halves n t) := by ring
    _ ≤ r*(H*b+36*height n+36*jump*t) := Nat.mul_le_mul_left _ h
    _ = r*(H*b+36*height n) + r*(36*jump*t) := by ring
    _ ≤ t + r*(36*jump*t) := Nat.add_le_add_right ht _
    _ = H*t := by unfold H; ring

end Drift

end PracticalOrbit
