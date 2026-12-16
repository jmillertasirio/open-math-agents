import Power
import Barrier

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Drift

/-- The integer part of the 24th root. -/
def height (n : ℕ) := Nat.nthRoot 24 n

def jump : ℕ := 1857

lemma height_le (n : ℕ) : height n ^ 24 ≤ n :=
  Nat.pow_nthRoot_le (Or.inl (by decide))

lemma height_lt (n : ℕ) : n < (height n + 1)^24 :=
  Nat.lt_pow_nthRoot_add_one (by decide) _

lemma height_mono : Monotone height := by
  intro x y le
  exact (Nat.le_nthRoot_iff (by decide : 24 ≠ 0)).mpr ((height_le x).trans le)

/-- The power estimate becomes an additive bound in height. -/
lemma q_height (n : ℕ) : height (q n) ≤ height n + jump := by
  let u := height n + 1
  have hu : n+1 ≤ u^24 := height_lt n
  have cap : q n - (n+1) ≤ 44544*u^23 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp
    refine (q_power n).trans ?_
    rw [mul_pow 44544, ← pow_mul u, mul_comm 23, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 23)
  have top : q n ≤ (height n + jump)^24 := by
    have h := pow_add_mul_le_add_pow (Nat.zero_le u) (Nat.zero_le (2*u+1856)) 24
    rw [show height n + jump = u + 1856 by unfold u jump; omega]
    apply le_trans _ h
    norm_num
    omega
  exact (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp ((height_le _).trans top)

/-- A halving contracts the height, allowing one unit for rounding. -/
lemma halve_height (n : ℕ) : 36*height (n/2) ≤ 35*(height n+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  have h : 2*height (n/2)^24 ≤ n := by have := height_le (n/2); omega
  calc
    36^24*height (n/2)^24 ≤ (35^24*2)*height (n/2)^24 :=
      Nat.mul_le_mul_right _ (by decide)
    _ ≤ 35^24*(height n+1)^24 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (h.trans (height_lt _).le)

noncomputable def loss (n : ℕ) := if 4 ∣ q n then height n else 0

lemma one_step (n : ℕ) :
    36*height (a n) + loss n ≤ 36*height n + 36*jump := by
  have := q_height n
  have hp : 35 ≤ jump := by decide
  unfold a loss
  split
  · have := halve_height (q n)
    omega
  omega

/-- The total cost of all halvings, together with the final height,
is at most the starting budget plus a linear term in elapsed time. -/
theorem budget (n t : ℕ) :
    36*height (a^[t] n) + ∑ i ∈ Finset.range t, loss (a^[i] n) ≤
      36*height n + 36*jump*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', Nat.mul_succ]
    have := one_step (a^[t] n)
    omega

lemma rise_cap (n t : ℕ) : height (a^[t] n) ≤ height n + jump*t := by
  have h := budget n t
  rw [mul_assoc 36 jump] at h
  omega

theorem polynomial_growth (n t : ℕ) : a^[t] n < (height n + jump*t + 1)^24 :=
  (height_lt _).trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right (rise_cap n t) 1) _)

end Drift

end PracticalOrbit
