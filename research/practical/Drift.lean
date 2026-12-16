import Sharp
import Barrier

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Drift

/-- The integer part of the 18th root. -/
def height (n : ℕ) := Nat.nthRoot 18 n

def jump : ℕ := 9

lemma height_le (n : ℕ) : height n ^ 18 ≤ n :=
  Nat.pow_nthRoot_le (Or.inl (by decide))

lemma height_lt (n : ℕ) : n < (height n + 1)^18 :=
  Nat.lt_pow_nthRoot_add_one (by decide) _

lemma height_mono : Monotone height := by
  intro x y le
  exact (Nat.le_nthRoot_iff (by decide : 18 ≠ 0)).mpr ((height_le x).trans le)

/-- The power estimate becomes an additive bound in height. -/
lemma q_ceiling (n : ℕ) : q n ≤ (height n + jump)^18 := by
  let u := height n + 1
  have hu : n+1 ≤ u^18 := height_lt n
  have cap : q n - (n+1) ≤ 144*u^17 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp
    refine (q_sharp n).trans ?_
    rw [mul_pow 144, ← pow_mul u, mul_comm 17, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 17)
  have h := pow_add_mul_le_add_pow (Nat.zero_le u) (Nat.zero_le (2*u+8)) 18
  rw [show height n + jump = u + 8 by unfold u jump; omega]
  apply le_trans _ h
  norm_num
  omega

lemma q_height (n : ℕ) : height (q n) ≤ height n + jump :=
  (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp ((height_le _).trans (q_ceiling n))

/-- Apply the contraction directly to the unrounded upper bound. -/
lemma halve_height (n : ℕ) : 27*height (q n/2) ≤ 26*(height n+jump) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  have h : 2*height (q n/2)^18 ≤ q n := by have := height_le (q n/2); omega
  calc
    27^18*height (q n/2)^18 ≤ (26^18*2)*height (q n/2)^18 :=
      Nat.mul_le_mul_right _ (by decide)
    _ ≤ 26^18*(height n+jump)^18 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (h.trans (q_ceiling n))

noncomputable def loss (n : ℕ) := if 4 ∣ q n then height n else 0

lemma one_step (n : ℕ) :
    27*height (a n) + loss n ≤ 27*height n + 27*jump := by
  have := q_height n
  unfold a loss
  split
  · have := halve_height n
    omega
  omega

/-- The total cost of all halvings, together with the final height,
is at most the starting budget plus a linear term in elapsed time. -/
theorem budget (n t : ℕ) :
    27*height (a^[t] n) + ∑ i ∈ Finset.range t, loss (a^[i] n) ≤
      27*height n + 27*jump*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', Nat.mul_succ]
    have := one_step (a^[t] n)
    omega

lemma rise_cap (n t : ℕ) : height (a^[t] n) ≤ height n + jump*t := by
  have h := budget n t
  rw [mul_assoc 27 jump] at h
  omega

theorem polynomial_growth (n t : ℕ) : a^[t] n < (height n + jump*t + 1)^18 :=
  (height_lt _).trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right (rise_cap n t) 1) _)

end Drift

end PracticalOrbit
