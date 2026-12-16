import Sharp
import Barrier

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Drift

/-- The integer part of the 18th root. -/
def height (n : ℕ) := Nat.nthRoot 18 n

def jump : ℕ := 8

lemma height_le (n : ℕ) : height n ^ 18 ≤ n :=
  Nat.pow_nthRoot_le (Or.inl (by decide))

lemma height_lt (n : ℕ) : n < (height n + 1)^18 :=
  Nat.lt_pow_nthRoot_add_one (by decide) _

lemma height_mono : Monotone height := by
  intro x y le
  exact (Nat.le_nthRoot_iff (by decide : 18 ≠ 0)).mpr ((height_le x).trans le)

lemma q_top (n : ℕ) : q n ≤ (height n + 1)^18+144*(height n + 1)^17 := by
  let u := height n + 1
  have hu : n+1 ≤ u^18 := height_lt n
  have cap : q n - (n+1) ≤ 144*u^17 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp
    refine (q_sharp n).trans ?_
    rw [mul_pow 144, ← pow_mul u, mul_comm 17, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 17)
  change q n ≤ u^18+144*u^17
  omega

/-- The binomial inequality is strict. This saves a unit after rounding. -/
lemma q_ceiling (n : ℕ) : q n < (height n + jump + 1)^18 := by
  let u := height n + 1
  refine lt_of_le_of_lt (q_top n) ?_
  rw [show height n + jump + 1 = u + 8 by unfold jump u; omega]
  change u^18+144*u^17 < (u+8)^18
  ring_nf
  omega

lemma q_height (n : ℕ) : height (q n) ≤ height n + jump := by
  have le := (height_le (q n)).trans_lt (q_ceiling n)
  exact Nat.le_of_lt_succ (lt_of_not_ge fun bad =>
    le.not_ge (Nat.pow_le_pow_left bad 18))

/-- Keeping the quadratic binomial term absorbs the rounding in a
halving. The ratio 76 / 75 is less than 2 (26 / 27)^18. -/
lemma half_power (u : ℕ) : 75*(u^18+144*u^17) ≤ 76*(u+7)^18 := by
  have quad : 1224*u ≤ u^2+532000 := by
    zify
    nlinarith [sq_nonneg ((u : ℤ)-612)]
  have bin : u^18+126*u^17+7000*u^16 ≤ (u+7)^18 := by
    ring_nf
    omega
  apply le_trans _ (Nat.mul_le_mul_left 76 bin)
  have v := Nat.mul_le_mul_right (u^16) quad
  linarith only [v]

lemma halve_height (n : ℕ) : 27*height (q n/2) ≤ 26*(height n+jump) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  have h : 2*height (q n/2)^18 ≤ q n := by have := height_le (q n/2); omega
  have a := (Nat.mul_le_mul_left 75 (h.trans (q_top n))).trans (half_power (height n+1))
  rw [show height n + 1 + 7 = height n+jump by unfold jump; omega] at a
  have b := Nat.mul_le_mul_left (27^18) a
  have c := Nat.mul_le_mul_right ((height n+jump)^18)
    (by decide : 27^18*76 ≤ 75*2*26^18)
  omega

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
