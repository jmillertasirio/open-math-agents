import Modulus
import Obstruction

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- At every multiple of this period the only possible practical
number within h places is the multiple itself, above the cutoff. -/
def period (h : ℕ) := Nat.lcmUpto (cutoff h)

def block (h x : ℕ) := period h * (x / period h)

lemma block_bounds (h x : ℕ) : block h x ≤ x ∧ x < block h x + period h := by
  have pos : 0 < period h := Nat.lcmUpto_pos _
  have a := Nat.mod_add_div x (period h)
  have b := Nat.mod_lt x pos
  unfold block
  omega

lemma period_large (h : ℕ) : cutoff h ≤ period h :=
  le_lcm (by unfold cutoff; omega)

lemma period_gap {h y : ℕ} (hh : 4 ≤ h) (py : IsPractical y) (mo : y%12 = 6)
    (hy : 0 < block h y) : block h y + h < y := by
  have dvd : period h ∣ block h y := dvd_mul_right _ _
  have bound := (period_large h).trans ((Nat.le_of_dvd hy dvd).trans (block_bounds h y).1)
  have hit (i : ℕ) (pos : 0 < i) (le : i ≤ cutoff h) : i ∣ block h y :=
    (divides_lcm pos le).trans dvd
  by_contra! small
  have eq := rigid py bound small ((block_bounds h y).1.trans (Nat.le_add_right _ _))
    (fun i pos le _ => hit i pos le)
  have := hit 4 (by decide) (by have := cutoff_large h; omega)
  omega

/-- Every upward crossing of a block boundary costs a single long rise.
This applies even when the input itself is not practical. -/
theorem crossing {h x : ℕ} (hh : 4 ≤ h) (hx : 4 ≤ x)
    (inc : block h x < block h (a x)) : x+h+2 ≤ a x := by
  have dvd : period h ∣ block h (a x) := dvd_mul_right _ _
  obtain ⟨s,hs⟩ := dvd
  have pos : 0 < period h := Nat.lcmUpto_pos _
  have le : x < block h (a x) := by
    rw [hs] at inc ⊢
    have lt : x / period h < s := Nat.lt_of_mul_lt_mul_left inc
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp lt
  have low := (block_bounds h (a x)).1
  rcases a_cases hx with ⟨_,_,_,_,_⟩ | ⟨_,_,py,mo⟩
  · omega
  have := period_gap hh py mo (by omega)
  omega

lemma height_step {n x : ℕ} (hx : x < 2*n) :
    Drift.height n * (a x - x) ≤ 89089*n := by
  let v := Drift.height n
  have vn : v^24 ≤ n := Drift.height_le _
  have small := (Nat.le_self_pow (by decide : 24 ≠ 0) v).trans vn
  have err : v*(q x-(x+1)) ≤ 44544*(2*n) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp
    rw [mul_pow]
    calc
      v^24*(q x-(x+1))^24 ≤ (2*n)*(44544^24*(2*n)^23) :=
        Nat.mul_le_mul (by omega) ((q_power x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)))
      _ = (44544*(2*n))^24 := by ring
  have le : a x ≤ q x := by unfold a; split <;> omega
  have up := Nat.mul_le_mul_left v (by omega : a x - x ≤ q x-(x+1)+1)
  rw [Nat.mul_succ] at up
  change v*(a x - x) ≤ _
  omega

lemma small_period {h n : ℕ} (hn : period h ^ 2 ≤ n) :
    Drift.height n * period h ≤ n := by
  rcases le_total (Drift.height n) (period h) with p | p
  · rw [sq] at hn
    exact (Nat.mul_le_mul_right _ p).trans hn
  have vn : Drift.height n ^ 2 ≤ n := by
    by_cases z : Drift.height n = 0
    · simp [z]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (by decide : 2 ≤ 24)).trans
      (Drift.height_le _)
  rw [sq] at vn
  exact (Nat.mul_le_mul_left _ p).trans vn

noncomputable def long (h x : ℕ) := if x+h+2 ≤ a x then 1 else 0

lemma block_step {h x n : ℕ} (hh : 4 ≤ h) (hx : 4 ≤ x) (hn : period h^2 ≤ n)
    (low : x < 2*n) : Drift.height n * block h (a x) ≤
      Drift.height n * block h x + 89090*n * long h x := by
  by_cases inc : block h x < block h (a x)
  · rw [long, if_pos (crossing hh hx inc), mul_one]
    have le : block h (a x) ≤ block h x + (a x-x) + period h := by
      have := (block_bounds h (a x)).1
      have := (block_bounds h x).2
      omega
    have b := Nat.mul_le_mul_left (Drift.height n) le
    rw [mul_add, mul_add] at b
    have := height_step low
    have := small_period hn
    omega
  exact (Nat.mul_le_mul_left _ (le_of_not_gt inc)).trans (Nat.le_add_right _ _)

end Gaps

end PracticalOrbit
