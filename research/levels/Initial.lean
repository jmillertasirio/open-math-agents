import Quadratic
import D3
import D5
import D9
import D13
import D18
import D23
import D31
import D41
import D54
import D72
import D94
import D121
import D152
import D189
import D237
import D300

/-!
# The entire finite initial range of quotient levels

For q < 30000 the table of affine pairs covers all d ≥ 334.
For 3 ≤ d < 334 the input is at most 9,989,999. We restore
the bounds on the three indices after using a rounded-sum certificate.
-/

namespace Levels.Sweep

theorem first_orders : Block 3 381 :=
  (merge (merge (merge (merge D3.checked D5.checked) (merge D9.checked D13.checked)) (merge (merge D18.checked D23.checked) (merge D31.checked D41.checked))) (merge (merge (merge D54.checked D72.checked) (merge D94.checked D121.checked)) (merge (merge D152.checked D189.checked) (merge D237.checked D300.checked))))

end Levels.Sweep

namespace Levels.Consecutive

open OeisA160324

theorem bounded_indices {q d n : ℕ} (hd : 3 ≤ d) (lim : n < d * (q + 1)) (hit : Solved d n) :
    Reach q d n := by
  obtain ⟨x, y, z, r, p, w⟩ := hit
  have u : T x + T y + T z ≤ q := by
    by_contra! no
    have f := Nat.mul_le_mul_left d (show q + 1 ≤ T x + T y + T z from no)
    rw [unpack] at w
    omega
  have i := index_bound x
  have j := index_bound y
  have k := index_bound z
  exact ⟨x, y, z, by omega, by omega, by omega, by omega, by omega⟩

theorem first_levels {q d : ℕ} (hq : q < 30000) (hd : 3 ≤ d) (t : ℕ) (ht : t < d) :
    Reach q d (d * q + t) := by
  by_cases f : q < 4096
  · exact finite q d t (Nat.zero_le _) f hd ht
  by_cases g : 334 ≤ d
  · exact Finite.Higher.checked q d t (by omega) hq g ht
  have e : d * q + t < d * (q + 1) := by rw [Nat.mul_succ]; omega
  have lo : Sweep.lo d ≤ d * q + t := by
    unfold Sweep.lo
    rw [if_pos (by omega)]
    exact (Nat.mul_le_mul_left d (by omega : 4096 ≤ q)).trans (by omega)
  have hi : d * q + t < 1000000001 :=
    e.trans_le ((Nat.mul_le_mul (by omega : d ≤ 333) (by omega : q + 1 ≤ 30000)).trans (by decide))
  exact bounded_indices hd e (Sweep.first_orders d hd (by omega) _ lo hi)

/-- H1 in the reduction of the fixed-quotient problem. -/
theorem initial_range : OMA.R_OeisA160324_conjecture4_R1_H2_R2.H1 := by
  intro q hq d hd t
  obtain ⟨x, y, z, a, b, c, f, u⟩ := first_levels hq hd t.val t.isLt
  exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, f, by
    change d.val * q + t.val ≤ Sum d.val x y z + (d.val - 2)
    omega⟩

end Levels.Consecutive
