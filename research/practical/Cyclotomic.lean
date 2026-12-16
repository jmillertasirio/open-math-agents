import Step

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- The cofactor in X³ - 1. Using both x and -x will treat X-1
and X+1 with the same factorization. -/
def tri (x : ℤ) := x^2+x+1

def smallFactor (x : ℤ) :=
  tri (x^7) * (x^8-x^7+x^5-x^4+x^3-x+1)

/-- The 105th cyclotomic polynomial, used only in this product identity. -/
def lastFactor (x : ℤ) :=
  x^48+x^47+x^46-x^43-x^42-2*x^41-x^40-x^39+x^36+x^35+x^34+x^33+x^32+x^31-
    x^28-x^26-x^24-x^22-x^20+x^17+x^16+x^15+x^14+x^13+x^12-x^9-x^8-2*x^7-
    x^6-x^5+x^2+x+1

lemma small_id (x : ℤ) : smallFactor x * tri x = tri (x^7)*tri (x^5) := by
  unfold smallFactor tri
  ring

set_option maxHeartbeats 1200000 in
lemma factor_id (x : ℤ) : tri (x^35) = smallFactor x * lastFactor x := by
  unfold tri smallFactor lastFactor tri
  ring

lemma tri_bounds {x : ℤ} (h : 9 ≤ x.natAbs) :
    x.natAbs^2 ≤ 2*(tri x).natAbs ∧ (tri x).natAbs ≤ 2*x.natAbs^2 := by
  have bp := Int.natAbs_add_le x 1
  have up := Int.natAbs_add_le (x^2) (x+1)
  have lo := Int.natAbs_sub_le (tri x) (x+1)
  rw [show tri x - (x+1) = x^2 by unfold tri; ring, Int.natAbs_pow] at lo
  rw [Int.natAbs_pow,← add_assoc] at up
  change (tri x).natAbs ≤ _ at up
  norm_num at bp
  constructor <;> nlinarith

lemma pow_bound {x : ℤ} (h : 9 ≤ x.natAbs) {k : ℕ} (hk : 0 < k) :
    x.natAbs^(k*2) ≤ 2*(tri (x^k)).natAbs ∧ (tri (x^k)).natAbs ≤ 2*x.natAbs^(k*2) := by
  rw [pow_mul,← Int.natAbs_pow]
  exact tri_bounds (by rw [Int.natAbs_pow]; exact h.trans (Nat.le_self_pow hk.ne' _))

end Runs

end PracticalOrbit
