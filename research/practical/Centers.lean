import Seeds

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- Consecutive practical multiples can be placed far enough from both
ends of the desired interval. -/
lemma room {U R A N : ℕ} (hu : 18 ≤ U) (lo : U^2 ≤ N)
    (hr : (U*R)^2 ≤ 4*N) (ha : (U*A)^2 ≤ 9*N) : U*R*A + 2*U ≤ N := by
  have prod : (U*R)*(U*A) ≤ 6*N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,show (6*N)^2 = 4*N*(9*N) by ring]
    exact Nat.mul_le_mul hr ha
  have a : 3*(U*R*A) ≤ N := by
    have l := Nat.mul_le_mul_right (U*R*A) hu
    rw [show U*(U*R*A) = U*R*(U*A) by ring] at l
    omega
  have : 3*U ≤ U^2 := by nlinarith
  omega

lemma place {U R A N : ℕ} (up : 0 < U) (rp : 0 < R) (ap : 1 < A)
    (co : R.Coprime A) (space : U*R*A+2*U ≤ N) (d : ℕ) :
    ∃ t, N+U < U*R*t ∧ U*R*t+U ≤ 2*N ∧ U*R*t ≡ U*d [MOD U*A] := by
  let s := (N+U)/(U*R)
  have lo : N+U < U*R*(s+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < U*R)).mp (Nat.lt_succ_self _)
  have hi : U*R*s ≤ N+U := Nat.mul_div_le _ _
  obtain ⟨w, hw, wa, eq⟩ := residue ap co (A-(R*s%A)+d)
  have c : R*(s+w) ≡ d [MOD A] := by
    rw [mul_add]
    have m := ((Nat.mod_modEq (R*s) A).symm.add eq)
    rw [show R*s%A + (A-R*s%A+d) = A+d by
      have := Nat.mod_lt (R*s) (by omega : 0 < A); omega] at m
    exact m.trans (by simp [Nat.ModEq])
  refine ⟨s+w,lo.trans_le (Nat.mul_le_mul_left _ (by omega)),?_,?_⟩
  · rw [mul_add]
    have := Nat.mul_le_mul_left (U*R) wa
    omega
  rw [mul_assoc]
  exact c.mul_left' _

lemma good_multiple {x U N : ℕ} (p : Ready U) (large : N < U^2) (xp : 0 < x)
    (small : x ≤ 2*N) (div : U ∣ x) : IsPractical x := by
  obtain ⟨t, rfl⟩ := div
  have tp : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at xp; omega
  have m : t ≤ 2*U := by
    apply Nat.le_of_mul_le_mul_left _ p.1
    rw [show U*(2*U) = 2*U^2 by ring]
    omega
  exact ready_iff.mp (p.mul tp m)

/-- Pick a centre X in a prescribed residue class modulo U*A.
All practical numbers near X are multiples of U. -/
theorem place_center {h k r C U R A N : ℕ}
    (eh : h = 3^k) (eu : U = 2*h) (hu : 18 ≤ U) (size : cutoff r+r+2 ≤ N)
    (cover : ∀ i, 0 < i → i ≤ cutoff r → ¬3 ∣ i → i ∣ C)
    (lo : U^2 ≤ N) (rp : 1 < R) (ap : 1 < A) (dr : C ∣ R) (two : 2 ∣ R)
    (co : R.Coprime A) (rr : Ready (U*R)) (lr : N < (U*R)^2)
    (ur : (U*R)^2 ≤ 4*N) (ua : (U*A)^2 ≤ 9*N) (d : ℕ) :
    ∃ X, N+U < X ∧ X+U ≤ 2*N ∧ IsPractical X ∧ 4 ∣ X ∧ U*C ∣ X ∧
      Isolated X h r ∧ X ≡ U*d [MOD U*A] := by
  obtain ⟨t,low,high,eq⟩ := place (by omega : 0 < U) (by omega : 0 < R) ap co
    (room hu lo ur ua) d
  have four : 4 ∣ U*R := Nat.mul_dvd_mul (show 2 ∣ U by rw [eu]; exact dvd_mul_right _ _) two
  have dv : h*C ∣ U*R := Nat.mul_dvd_mul (by rw [eu]; exact dvd_mul_left _ _) dr
  exact ⟨_,low,high,good_multiple rr lr (by omega) (by omega) (dvd_mul_right _ _),
    dvd_mul_of_dvd_left four _, dvd_mul_of_dvd_left (mul_dvd_mul_left U dr) _,
    isolated_of_multiple eh (by omega) cover
      (dvd_mul_of_dvd_left dv _),eq⟩

end Gaps

end PracticalOrbit
