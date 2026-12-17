import Witness

namespace DigitPairs

/-- At most one carry is possible when adding two fractions. -/
theorem carry {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) :
    a/Q + b/Q ≤ (a+b)/Q ∧ (a+b)/Q ≤ a/Q + b/Q + 1 := by
  have ha := Nat.mul_div_le a Q
  have hb := Nat.mul_div_le b Q
  have hu := Nat.lt_mul_div_succ a hQ
  have hv := Nat.lt_mul_div_succ b hQ
  rw [Nat.mul_add,Nat.mul_one] at hu hv
  constructor
  · apply (Nat.le_div_iff_mul_le hQ).mpr
    rw [mul_comm,Nat.mul_add]
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hQ).mpr
    rw [mul_comm, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem sum_residue {Q a b c d : ℕ} (hQ : 0 < Q)
    (h : a+b ≡ c+d [MOD Q]) :
    (10*(a%Q)/Q + 10*(b%Q)/Q + 9*(10*(c%Q)/Q + 10*(d%Q)/Q) + 1) % 10 ≤ 2 := by
  have h1 := carry hQ (10*a) (10*b)
  have h2 := carry hQ (10*c) (10*d)
  have he : (10*a+10*b)/Q%10 = (10*c+10*d)/Q%10 := by
    rw [← Nat.mul_add,← Nat.mul_add,←strip,←strip]
    exact congrArg (fun v => 10*v/Q) (show (a+b)%Q = (c+d)%Q from h)
  rw [strip,strip,strip,strip]
  omega

theorem Tracks.residue {Q x y : ℕ} (H : Tracks Q x y) {a : ℕ} (i : ℕ)
    (ha : 10^i ≡ a [MOD Q]) :
    jump (100*(a*x%Q)/Q) = 10*(a*y%Q)/Q := by
  have h1 := ha.mul_right x
  have h2 := ha.mul_right y
  unfold Nat.ModEq at h1 h2
  rw [← h1,← h2,H i]

theorem Tracks.four {Q x y a b c : ℕ} (H : Tracks Q x y) (hQ : 0 < Q)
    (i j k : ℕ) (ha : 10^i ≡ a [MOD Q]) (hb : 10^j ≡ b [MOD Q])
    (hc : 10^k ≡ c [MOD Q]) (h : 1+a ≡ b+c [MOD Q]) :
    let f := fun n => jump (100*(n%Q)/Q)
    (f x + f (a*x) + 9*(f (b*x)+f (c*x)) + 1) % 10 ≤ 2 := by
  dsimp only
  have h0 := H 0
  rw [pow_zero,one_mul,one_mul] at h0
  rw [h0,H.residue i ha,H.residue j hb,H.residue k hc]
  apply sum_residue hQ
  simpa only [Nat.add_mul,one_mul] using h.mul_right y

end DigitPairs
