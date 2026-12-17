import Carry

namespace DigitPairs
namespace Rotation

abbrev M := P^2

theorem shifted {R t x u : ℕ} (he : x+R*u ≡ t [MOD M*R])
    (y v : ℕ) (hy : y+R*u ≡ t+R*v [MOD M*R]) :
    y ≡ x+R*v [MOD M*R] := by
  have h := hy.trans (he.symm.add_right (R*v))
  rw [add_right_comm x] at h
  exact Nat.ModEq.add_right_cancel' (R*u) h

theorem common {R : ℕ} (hR : 0 < R) (x u : ℕ) : ∃ t < M*R, t+R*u ≡ x [MOD M*R] := by
  have hQ : 0 < M*R := Nat.mul_pos (by decide) hR
  let a := x+(M*R-1)*(R*u)
  refine ⟨a%(M*R),Nat.mod_lt _ hQ,?_⟩
  have he : a+R*u = x+M*R*(R*u) := by
    unfold a
    rw [add_assoc,← Nat.succ_mul,show (M*R-1).succ = M*R by omega]
  have ht : a%(M*R) ≡ a [MOD M*R] := Nat.mod_mod _ _
  apply (ht.add_right (R*u)).trans
  rw [he]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (M*R) (R*u))).add_left x

theorem snap_div {R m a b : ℕ} (hR : 0 < R) (t h : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a*((a*b)*t/R+(a*b)*h)/(m*(a*b)) = a*(t+R*h)/(m*R) := by
  have he : (a*b)*t/R+(a*b)*h = (a*b)*(t+R*h)/R := by
    rw [mul_add, mul_left_comm (a*b) R, Nat.add_mul_div_left _ _ hR]
  rw [he,show m*(a*b) = a*(m*b) by ring, Nat.mul_div_mul_left _ _ ha,
    Nat.div_div_eq_div_mul,show R*(m*b) = b*(m*R) by ring,
    show a*b*(t+R*h) = b*(a*(t+R*h)) by ring]
  exact Nat.mul_div_mul_left _ _ hb

theorem snap_digit {R n i : ℕ} (hR : 0 < R) (t h : ℕ) (hi : i < n) :
    digitAt (M*10^n) (10^n*t/R+10^n*h) i = digitAt (M*R) (t+R*h) i := by
  rw [digit_formula,digit_formula,show (10 : ℕ)^n = 10^(i+1)*10^(n-(i+1)) by
    rw [← pow_add,Nat.add_sub_of_le hi],snap_div hR t h (by positivity) (by positivity)]

theorem snap_gap {R n i : ℕ} (hR : 0 < R) (t h : ℕ) (hi : i+1 < n) :
    gapAt (M*10^n) (10^n*t/R+10^n*h) i = gapAt (M*R) (t+R*h) i := by
  rw [gapAt,gapAt,snap_digit hR _ _ (by omega : i < n),snap_digit hR _ _ hi]

end Rotation
end DigitPairs
