import Pigeon

/-!
# An explicit density bound, uniform in the required accuracy

Start with a smooth integer just below d containing a large power b^N.
Replacing b by a, one factor at a time, more than spans a factor of two.
-/
namespace PentagonalTail
namespace Factor
namespace Gaps

theorem grow {a b : ℕ} (hab : b < a) (n : ℕ) :
    b^n*(b+n) ≤ a^n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : b*(b+n.succ) ≤ (b+n)*a :=
      (show b*(b+n.succ) ≤ (b+n)*(b+1) by nlinarith).trans (Nat.mul_le_mul_left _ hab)
    rw [pow_succ,pow_succ]
    calc
      _ = b^n*(b*(b+n.succ)) := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ b^n*((b+n)*a) := Nat.mul_le_mul_left _ h
      _ = b^n*(b+n)*a := by ring
      _ ≤ a^n*b*a := Nat.mul_le_mul_right a ih
      _ = _ := by ring

theorem double {a b n : ℕ} (hb : 0 < b) (hab : b < a) (hn : b ≤ n) :
    2*b^n ≤ a^n := by
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [show 2*b^n*b = b^n*(b+b) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn b)).trans (grow hab n)

theorem crossing {a b R d : ℕ} (ha : Good a) (hb : Good b)
    (hr : R*a ≤ (R+1)*b) (n t : ℕ) (ht : Good t)
    (h₁ : (2*(2^200*3^67))*t*b^n ≤ d) (h₂ : d < (2*(2^200*3^67))*t*a^n) :
    ∃ i j : ℕ, 200 ≤ i ∧ 67 ≤ j ∧ d < 2*(2^i*3^j) ∧
      R*(2*(2^i*3^j)) ≤ (R+1)*d := by
  induction n generalizing t with
  | zero => rw [pow_zero] at h₁ h₂; omega
  | succ n ih =>
    let S := 2*(2^200*3^67)
    rw [pow_succ] at h₁ h₂
    by_cases hit : d < S*(t*a*b^n)
    · obtain ⟨u,v,he⟩ := (ht.mul ha).mul (hb.pow n)
      have he' : 2*(2^(200+u)*3^(67+v)) = S*(t*a*b^n) := by
        unfold S
        rw [he,pow_add,pow_add]
        ring
      refine ⟨200+u,67+v,by omega,by omega,he'.symm ▸ hit,?_⟩
      rw [he']
      calc
        _ = (R*a)*(S*t*b^n) := by ring
        _ ≤ ((R+1)*b)*(S*t*b^n) := Nat.mul_le_mul_right _ hr
        _ = (R+1)*(S*t*(b^n*b)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h₁
    refine ih (t*a) (ht.mul ha) ?_ ?_
    · change S*(t*a)*b^n ≤ d
      rw [Nat.mul_assoc S]
      exact le_of_not_gt hit
    · convert h₂ using 1
      ring

def reserve (R : ℕ) : ℕ := (2*(2^200*3^67))*(9^R)^(9^R)

theorem explicit_within {C d : ℕ} (hc : 0 < C) (hd : reserve (8*C) ≤ d) :
    Within C d := by
  obtain ⟨a,b,ha,hb,hb',hab,hn,hr⟩ := pair (by positivity : 0 < 8*C)
  let n := 9^(8*C)
  let F := (2*(2^200*3^67))*b^n
  have hf : 0 < F := by unfold F; positivity
  have hle : F ≤ d := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn n)).trans hd
  let j := Nat.log 2 (d/F)
  have hj : 2^j*F ≤ d := (Nat.le_div_iff_mul_le hf).mp
    (Nat.pow_log_le_self 2 (Nat.div_pos hle hf).ne')
  have hu : d < 2^(j+1)*F := (Nat.div_lt_iff_lt_mul hf).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  refine crossing ha hb hr n (2^j) ⟨j,0,by simp⟩ ?_ ?_
  · convert hj using 1
    unfold F
    ring
  · refine hu.trans_le ?_
    unfold F
    rw [pow_succ,show 2^j*2*((2*(2^200*3^67))*b^n) =
      2*(2^200*3^67)*2^j*(2*b^n) by ring]
    exact Nat.mul_le_mul_left _ (double hb' hab hn)

end Gaps
end Factor
end PentagonalTail
