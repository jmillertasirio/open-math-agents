import Layers

/-!
# Separation of the two small remainders

Agreement at the largest ternary modulus and opposite parity ensure a
positive lower bound for at least one of the remainders.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421

def ratioBound : ℕ := 3 * 2^200

theorem remainder_info {K X B d : ℕ} (hl : 2^200*3^B ≤ K)
    (h : SmallRemainder X K B d) :
    X%2 = d%2 ∧ X%(3^B) = d%(3^B) := by
  obtain ⟨_,a,ha,he⟩ := h
  have hv : 2^200 ≤ 2^a := Nat.le_of_mul_le_mul_right (hl.trans ha) (by positivity)
  have ha' : 0 < a := by
    by_contra! hn
    rw [show a=0 by omega] at hv
    norm_num at hv
  have h₂ : 2 ∣ 2^a*3^B := dvd_mul_of_dvd_left (dvd_pow_self _ ha'.ne') _
  rw [← he,Nat.mod_mod_of_dvd _ h₂,Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  exact ⟨rfl,rfl⟩

theorem separated {n K B : ℕ} (hb : Boundary n K) (bad : ¬IsRepresentable n)
    (hl : 67 ≤ B) (hu : 2^200*3^B ≤ K) :
    ∃ X d, Supply n K X ∧ 3^B ≤ d ∧ ∀ b, 67 ≤ b → b ≤ B → SmallRemainder X K b d := by
  obtain ⟨X,Y,hx,hy,he,hne⟩ := supplies n K
  obtain ⟨d,hd⟩ := stable hb hx bad hl hu
  obtain ⟨e,he'⟩ := stable hb hy bad hl hu
  by_cases hd' : 3^B ≤ d
  · exact ⟨X,d,hx,hd',hd⟩
  by_cases hv : 3^B ≤ e
  · exact ⟨Y,e,hy,hv,he'⟩
  obtain ⟨hx₂,hx₃⟩ := remainder_info hu (hd B hl le_rfl)
  obtain ⟨hy₂,hy₃⟩ := remainder_info hu (he' B hl le_rfl)
  have h₁ : 3^B ≤ K := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  have h₂ : B ≤ 4*K := by
    have : B < 3^B := Nat.lt_pow_self (by decide)
    omega
  have hxy : X%(3^B) = Y%(3^B) := he.of_dvd (pow_dvd_pow 3 h₂)
  rw [hx₃,hy₃,Nat.mod_eq_of_lt (by omega : d < 3^B),
    Nat.mod_eq_of_lt (by omega : e < 3^B)] at hxy
  exact False.elim (hne (hx₂.trans (hxy.symm ▸ hy₂.symm)))

/-- The final ternary exponent is chosen so that 3^B is comparable to K. -/
theorem last_layer {K : ℕ} (hk : 2^200 * 3^67 ≤ K) :
    ∃ B, 67 ≤ B ∧ 2^200*3^B ≤ K ∧ K < ratioBound * 3^B := by
  let B := Nat.log 3 (K/2^200)
  have hp : 3^67 ≤ K/2^200 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm])
  have hb : 67 ≤ B := Nat.le_log_of_pow_le (by decide) hp
  have hx : 3^B ≤ K/2^200 := Nat.pow_log_le_self 3 (by omega)
  have hu : K/2^200 < 3^(B+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨B,hb,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hx
  · have hd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^200)).mp hu
    rw [pow_succ] at hd
    unfold ratioBound
    convert hd using 1
    ring

end PentagonalTail
