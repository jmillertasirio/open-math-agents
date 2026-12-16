import Screen
/-!
# Overlapping scales

The ratio 14/13 between the ends of a scale interval is wide enough
to reach two consecutive ternary exponents with the middle windows.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421

/-- An integral covering of the segment from 2^20 to 2^21. -/
theorem twelve (K D : ℕ) (hl : 1048576*D ≤ K) (hu : K < 2097152*D) :
    ∃ a b : ℕ, b ≤ 11 ∧ 13*(2^a*3^b)*D ≤ 20*K ∧ 10*K ≤ 7*(2^a*3^b)*D := by
  by_cases h0 : 10*K ≤ 11010048*D
  · refine ⟨19,1,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h1 : 10*K ≤ 11757312*D
  · refine ⟨8,8,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h2 : 10*K ≤ 12386304*D
  · refine ⟨16,3,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h3 : 10*K ≤ 13226976*D
  · refine ⟨5,10,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h4 : 10*K ≤ 13934592*D
  · refine ⟨13,5,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h5 : 10*K ≤ 14680064*D
  · refine ⟨21,0,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h6 : 10*K ≤ 15676416*D
  · refine ⟨10,7,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h7 : 10*K ≤ 16515072*D
  · refine ⟨18,2,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h8 : 10*K ≤ 17635968*D
  · refine ⟨7,9,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h9 : 10*K ≤ 18579456*D
  · refine ⟨15,4,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h10 : 10*K ≤ 19840464*D
  · refine ⟨4,11,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h11 : 10*K ≤ 20901888*D
  · refine ⟨12,6,by decide,?_,?_⟩ <;> norm_num <;> omega
  refine ⟨20,1,by decide,?_,?_⟩ <;> norm_num <;> omega

set_option maxRecDepth 4096 in
theorem scale_for {K b : ℕ} (hb : 67 ≤ b) (hs : 2^200 * 3^b ≤ K) :
    ∃ a i : ℕ, 52 ≤ i ∧ i < 64 ∧ Scale K (2^a * 3^(b-i)) := by
  let F := unitSize * 2^26 * 3^(b-63)
  have hf : 0 < F := by dsimp [F,unitSize]; positivity
  have hle : F ≤ K := by
    have ht : unitSize*2^26 ≤ 2^200 := by decide
    have hu : 3^(b-63) ≤ 3^b := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul ht hu).trans hs
  let j := Nat.log 2 (K/F)
  have hpos : 0 < K/F := Nat.div_pos hle hf
  have hj : 2^j*F ≤ K := (Nat.le_div_iff_mul_le hf).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hu : K < 2^(j+1)*F := (Nat.div_lt_iff_lt_mul hf).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let D := 2^j * unitSize * 2^6 * 3^(b-63)
  have hd : 1048576 * D = 2^j*F := by dsimp [D,F]; ring
  have ht : 2097152 * D = 2^(j+1)*F := by dsimp [D,F]; ring
  obtain ⟨u,v,hv,hl,hu'⟩ := twelve K D (hd.trans_le hj) (hu.trans_eq ht.symm)
  let a := j+6+u
  let i := 63-v
  have hi : 52 ≤ i ∧ i < 64 := by dsimp [i]; omega
  have hm : 2^u*3^v*D = unitSize*(2^a*3^(b-i)) := by
    rw [show b-i = b-63+v by dsimp [i]; omega, pow_add 3 (b-63) v]
    dsimp [D,a]
    rw [pow_add, pow_add 2 j 6]
    ring
  have ha : 6 ≤ a := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hbi : 4 ≤ b-i := by clear * - hb hi; omega
  refine ⟨a,i,hi.1,hi.2,⟨a,b-i,ha,hbi,rfl⟩,?_,?_⟩
  · simpa only [Nat.mul_assoc 13,hm] using hl
  · simpa only [Nat.mul_assoc 7,hm] using hu'

/-- A remainder strictly below half the index bound at a period of size at least K. -/
def SmallRemainder (X K b d : ℕ) : Prop :=
  2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^b ∧ X % (2^a*3^b) = d

theorem adjacent {n K X b : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (hr : 67 ≤ b) (hu : 2^200 * 3^b ≤ K) :
    ∃ d, SmallRemainder X K b d ∧ SmallRemainder X K (b+1) d := by
  obtain ⟨a,i,hi,hi',s⟩ := scale_for hr hu
  let w := 2^a * 3^(b-i)
  have make (j : ℕ) (hj : j ≤ 98) (r : ℕ) (he : b-i+j = r) :
      ∃ t : ℕ, w*period j = 2^t * 3^r ∧ K ≤ w*period j := by
    have h := Nat.mul_le_mul_left w (period_spec hj).2.1
    have h₁ : 10*K ≤ 7 * unitSize * w := s.2.2
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_comm w unitSize] at h
    refine ⟨a+exponent j,?_,by omega⟩
    rw [← he, pow_add, pow_add]
    unfold period
    dsimp [w]
    ring
  obtain ⟨t,ht,h₀⟩ := make i (by omega) b (by omega)
  obtain ⟨u,hu',h₁⟩ := make (i+1) (by omega) (b+1) (by omega)
  obtain ⟨he,hd⟩ := remainder_pair hb hx bad s i hi hi'
  change X%(w*period i) = X%(w*period (i+1)) at he
  rw [ht] at h₀
  rw [hu'] at h₁
  exact ⟨_,⟨hd,t,h₀,by rw [← ht]⟩,⟨hd,u,h₁,by rw [← hu']; exact he.symm⟩⟩

theorem remainder_unique {X K b d e : ℕ} (h : SmallRemainder X K b d)
    (g : SmallRemainder X K b e) : d = e := by
  obtain ⟨hd,a,ha,he⟩ := h
  obtain ⟨hf,c,hc,hg⟩ := g
  rcases le_total a c with h | h
  · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b))
    rw [hg, he, Nat.mod_eq_of_lt (by omega : e < 2^a * 3^b)] at hu
    exact hu.symm
  · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b))
    rw [he, hg, Nat.mod_eq_of_lt (by omega : d < 2^c * 3^b)] at hu
    exact hu

/-- All the ternary layers in the indicated range have the same small remainder. -/
theorem stable {n K X B : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (hl : 67 ≤ B) (hu : 2^200 * 3^B ≤ K) :
    ∃ d, ∀ b, 67 ≤ b → b ≤ B → SmallRemainder X K b d := by
  have hr (b : ℕ) (h : b ≤ B) : 2^200 * 3^b ≤ K :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)).trans hu
  obtain ⟨d,h₀,_⟩ := adjacent hb hx bad le_rfl (hr 67 hl)
  refine ⟨d,?_⟩
  intro b h1 h2
  induction b, h1 using Nat.le_induction with
  | base => exact h₀
  | succ b h ih =>
    have h' : b ≤ B := by omega
    obtain ⟨e,he,he'⟩ := adjacent hb hx bad h (hr b h')
    exact remainder_unique he (ih h') ▸ he'

end PentagonalTail
