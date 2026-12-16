import Concentration
import Capacity

/-!
# From a failed representation to the finite residue calculation

A large modulus in this part is a period for the index. Its half divides
the prospective practical summand.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421

def Scale (K w : ℕ) : Prop :=
  (∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ w = 2^a * 3^b) ∧
    13*unitSize*w ≤ 20*K ∧ 10*K ≤ 7*unitSize*w

theorem scale_pos {K w : ℕ} (s : Scale K w) : 0 < w := by
  obtain ⟨a,b,_,_,rfl⟩ := s.1
  positivity

theorem index_modulus {K w i j : ℕ} (s : Scale K w) (hi : i ≤ 98) (hj : j ≤ 5) :
    ∃ m, w * (period i / 2^j) = 2*m ∧ m ≤ 4*K ∧
      ∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ m = 2^a * 3^b := by
  obtain ⟨⟨a,b,ha,hb,he⟩,hs,_⟩ := s
  obtain ⟨hx,_,hu,_⟩ := period_spec hi
  let m := 2^(a+(exponent i-j-1)) * 3^(b+i)
  have h : w * (period i / 2^j) = 2*m := by
    rw [he,halve_eq i j hi hj,
        show exponent i-j = exponent i-j-1+1 by omega, pow_succ']
    dsimp [m]
    rw [pow_add, pow_add]
    ring
  refine ⟨m,h,?_,_,_,by exact ha.trans (Nat.le_add_right _ _),
    hb.trans (Nat.le_add_right _ _),rfl⟩
  have hu' := (Nat.div_le_self (period i) (2^j)).trans hu.le
  have ht := Nat.mul_le_mul_left w hu'
  rw [h,show w*(2*unitSize) = 2*(unitSize*w) by ring] at ht
  rw [Nat.mul_assoc] at hs
  omega

theorem scaled_limit {K w t m : ℕ} (s : Scale K w) (ht : t ≤ unitSize)
    (hm : w*t = 2*m) : width t * w ≤ K ∧ 50*K*(width t * w) ≤ 49*m^2 := by
  have hq : 0 < unitSize := by decide
  have hw := scale_pos s
  have hd : 20*unitSize*width t ≤ 7*t^2 := Nat.mul_div_le _ _
  have hsmall : 20 * width t ≤ 7 * unitSize := by
    apply Nat.le_of_mul_le_mul_left _ hq
    have ht2 := Nat.pow_le_pow_left ht 2
    nlinarith only [hd,ht2]
  constructor
  · have h := Nat.mul_le_mul_right w hsmall
    have hz := s.2.1
    rw [Nat.mul_assoc] at hz
    rw [Nat.mul_assoc,Nat.mul_assoc] at h
    omega
  · calc
      50*K*(width t*w) = (10*K)*(5*width t*w) := by ring
      _ ≤ (7*unitSize*w)*(5*width t*w) := Nat.mul_le_mul_right _ s.2.2
      _ ≤ 49*m^2 := by
        have h := Nat.mul_le_mul_right (7*w^2) hd
        have h₂ := congrArg (fun x : ℕ => x^2) hm
        nlinarith only [h,h₂]

theorem to_blocks {w X t u : ℕ} (hw : 0 < w)
    (h : X%(w*t) + u*w < w*t) : X/w%t ≤ t-u := by
  rw [← Nat.mod_mul_right_div_self]
  by_cases ht : u ≤ t
  · have h' : X%(w*t) < (t-u)*w := by
      rw [Nat.sub_mul, Nat.mul_comm t w]
      omega
    exact ((Nat.div_lt_iff_lt_mul hw).mpr h').le
  · have : t*w ≤ u*w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm t w] at this
    omega

theorem screened_of_failure {n K X w : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (s : Scale K w) :
    Screened (X / w) := by
  intro i hi j hj
  have hw := scale_pos s
  obtain ⟨m,he,hm,hs⟩ := index_modulus s hi hj
  unfold limit
  apply to_blocks hw
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero,Nat.div_one] at he
    have h₁ := Nat.mul_le_mul_left w (period_spec hi).2.1
    rw [he,Nat.mul_comm w] at h₁
    have h₂ := s.2.2
    rw [Nat.mul_assoc] at h₂
    have hl : 5*K ≤ 7*m := by omega
    have h₃ := cap_main hb hx bad hs hm hl
    have hq : 13*unitSize/20*w ≤ K := by
      have h := Nat.mul_le_mul_right w (Nat.div_mul_le_self (13*unitSize) 20)
      have h' : 13*unitSize/20*w*20 ≤ 20*K := by
        rw [Nat.mul_right_comm]
        exact h.trans s.2.1
      omega
    simp only [pow_zero, Nat.div_one, if_true, he]
    omega
  · have htwo : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
    have ht : period i / 2^j ≤ unitSize := by
      have h := (period_spec hi).2.2.1
      have h' := Nat.mul_le_mul_left unitSize htwo
      rw [Nat.mul_comm unitSize 2] at h'
      exact ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (h.trans_le h')).le
    obtain ⟨hk,hsize⟩ := scaled_limit s ht he
    have h := cap_tail hb hx bad hs hm hk hsize
    simpa only [he, if_neg hj0] using h

/-- The same small remainder occurs at each adjacent pair in the middle. -/
theorem remainder_pair {n K X w : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (s : Scale K w) (i : ℕ) (hl : 52 ≤ i) (hu : i < 64) :
    X % (w*period i) = X % (w*period (i+1)) ∧ 2*(X % (w*period i)) < K := by
  have h := screened_of_failure hb hx bad s
  have hw := scale_pos s
  have hd (p : ℕ) : X%(w*p) = w*(X/w%p) + X%w := by
    have he := Nat.div_add_mod (X%(w*p)) w
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at he
    exact he.symm
  rw [hd,hd]
  constructor
  · rw [rigid_step h i hl hu]
  · have h₁ := concentrated h i hl hu.le
    have h₂ := Nat.mul_le_mul_left w (show 20*(X/w%period i)+1 ≤ unitSize by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 20,Nat.mul_comm w unitSize] at h₂
    have h₃ := s.2.1
    rw [Nat.mul_assoc] at h₃
    have h₄ : 20 ≤ unitSize := by decide
    have h₅ := Nat.mul_le_mul_right w h₄
    have h₆ := Nat.mod_lt X hw
    omega

end PentagonalTail
