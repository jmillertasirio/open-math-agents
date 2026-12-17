import FactorScreen

/-!
# Overlapping scales for multiples of c

The bounds include the factor c. Keeping the right-hand inequality
on each period lets us compare two offsets modulo the smooth part.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

set_option maxRecDepth 4096 in
theorem frame_for {K c b : ℕ} (hc : 0 < c) (hb : 67 ≤ b)
    (hs : c*(2^194*3^(b-63)) ≤ K) :
    ∃ a i : ℕ, 52 ≤ i ∧ i < 64 ∧ Frame K c (2^a * 3^(b-i)) := by
  let F := c*(unitSize * 2^26 * 3^(b-63))
  have hf : 0 < F := by dsimp [F,unitSize]; positivity
  have hle : F ≤ K := by
    change c*(unitSize * 2^26 * 3^(b-63)) ≤ K
    rwa [show unitSize * 2^26 = 2^194 by decide]
  let j := Nat.log 2 (K/F)
  have hpos : 0 < K/F := Nat.div_pos hle hf
  have hj : 2^j*F ≤ K := (Nat.le_div_iff_mul_le hf).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hu : K < 2^(j+1)*F := (Nat.div_lt_iff_lt_mul hf).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let D := c*(2^j * unitSize * 2^6 * 3^(b-63))
  have hd : 1048576 * D = 2^j*F := by dsimp [D,F]; ring
  have ht : 2097152 * D = 2^(j+1)*F := by dsimp [D,F]; ring
  obtain ⟨u,v,hv,hl,hu'⟩ := twelve K D (hd.trans_le hj) (hu.trans_eq ht.symm)
  let a := j+6+u
  let i := 63-v
  have hi : 52 ≤ i ∧ i < 64 := by dsimp [i]; omega
  have hm : 2^u*3^v*D = unitSize*(c*(2^a*3^(b-i))) := by
    rw [show b-i = b-63+v by dsimp [i]; omega, pow_add 3 (b-63) v]
    dsimp [D,a]
    rw [pow_add, pow_add 2 j 6]
    ring
  have ha : 6 ≤ a := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hbi : 4 ≤ b-i := by clear * - hb hi; omega
  refine ⟨a,i,hi.1,hi.2,⟨a,b-i,ha,hbi,rfl⟩,?_,?_⟩
  · simpa only [Nat.mul_assoc 13,hm] using hl
  · simpa only [Nat.mul_assoc 7,hm] using hu'

def Small (X K c b d : ℕ) : Prop :=
  2*d < K ∧ ∃ a : ℕ, K ≤ c*(2^a*3^b) ∧ c*(2^a*3^b) ≤ 4*K ∧ X%(c*(2^a*3^b)) = d

theorem adjacent {n K X c b : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (hr : 67 ≤ b) (hu : c*(2^194*3^(b-63)) ≤ K) :
    ∃ d, Small X K c b d ∧ Small X K c (b+1) d := by
  obtain ⟨a,i,hi,hi',s⟩ := frame_for hc hr hu
  let w := c*(2^a*3^(b-i))
  have make (j : ℕ) (hj : j ≤ 98) (r : ℕ) (he : b-i+j = r) :
      ∃ t : ℕ, w*period j = c*(2^t*3^r) ∧ K ≤ w*period j ∧ w*period j ≤ 4*K := by
    have h := Nat.mul_le_mul_left w (period_spec hj).2.1
    have h' := Nat.mul_le_mul_left w (period_spec hj).2.2.1.le
    have h₁ : 10*K ≤ 7*unitSize*w := s.2.2
    have h₂ : 13*unitSize*w ≤ 20*K := s.2.1
    rw [Nat.mul_assoc] at h₁ h₂
    rw [Nat.mul_comm w unitSize] at h
    rw [Nat.mul_left_comm w 2,Nat.mul_comm w unitSize] at h'
    refine ⟨a+exponent j,?_,by omega,by omega⟩
    rw [← he,pow_add,pow_add]
    unfold period
    dsimp [w]
    ring
  obtain ⟨t,ht,h₀⟩ := make i (by omega) b (by omega)
  obtain ⟨u,hu',h₁⟩ := make (i+1) (by omega) (b+1) (by omega)
  obtain ⟨he,hd⟩ := remainder_pair hb hc hsz hx bad s i hi hi'
  change X%(w*period i) = X%(w*period (i+1)) at he
  rw [ht] at h₀
  rw [hu'] at h₁
  exact ⟨_,⟨hd,t,h₀.1,h₀.2,by rw [← ht]⟩,⟨hd,u,h₁.1,h₁.2,by rw [← hu']; exact he.symm⟩⟩

theorem unique {X K c b d e : ℕ} (h : Small X K c b d) (g : Small X K c b e) : d = e := by
  obtain ⟨hd,a,ha,_,he⟩ := h
  obtain ⟨hf,r,hr,_,hg⟩ := g
  rcases le_total a r with h | h
  · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_left c
      (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b)))
    rw [hg,he,Nat.mod_eq_of_lt (by omega : e < c*(2^a*3^b))] at hu
    exact hu.symm
  · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_left c
      (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b)))
    rw [he,hg,Nat.mod_eq_of_lt (by omega : d < c*(2^r*3^b))] at hu
    exact hu

theorem stable {n K X c B : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (hl : 67 ≤ B) (hu : c*(2^194*3^(B-63)) ≤ K) :
    ∃ d, ∀ b, 67 ≤ b → b ≤ B → Small X K c b d := by
  have hr (b : ℕ) (h : b ≤ B) : c*(2^194*3^(b-63)) ≤ K :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _)))).trans hu
  obtain ⟨d,h₀,_⟩ := adjacent hb hc hsz hx bad le_rfl (hr 67 hl)
  refine ⟨d,?_⟩
  intro b h1 h2
  induction b, h1 using Nat.le_induction with
  | base => exact h₀
  | succ b h ih =>
    have h' : b ≤ B := by omega
    obtain ⟨e,he,he'⟩ := adjacent hb hc hsz hx bad h (hr b h')
    exact unique he (ih h') ▸ he'

end Factor
end PentagonalTail
