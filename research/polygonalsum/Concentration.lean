import Shifts

/-!
# An interval of 99 smooth moduli

At each consecutive pair the periods share the factor `period (i+1) / 3`.
The masks propagate all possible remainders, in both directions. Each period
also puts restrictions on the residues modulo its first five halvings.
-/

namespace PentagonalTail

def unitSize : ℕ := 2^168

def blockSize : ℕ := 2^155

def exponent (i : ℕ) : ℕ := 168 - (3^i : ℕ).log2

def period (i : ℕ) : ℕ := 2^(exponent i) * 3^i

def width (t : ℕ) : ℕ := 7*t^2 / (20*unitSize)

def limit (p j : ℕ) : ℕ :=
  let t := p / 2^j
  t - (if j = 0 then 13*unitSize/20 else width t)

def band (p j : ℕ) : ℕ := stripes blockSize (p / 2^j) (limit p j) (2^j)

def filterMask (p : ℕ) : ℕ → ℕ
  | 0 => band p 0
  | j+1 => filterMask p j &&& band p (j+1)

def mask (i : ℕ) : ℕ := filterMask (period i) 5

def leftBits : ℕ → ℕ
  | 0 => mask 0
  | i+1 => mask (i+1) &&& move blockSize (leftBits i) (period (i+1)/3) 3

def rightBits : ℕ → ℕ
  | 0 => mask 98
  | i+1 => mask (97-i) &&& move blockSize (rightBits i) (period (98-i)/3) 3

def Screened (X : ℕ) : Prop :=
  ∀ i ≤ 98, ∀ j ≤ 5, X % (period i / 2^j) ≤ limit (period i) j

theorem block_pos : 0 < blockSize := by decide

/- All discrete facts about the successive periods used in the propagation. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem period_check : ∀ v : Fin 99,
    let i := v.val
    let p := period i
    let g := period (i+1)/3
    6 ≤ exponent i ∧ unitSize ≤ p ∧ p < 2*unitSize ∧
    g ∣ p ∧ g ∣ period (i+1) ∧ p ≤ 4*g ∧ period (i+1) ≤ 4*g := by
  decide +kernel

/- The simultaneous masks fit into the first 400 blocks in the middle thirteen positions. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem filter_check : ∀ v : Fin 13,
    let i := v.val+52
    Nat.blt (leftBits i &&& rightBits (98-i)) (1 <<< 400) = true := by
  decide +kernel

theorem period_spec {i : ℕ} (hi : i ≤ 98) :
    6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize ∧
    period (i+1)/3 ∣ period i ∧ period (i+1)/3 ∣ period (i+1) ∧
    period i ≤ 4*(period (i+1)/3) ∧ period (i+1) ≤ 4*(period (i+1)/3) :=
  period_check ⟨i,by omega⟩

theorem period_positive (i : ℕ) : 0 < period i := by unfold period; positivity

theorem halve_eq (i j : ℕ) (hi : i ≤ 98) (hj : j ≤ 5) :
    period i / 2^j = 2^(exponent i - j) * 3^i := by
  have he := (period_spec hi).1
  have hp : period i = 2^j * (2^(exponent i-j) * 3^i) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ exponent i)]
    rfl
  rw [hp, Nat.mul_div_cancel_left _ (by positivity)]

theorem band_sound {X : ℕ} (h : Screened X) (i j : ℕ) (hi : i ≤ 98) (hj : j ≤ 5) :
    tracked blockSize (band (period i) j) (X % period i) := by
  have he := (period_spec hi).1
  have hd : 2^j * (period i / 2^j) = period i := by
    rw [halve_eq i j hi hj, ← Nat.mul_assoc, ← pow_add,
      Nat.add_sub_of_le (by omega : j ≤ exponent i)]
    rfl
  apply stripes_track
  · rw [hd]
    exact Nat.mod_lt _ (period_positive i)
  · have hv : period i / 2^j ∣ period i := dvd_of_mul_left_eq _ hd
    rw [Nat.mod_mod_of_dvd _ hv]
    exact h i hi j hj

theorem mask_sound {X : ℕ} (h : Screened X) (i : ℕ) (hi : i ≤ 98) :
    tracked blockSize (mask i) (X % period i) := by
  suffices ∀ j ≤ 5, tracked blockSize (filterMask (period i) j) (X % period i) from
    this 5 le_rfl
  intro j hj
  induction j with
  | zero => exact band_sound h i 0 hi hj
  | succ j ih =>
    rw [filterMask]
    exact tracked_and (ih (by omega)) (band_sound h i (j+1) hi hj)

theorem near (X i : ℕ) (hi : i ≤ 98) :
    let g := period (i+1)/3
    X % period i < 4*g ∧ X % period (i+1) < 4*g ∧
    (X % period i) ≡ (X % period (i+1)) [MOD g] := by
  obtain ⟨_,_,_,hd,he,hp,hq⟩ := period_spec hi
  refine ⟨(Nat.mod_lt _ (period_positive i)).trans_le hp,
    (Nat.mod_lt _ (period_positive (i+1))).trans_le hq, ?_⟩
  exact ((Nat.mod_modEq _ _).of_dvd hd).trans ((Nat.mod_modEq _ _).of_dvd he).symm

theorem left_sound {X : ℕ} (h : Screened X) (i : ℕ) (hi : i ≤ 98) :
    tracked blockSize (leftBits i) (X % period i) := by
  induction i with
  | zero => exact mask_sound h 0 hi
  | succ i ih =>
    rw [leftBits]
    obtain ⟨hp,hq,he⟩ := near X i (by omega)
    exact tracked_and (mask_sound h _ hi)
      (move_three _ _ _ _ _ block_pos (ih (by omega)) hp hq he)

theorem right_sound {X : ℕ} (h : Screened X) (j : ℕ) (hj : j ≤ 98) :
    tracked blockSize (rightBits j) (X % period (98-j)) := by
  induction j with
  | zero => exact mask_sound h 98 le_rfl
  | succ j ih =>
    have h₁ : 98 - (j+1) = 97-j := by omega
    have h₂ : 97-j+1 = 98-j := by omega
    rw [rightBits,h₁]
    have ha := near X (97-j) (by omega)
    rw [h₂] at ha
    obtain ⟨hp,hq,he⟩ := ha
    exact tracked_and (mask_sound h _ (by omega))
      (move_three _ _ _ _ _ block_pos (ih (by omega)) hq hp he.symm)

/-- The middle residues lie in the first twentieth of the common scale. -/
theorem concentrated {X : ℕ} (h : Screened X) (i : ℕ) (hl : 52 ≤ i) (hu : i ≤ 64) :
    20 * (X % period i) < unitSize := by
  have hf := filter_check ⟨i-52,by omega⟩
  change Nat.blt (leftBits (i-52+52) &&& rightBits (98-(i-52+52))) (1 <<< 400) = true at hf
  rw [Nat.sub_add_cancel hl, Nat.blt_eq] at hf
  have hr := right_sound h (98-i) (by omega)
  rw [show 98-(98-i) = i by omega] at hr
  have hb := tracked_small block_pos (tracked_and (left_sound h i (by omega)) hr) hf
  have : 20 * (400 * blockSize) ≤ unitSize := by decide
  omega

/-- Any two successive residues in the middle must agree as natural numbers. -/
theorem rigid_step {X : ℕ} (h : Screened X) (i : ℕ) (hl : 52 ≤ i) (hu : i < 64) :
    X % period i = X % period (i+1) := by
  have hs := (period_spec (i:=i+1) (by omega)).2.1
  have ha := concentrated h i hl hu.le
  have hb := concentrated h (i+1) (by omega) hu
  have he := (near X i (by omega)).2.2
  have : 20 ≤ unitSize := by decide
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt (by omega : X % period i < period (i+1)/3),
       Nat.mod_eq_of_lt (by omega : X % period (i+1) < period (i+1)/3)] at he

end PentagonalTail
