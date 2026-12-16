import Mathlib

/-!
# Sound rounding for a finite congruence calculation

A bit at position `i` covers the entire block of natural numbers with quotient
`i` on division by `w`. All roundings are outwards. A zero bit can therefore
rule out a candidate in the exact problem.
-/

namespace PentagonalTail

def tracked (w bits x : ℕ) : Prop := bits.testBit (x / w) = true

/-- Round a closed interval out to the blocks meeting it. -/
def strip (w l h : ℕ) : ℕ :=
  ((1 <<< (h / w + 1 - l / w)) - 1) <<< (l / w)

theorem strip_tracks (w l h x : ℕ) (hl : l ≤ x) (hh : x ≤ h) :
    tracked w (strip w l h) x := by
  have h₁ : l / w ≤ x / w := Nat.div_le_div_right hl
  have h₂ : x / w ≤ h / w := Nat.div_le_div_right hh
  unfold tracked strip
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Upper bounds on a residue in each of the first count periods. -/
def stripes (w p h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => stripes w p h n ||| strip w (n*p) (n*p+h)

theorem stripes_track (w p h n x : ℕ) (hx : x < n*p) (hr : x%p ≤ h) :
    tracked w (stripes w p h n) x := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    rw [Nat.succ_mul] at hx
    unfold tracked
    rw [stripes, Nat.testBit_or, Bool.or_eq_true]
    by_cases hb : x < n*p
    · exact Or.inl (ih hb)
    have hp : 0 < p := by omega
    have hd : x / p = n := le_antisymm (Nat.lt_succ_iff.mp
      ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [Nat.succ_mul] using hx)))
      ((Nat.le_div_iff_mul_le hp).mpr (by omega))
    have he := Nat.div_add_mod x p
    rw [hd, Nat.mul_comm p n] at he
    exact Or.inr (strip_tracks _ _ _ _ (by omega) (by omega))

/-- Allow either sign of a displacement and both possible roundings. -/
def translate (w bits d : ℕ) : ℕ :=
  let q := d / w
  (bits <<< q) ||| (bits <<< (q+1)) ||| (bits >>> q) ||| (bits >>> (q+1))

theorem translate_tracks (w bits d x y : ℕ) (hw : 0 < w)
    (hx : tracked w bits x) (hy : x + d = y ∨ y + d = x) :
    tracked w (translate w bits d) y := by
  unfold tracked at hx ⊢
  simp only [translate, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases hy with he | he
  · have hd := Nat.add_div (a:=x) (b:=d) hw
    rw [he] at hd
    split at hd
    · rw [hd, Nat.add_assoc]
      exact Or.inl (Or.inl (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩))
    · simp only [Nat.add_zero] at hd
      rw [hd]
      exact Or.inl (Or.inl (Or.inl ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩))
  · have hd := Nat.add_div (a:=y) (b:=d) hw
    rw [he] at hd
    split at hd
    · exact Or.inr (by rwa [show d/w+1+y/w = x/w by omega])
    · exact Or.inl (Or.inr (by rwa [show d/w+y/w = x/w by omega]))

def move (w bits g : ℕ) : ℕ → ℕ
  | 0 => bits
  | n + 1 => move w bits g n ||| translate w bits ((n+1)*g)

theorem move_tracks (w bits g n x y : ℕ) (hw : 0 < w)
    (hx : tracked w bits x) (hd : ∃ i ≤ n, x + i*g = y ∨ y + i*g = x) :
    tracked w (move w bits g n) y := by
  obtain ⟨i,hi,he⟩ := hd
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    simp only [hi0,Nat.zero_mul,Nat.add_zero] at he
    rw [move, show y=x by omega]
    exact hx
  | succ n ih =>
    unfold tracked
    rw [move, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · exact Or.inr (translate_tracks _ _ _ _ _ hw hx (h ▸ he))
    · exact Or.inl (ih (by omega))

theorem move_three (w bits g x y : ℕ) (hw : 0 < w)
    (hx : tracked w bits x) (hxg : x < 4*g) (hyg : y < 4*g) (he : x ≡ y [MOD g]) :
    tracked w (move w bits g 3) y := by
  have hg : 0 < g := by omega
  have small (u v : ℕ) (hu : u ≤ v) (hv : v < 4*g) (h : u ≡ v [MOD g]) :
      ∃ i ≤ 3, u+i*g = v := by
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hu).mp h
    rw [Nat.mul_comm] at hi
    have h4 : i*g < 4*g := by omega
    have : i < 4 := Nat.lt_of_mul_lt_mul_right h4
    exact ⟨i, by omega, by omega⟩
  apply move_tracks _ _ _ _ _ _ hw hx
  rcases le_total x y with h | h
  · obtain ⟨i,hi,heq⟩ := small x y h hyg he
    exact ⟨i,hi,Or.inl heq⟩
  · obtain ⟨i,hi,heq⟩ := small y x h hxg he.symm
    exact ⟨i,hi,Or.inr heq⟩

theorem tracked_and {w a b x : ℕ} (ha : tracked w a x) (hb : tracked w b x) :
    tracked w (a &&& b) x := by
  rw [tracked, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨ha,hb⟩

theorem tracked_small {w bits x b : ℕ} (hw : 0 < w) (hx : tracked w bits x)
    (h : bits < 1 <<< b) : x < b*w := by
  rw [Nat.shiftLeft_eq,Nat.one_mul] at h
  apply (Nat.div_lt_iff_lt_mul hw).mp
  by_contra! hle
  have h₀ := Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hle))
  unfold tracked at hx
  simp [hx] at h₀

end PentagonalTail
