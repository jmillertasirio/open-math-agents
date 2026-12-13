import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Kernel verification of the bounded ranges

Bit b of disk represents a triple of squared length b whose linear form is
d times a square. Bit j of front represents a quadruple of squared length
(w+i)² + j. All operations on natural numbers are reduced by the kernel.
No external computation is needed to justify a set bit.
-/

namespace FourWindows

/-! ## Construction of the masks and finite tests -/

def fan (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => fan r k ||| (1 <<< (10*(k+1)*(k+1)+2*r*(k+1)))

def point (r k : ℕ) := match 1+r with
  | 0 => 0
  | r'+1 => match 1+k with
    | 0 => 0
    | k'+1 => fan r' k'

def low (b : ℕ) : ℕ := (1 <<< b) - 1

def arc (a z K L : ℕ) : ℕ :=
  let h := a-4*z
  let t := 3*h/10
  let x := h-3*t
  let b := t*t+x*x+z*z
  if b < L then point (3*x-t) (min t K) <<< b else 0

def row (a K L : ℕ) : ℕ → ℕ
  | 0 => arc a 0 K L
  | z+1 => row a K L z ||| arc a (z+1) K L

def plate (d K L : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 =>
    let a := d*(s+1)*(s+1)
    plate d K L s ||| row a K L (a/4)

def disk (d S K L : ℕ) := plate d K L S &&& low L

def front (a w : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => a ||| (front a w i >>> (2*(w+i)+1))

def tile (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => tile m i ||| (tile m i <<< (8*2^i))

def verify (a w pattern holes k : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let p := (pattern >>> ((w+i)*(w+i)%8)) &&& low (2*(w+i)+1)
    (decide (i < k) || (p &&& (front a w i ||| (holes >>> ((w+i)*(w+i))))) == p) && verify a w pattern holes k i

def Three (d n : ℕ) := ∃ x y z s : ℕ, x+3*y+4*z = d*s*s ∧ x^2+y^2+z^2 = n

def Four (d n : ℕ) :=
  ∃ x y z w s : ℕ, x+3*y+4*z = d*s*s ∧ x^2+y^2+z^2+w^2 = n

def Box (d m E l r : ℕ) :=
  ∀ w n, l ≤ w → w < r → w*w ≤ n → n < (w+1)*(w+1) →
    m.testBit (n%8) = true → E.testBit n = false → Four d n

def cuts := (1 <<< 2 : ℕ) ||| (1 <<< 6) ||| (1 <<< 10) ||| (1 <<< 86)

/-! ## Soundness of the two masks -/

theorem point_eq (r k : ℕ) : point r k = fan r k := by
  unfold point
  rw [Nat.add_comm 1 r, Nat.add_comm 1 k]

theorem fan_spec (r k j : ℕ) (h : (fan r k).testBit j) :
    ∃ i ≤ k, j = 10*i*i+2*r*i := by
  induction k with
  | zero =>
    rw [fan, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    rw [fan, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := ih h
      exact ⟨i, by omega, rfl⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨k+1, le_rfl, by omega⟩

theorem arc_spec {d s z K L n : ℕ} (hz : 4*z ≤ d*s*s)
    (h : (arc (d*s*s) z K L).testBit n) : Three d n := by
  let b := d*s*s-4*z
  let t := 3*b/10
  let x := b-3*t
  have ht : x+3*t+4*z = d*s*s := by unfold x t b; omega
  have hxt : t ≤ 3*x := by unfold x t; omega
  change (if t*t+x*x+z*z < L then point (3*x-t) (min t K) <<< (t*t+x*x+z*z)
    else 0).testBit n = true at h
  split at h
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, point_eq] at h
    obtain ⟨i, hi, he⟩ := fan_spec _ _ _ h.2
    have hj : i ≤ t := le_trans hi (Nat.min_le_left _ _)
    have hn : n = t*t+x*x+z*z + (10*i*i+2*(3*x-t)*i) := by omega
    refine ⟨x+3*i,t-i,z,s,by omega,?_⟩
    rw [hn]
    apply Int.ofNat_inj.mp
    push_cast [Int.ofNat_sub hj, Int.ofNat_sub hxt]
    ring
  · simp at h

theorem row_spec {d s z K L n : ℕ} (hz : 4*z ≤ d*s*s)
    (h : (row (d*s*s) K L z).testBit n) : Three d n := by
  induction z with
  | zero => exact arc_spec hz h
  | succ z ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih (by omega) h
    · exact arc_spec hz h

theorem plate_spec {d s K L n : ℕ}
    (h : (plate d K L s).testBit n) : Three d n := by
  induction s with
  | zero =>
    rw [plate, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,0,0,0,by simp,h.symm⟩
  | succ s ih =>
    simp only [plate, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · exact row_spec (s := s+1) (by omega) h

theorem disk_spec {d S K L a : ℕ} (ha : disk d S K L = a) :
    ∀ n, a.testBit n → Three d n := by
  intro n h
  rw [← ha, disk, Nat.testBit_and, Bool.and_eq_true] at h
  exact plate_spec h.1

theorem front_spec {d a : ℕ} (ha : ∀ n, a.testBit n → Three d n) (w i j : ℕ)
    (h : (front a w i).testBit j) : Four d ((w+i)*(w+i)+j) := by
  have seed (u v : ℕ) (hv : a.testBit v) : Four d (u*u+v) := by
    obtain ⟨x,y,z,s,hq,he⟩ := ha v hv
    exact ⟨x,y,z,u,s,hq,by rw [he]; ring⟩
  induction i generalizing j with
  | zero => exact seed _ _ h
  | succ i ih =>
    rw [front, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact seed _ _ h
    · rw [Nat.testBit_shiftRight] at h
      convert ih _ h using 1
      ring

/-! ## Checking the intervals between consecutive squares -/

theorem tile_spec (m i n : ℕ) (h : n < 8*2^i) (hb : m.testBit (n%8)) :
    (tile m i).testBit n := by
  induction i generalizing n with
  | zero =>
    have hn : n < 8 := by simpa using h
    rw [Nat.mod_eq_of_lt hn] at hb
    exact hb
  | succ i ih =>
    rw [tile, Nat.testBit_or, Bool.or_eq_true]
    by_cases hn : n < 8*2^i
    · exact Or.inl (ih n hn hb)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hl : 8*2^i ≤ n := by omega
      have ht : (n-8*2^i)%8 = n%8 := by omega
      exact ⟨hl, ih _ (by rw [pow_succ] at h; omega) (by rw [ht]; exact hb)⟩

theorem low_spec {b j : ℕ} (h : j < b) : (low b).testBit j := by
  unfold low
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem verify_at {a w p E k r i : ℕ} (ok : verify a w p E k r)
    (hk : k ≤ i) (hi : i < r) :
    let u := ((p >>> ((w+i)*(w+i)%8)) &&& low (2*(w+i)+1))
    (u &&& (front a w i ||| (E >>> ((w+i)*(w+i))))) = u := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [verify] at ok
    have h := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | ht
    · simpa [Nat.not_lt.mpr hk] using h.1
    · exact ih h.2 ht

theorem window {d a : ℕ} (ha : ∀ n, a.testBit n → Three d n)
    (m E w k r : ℕ) (hi : 2*(w+r)+8 ≤ 65536)
    (ok : verify a w (tile m 13) E k r) : Box d m E (w+k) (w+r) := by
  intro v n hl hr vv vn good outside
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show w ≤ v by omega)
  let j := n - (w+i)*(w+i)
  have hj : n = (w+i)*(w+i)+j := by unfold j; omega
  have hj' : j < 2*(w+i)+1 := by nlinarith
  have hjm : ((w+i)*(w+i)%8+j)%8 = n%8 := by omega
  have bit : ((tile m 13 >>> ((w+i)*(w+i)%8)) &&&
      low (2*(w+i)+1)).testBit j := by
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    exact ⟨tile_spec _ _ _ (by norm_num; omega) (by rw [hjm];exact good), low_spec hj'⟩
  have he := verify_at (i := i) ok (by omega) (by omega)
  change ((_ &&& (front a w i ||| (E >>> ((w+i)*(w+i))))) : ℕ) = _ at he
  have h := congrArg (fun t : ℕ => t.testBit j) he
  rw [Nat.testBit_and, bit, Nat.testBit_or, Nat.testBit_shiftRight, ← hj, outside] at h
  rw [hj]
  exact front_spec ha w i j (by simpa using h)

theorem join {d m E l u r : ℕ} (h : Box d m E l u) (g : Box d m E u r) :
    Box d m E l r := by
  intro w n hl hr
  rcases lt_or_ge w u with hw|hw
  · exact h w n hl hw
  · exact g w n hw hr

theorem lookup {d m E r : ℕ} (h : Box d m E 0 r) {n : ℕ} (hn : n < r*r)
    (good : m.testBit (n%8)) (outside : E.testBit n = false) : Four d n := by
  have hsq := Nat.sqrt_le n
  have hsn := Nat.lt_succ_sqrt n
  exact h _ n (Nat.zero_le _) (by nlinarith) hsq hsn good outside

theorem read1 {r n : ℕ} (h : Box 1 254 0 0 r) (hn : n < r*r) (hd : ¬8 ∣ n) : Four 1 n := by
  refine lookup h hn ?_ (by simp)
  have h8 : n%8 ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  have key : ∀ i : Fin 8, i.val ≠ 0 → (254 : ℕ).testBit i.val := by decide
  exact key ⟨_,Nat.mod_lt n (by decide : 0 < 8)⟩ h8

theorem read2 {r m : ℕ} (h : Box 2 68 cuts 0 r) (hn : 2*m < r*r) (ho : m%2 = 1)
    (he : m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 43) : Four 2 (2*m) := by
  refine lookup h hn ?_ ?_
  · have hs : (2*m)%8 = 2 ∨ (2*m)%8 = 6 := by omega
    rcases hs with ht | ht <;> rw [ht] <;> decide
  · apply Bool.eq_false_iff.mpr
    intro hfail
    simp only [cuts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at hfail
    omega

end FourWindows
