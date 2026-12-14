import Strip

/-!
# Finite levels with unbounded order

For fixed x,y,z the sum is affine in d. Two triples can certify the
entire interval d*q,...,d*q+d-1 for many consecutive d at once. It
suffices to verify the endpoints of the claimed range of d or, at an
infinite endpoint, the inequality of slopes.

The use of two triples follows the proof of the 60-level step in
proofs/OeisA160324.conjecture4.R1.H2.R1.H1.lean. That proof checks
all d individually. Here each 64-bit entry stores two triples and an
upper endpoint, and the last entry of every row extends to infinity.
-/

namespace Levels.Finite

structure Line where
  slope : ℕ
  start : ℕ

def eval (a : Line) (d : ℕ) := a.slope * d + a.start

def precedes (a b : Line) (lo hi : ℕ) : Bool :=
  decide (eval a lo ≤ eval b lo) &&
    if hi = 0 then decide (a.slope ≤ b.slope) else decide (eval a hi ≤ eval b hi)

variable {d lo hi q : ℕ}

theorem within {a b : Line} (f : precedes a b lo hi)
    (l : lo ≤ d) (h : hi = 0 ∨ d ≤ hi) : eval a d ≤ eval b d := by
  obtain ⟨s, u⟩ := Bool.and_eq_true_iff.mp f
  have v := of_decide_eq_true s
  by_cases e : hi = 0
  · rw [if_pos e] at u
    have g := of_decide_eq_true u
    unfold eval at *
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    nlinarith only [v, Nat.mul_le_mul_right k g]
  rw [if_neg e] at u
  have w := of_decide_eq_true u
  have r := h.resolve_left e
  rcases l.eq_or_lt with rfl|g
  · exact v
  unfold eval at *
  zify at g r v w ⊢
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < hi - lo by omega)
  linear_combination ((hi : ℤ) - d) * v + ((d : ℤ) - lo) * w

def digit (q code j : ℕ) := ((code >>> (8 * j)) % 256) % (q + 2)

def line (q code : ℕ) : Line :=
  let x := digit q code 0
  let y := digit q code 1
  let z := digit q code 2
  ⟨T x + T y + T z, x + y + z + T y + 2 * T z⟩

theorem realize (q d code : ℕ) :
    Strip q d (eval (line q code) d) (eval (line q code) d) := by
  have pos (i : ℕ) : digit q code i ≤ q + 1 := by
    unfold digit
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  apply single (pos 0) (pos 1) (pos 2)
  rw [unpack]
  simp only [line, eval, mul_comm]

def pair (q lo hi a b : ℕ) : Bool :=
  let u := line q a
  let v := line q b
  let last : Line := ⟨u.slope + 1, u.start⟩
  precedes u ⟨q, 0⟩ lo hi &&
  precedes ⟨q, 1⟩ v lo hi &&
  precedes ⟨v.slope, v.start + 1⟩ last lo hi

theorem pair_ok {a b : ℕ} (e : pair q lo hi a b)
    (l : lo ≤ d) (h : hi = 0 ∨ d ≤ hi) (t : ℕ) (ht : t < d) :
    Reach q d (d * q + t) := by
  simp only [pair, Bool.and_eq_true] at e
  obtain ⟨⟨e₁, e₃⟩, e₄⟩ := e
  have s := within e₁ l h
  have v := within e₃ l h
  have r := within e₄ l h
  have p := realize q d a
  have u := realize q d b
  simp only [eval, add_mul, one_mul, add_zero] at s v r p u
  rw [Nat.mul_comm d q]
  exact p.join u (by omega) _ (by omega) (by omega)

def check (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, start, data =>
    let stop := data % 65536
    pair q start stop (data >>> 16) (data >>> 40) &&
      (decide (stop = 0) || check q n (stop + 1) (data >>> 64))

theorem check_ok {n data : ℕ} (e : check q n lo data)
    (l : lo ≤ d) (t : ℕ) (ht : t < d) : Reach q d (d * q + t) := by
  induction n generalizing lo data with
  | zero => contradiction
  | succ n ih =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    by_cases h : data % 65536 = 0 ∨ d ≤ data % 65536
    · exact pair_ok e.1 l h t ht
    exact ih (e.2.resolve_left (by omega)) (by omega)

def validate (start first : ℕ) : List ℕ → Bool
  | [] => true
  | row::rows => check start 64 first row && validate (start + 1) first rows

def Section (m n first : ℕ) : Prop :=
  ∀ q d t, m ≤ q → q < n → first ≤ d → t < d → Reach q d (d * q + t)

theorem section_of {start first : ℕ} (rows : List ℕ) (e : validate start first rows) :
    Section start (start + rows.length) first := by
  induction rows generalizing start with
  | nil =>
    intro q d t a b
    simp at b
    omega
  | cons r rows ih =>
    intro q d t a b l u
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp e
    rcases a.eq_or_lt with rfl|g
    · exact check_ok head l t u
    rw [List.length_cons] at b
    exact ih tail q d t g (by omega) l u

theorem merge {m n k f : ℕ} (a : Section m n f) (b : Section n k f) : Section m k f := by
  intro q d t p r x y
  rcases lt_or_ge q n with u|u
  · exact a q d t p u x y
  exact b q d t u r x y

end Levels.Finite
