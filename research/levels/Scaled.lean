import Round

/-!
# Checking the smaller orders by a sweep

The mask has a bit for each sum of the first two terms and a remainder.
Shifting the current mask right by the difference of consecutive third
terms moves the origin. A new copy of the initial mask gives the new
possibilities at the current third index.
-/

namespace Levels.Sweep

theorem zero {g : ℕ} (hp : 0 < g) (d : ℕ) : rnd g d 0 = 0 := by
  unfold rnd
  apply Nat.div_eq_of_lt
  simp only [poly, T, Nat.choose_zero_succ, mul_zero, add_zero, zero_add]
  omega

def low (n : ℕ) := (1 <<< n) - 1
def mask (g d x : ℕ) : ℕ :=
  let bits := low (slack g d + 1)
  let first : ℕ → ℕ := Nat.rec bits (fun i p => p ||| (bits <<< rnd g d (i + 1)))
  let second : ℕ → ℕ := Nat.rec (first x)
    (fun i p => p ||| (first x <<< rnd g (d + 1) (i + 1)))
  second x

theorem low_bit {w i : ℕ} : (low w).testBit i = true ↔ i < w := by
  rw [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem mask_ok {g d x n : ℕ} (hp : 0 < g) (e : (mask g d x).testBit n = true) :
    ∃ i j r, r ≤ slack g d ∧ rnd g d i + rnd g (d + 1) j + r = n := by
  let bits := low (slack g d + 1)
  let first : ℕ → ℕ := Nat.rec bits (fun i p => p ||| (bits <<< rnd g d (i + 1)))
  let second : ℕ → ℕ := Nat.rec (first x)
    (fun i p => p ||| (first x <<< rnd g (d + 1) (i + 1)))
  have a (j k : ℕ) (h : (first j).testBit k = true) :
      ∃ i r, r ≤ slack g d ∧ rnd g d i + r = k := by
    induction j with
    | zero =>
      have s := low_bit.mp (show (low (slack g d + 1)).testBit k from h)
      exact ⟨0, k, by omega, by simp [zero hp]⟩
    | succ j ih =>
      rw [show first (j + 1) = first j ||| (bits <<< rnd g d (j + 1)) from rfl,
        Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have s := low_bit.mp h.2
      exact ⟨j + 1, k - rnd g d (j + 1), by omega, by omega⟩
  have b (z : ℕ) (h : (second z).testBit n = true) :
      ∃ i j r, r ≤ slack g d ∧ rnd g d i + rnd g (d + 1) j + r = n := by
    induction z with
    | zero =>
      obtain ⟨i, r, u, v⟩ := a x n h
      exact ⟨i, 0, r, u, by simpa [zero hp] using v⟩
    | succ z ih =>
      rw [show second (z + 1) = second z ||| (first x <<< rnd g (d + 1) (z + 1)) from rfl,
        Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨i, r, u, v⟩ := a x _ h.2
      exact ⟨i, z + 1, r, u, by omega⟩
  exact b x e

def swept (d g x b : ℕ) : ℕ → ℕ :=
  let m := mask g d x
  Nat.rec m (fun r p => m ||| (p >>> delta g d (b + r)))

def good (d g x b k : ℕ) : ℕ → Bool :=
  Nat.rec true (fun r h =>
    let w := low (delta g d (b + r))
    (decide (r < k) || (w &&& swept d g x b r) == w) && h)

theorem swept_ok {d g b x z n : ℕ} (hp : 0 < g) (h : (swept d g x b z).testBit n = true) :
    Approx d g (rnd g (d + 2) (b + z) + n) := by
  have one {k m : ℕ} (e : (mask g d x).testBit m) : Approx d g (rnd g (d + 2) k + m) := by
    obtain ⟨a, j, r, u, v⟩ := mask_ok hp e
    refine ⟨a, j, k, r, u, ?_⟩
    rw [←v]
    omega
  induction z generalizing n with
  | zero => exact one h
  | succ z ih =>
    rw [show swept d g x b (z + 1) = mask g d x ||| (swept d g x b z >>> delta g d (b + z)) from rfl,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h|h
    · exact one h
    rw [←add_assoc, jump, add_assoc]
    exact ih h

theorem good_ok {d g x b k z : ℕ} (hp : 0 < g) (h : good d g x b k z) :
    ∀ n, rnd g (d + 2) (b + k) ≤ n → n < rnd g (d + 2) (b + z) → Approx d g n := by
  have mon : Monotone (rnd g (d + 2)) := monotone_nat_of_le_succ fun i => by
    rw [jump]
    omega
  induction z with
  | zero =>
    intro n u v
    have := mon (show b + 0 ≤ b + k by omega)
    omega
  | succ z ih =>
    rw [show good d g x b k (z + 1) = ((decide (z < k) || (low (delta g d (b + z)) &&&
      swept d g x b z) == low (delta g d (b + z))) && good d g x b k z) from rfl,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro n u hn
    by_cases e : n < rnd g (d + 2) (b + z)
    · exact ih h.2 n u e
    have hk : ¬z < k := by
      intro bad
      have := mon (by omega : b + (z + 1) ≤ b + k)
      omega
    let m := n - rnd g (d + 2) (b + z)
    rw [←add_assoc, jump] at hn
    have s := low_bit.mpr (by unfold m; omega : m < delta g d (b + z))
    have p := congrArg (fun i : ℕ => i.testBit m) (h.1.resolve_left hk)
    simp only [Nat.testBit_and, s, Bool.true_and] at p
    rw [show n = rnd g (d + 2) (b + z) + m by unfold m; omega]
    exact swept_ok hp p

def Part (d lo hi : ℕ) := ∀ n, lo ≤ n → n < hi → Solved d n

def test (d g x b k z lo hi : ℕ) : Bool :=
  decide (0 < g ∧ 4 * g ≤ d + 2 ∧ rnd g (d + 2) (b + k) * g ≤ lo ∧ hi ≤ rnd g (d + 2) (b + z) * g) &&
    good d g x b k z

theorem verified {d g x b k z lo hi : ℕ} (h : test d g x b k z lo hi) : Part d lo hi := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨p, u, r, w⟩, e⟩ := h
  intro n l t
  apply lift p u
  exact good_ok p e _ ((Nat.le_div_iff_mul_le p).mpr (r.trans l))
    ((Nat.div_lt_iff_lt_mul p).mpr (t.trans_le w))

theorem join {d a b c : ℕ} (s : Part d a b) (t : Part d b c) : Part d a c := by
  intro n l h
  rcases lt_or_ge n b with v|v
  · exact s n l v
  exact t n v h

end Levels.Sweep
