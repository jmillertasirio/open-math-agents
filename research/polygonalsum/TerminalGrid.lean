import Shifts

/-!
# The last ternary periods

Normalize by the last power of three where the stable remainders are known.
We split the normalized index into sixteen intervals of length 2^197.
-/

namespace PentagonalTail
namespace Terminal

def quantum : ℕ := 2^197

def grid : ℕ := 2^187

def lower (k : ℕ) : ℕ := k*quantum

def upper (k : ℕ) : ℕ := (k+1)*quantum

/-- The ratio num a / den a is a lower bound for σ(m)/(6m)
when 2m is a power of three times 2^a. The ternary exponent must be at least 4. -/
def num (a : ℕ) : ℕ := 121*(2^a-1)

def den (a : ℕ) : ℕ := 243*2^a

def power (k i : ℕ) : ℕ :=
  let a := max 2 ((upper k / 3^i).log2 + 1)
  if Nat.ble (den a * (upper k)^2) (num a * (2^a*3^i)^2) then a else a+1

def size (k i : ℕ) : ℕ :=
  if i = 0 then (if k < 16 then 2^200 else 2^201)
  else 2^(power k i) * 3^i

def depth (k i : ℕ) : ℕ := min 4 (power k i-2)

def length (k i j : ℕ) : ℕ :=
  let a := power k i - j
  let t := size k i / 2^j
  if j = 0 then lower k
  else min (lower k) (num a * t^2 / (2 * den a * upper k))

def cuts (k i j : ℕ) : ℕ :=
  let t := size k i / 2^j
  stripes grid t (t - length k i j) (2^j)

def combine (k i : ℕ) : ℕ → ℕ
  | 0 => cuts k i 0
  | j+1 => combine k i j &&& cuts k i (j+1)

def states (k : ℕ) : ℕ → ℕ
  | 0 => strip grid 0 (upper k/665)
  | i+1 =>
    let s := size k (i+1)
    move grid (states k i) (s/3) 3 &&& combine k (i+1) (depth k (i+1))

def excluded (k : ℕ) : ℕ :=
  let u := states k 126
  let t := 3^126
  u &&& (translate grid u t ||| translate grid u (3*t) |||
    translate grid u (5*t) ||| translate grid u (7*t))

theorem grid_pos : 0 < grid := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem parameter_check : ∀ k : Fin 16, ∀ i : Fin 126,
    let b := k.val + 8
    let j := i.val + 1
    let p := size b j
    let g := p / 3
    let a := power b j
    2 ≤ a ∧ p ≤ 8 * lower b ∧ den a * upper b ^ 2 ≤ num a * p ^ 2 ∧
    g ∣ size b i.val ∧ g ∣ p ∧ size b i.val ≤ 4*g ∧ p ≤ 4*g := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem end_check : ∀ k : Fin 16,
    let b := k.val+8
    size b 0 ≤ lower b ∧ upper b < 665 * size b 0 ∧ size b 0 ∣ 2^201 ∧
    size b 126 ≤ 8 * 3^126 ∧ 2 ∣ size b 126 ∧ 3^126 ∣ size b 126 := by
  decide +kernel

/- No two surviving blocks can differ by an odd multiple of 3^126. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem excluded_check : ∀ b : Fin 16, excluded (b.val+8) = 0 := by
  decide +kernel

end Terminal
end PentagonalTail
