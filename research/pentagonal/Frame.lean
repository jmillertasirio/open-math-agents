import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bit masks for sums with a triangular and a pentagonal part

A set bit of pairMask certifies an actual pair of indices. At row i, bit r of
front represents c*(start+i)² + r. Subtracting consecutive squares gives
the right shift from the previous row. The second mask records two solutions
with distinct middle indices. Each new intersection uses a current-row
solution and a strictly earlier one.
-/

namespace PentaBound

def low (d : ℕ) := (1 <<< d) - 1

def tri (x : ℕ) := x*(x+1)/2

def pen (s : Bool) (k : ℕ) := if s then k*(3*k+1)/2 else k*(3*k-1)/2

def tMask : ℕ → ℕ
  | 0 => 1
  | i+1 => tMask i ||| (1 <<< tri (i+1))

def pairs (s : Bool) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k+1 => pairs s t k ||| (t <<< pen s (k+1))

def pairMask (s : Bool) (x k d : ℕ) := pairs s (tMask x) k &&& low d

def width (c y : ℕ) := c*(2*y+1)

def front (a c start : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => a ||| (front a c start i >>> width c (start+i))

def second (a c start : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    (second a c start i >>> width c (start+i)) |||
      (a &&& (front a c start i >>> width c (start+i)))

def verify (two : Bool) (a c start skip : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let w := low (width c (start+i))
    let f := if two then second a c start i else front a c start i
    (decide (i<skip) || (w &&& f) == w) && verify two a c start skip i

end PentaBound
