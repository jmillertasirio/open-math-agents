import Vectors

/-!
# The two finite transfers

We reduce each input coordinate up to sign to the interval from 0 to 60
modulo 120. The check on each integral matrix includes the weighted Gram
matrix identity and the determinant. All tests below are reduced by Lean's
kernel, including the two grids of 61³ tests. In the second grid, a failed
transfer to odd z restricts z and x modulo 12.
-/

namespace Nona

def fromDiagonal : List M := [
  ⟨⟨20,-40,-20⟩,⟨36,-24,12⟩,⟨56,56,-8⟩⟩,
  ⟨⟨20,-40,-20⟩,⟨48,24,0⟩,⟨28,-56,20⟩⟩,
  ⟨⟨20,-40,20⟩,⟨36,-24,-12⟩,⟨56,56,8⟩⟩,
  ⟨⟨20,-40,20⟩,⟨48,24,0⟩,⟨28,-56,-20⟩⟩,
  ⟨⟨20,40,-20⟩,⟨36,24,12⟩,⟨56,-56,-8⟩⟩,
  ⟨⟨20,40,-20⟩,⟨48,-24,0⟩,⟨28,56,20⟩⟩,
  ⟨⟨20,40,20⟩,⟨36,24,-12⟩,⟨56,-56,8⟩⟩,
  ⟨⟨20,40,20⟩,⟨48,-24,0⟩,⟨28,56,-20⟩⟩,
  ⟨⟨40,-20,-20⟩,⟨24,-36,12⟩,⟨56,56,8⟩⟩,
  ⟨⟨40,-20,-20⟩,⟨24,48,0⟩,⟨56,-28,20⟩⟩,
  ⟨⟨40,-20,20⟩,⟨24,-36,-12⟩,⟨56,56,-8⟩⟩,
  ⟨⟨40,-20,20⟩,⟨24,48,0⟩,⟨56,-28,-20⟩⟩,
  ⟨⟨40,20,-20⟩,⟨24,-48,0⟩,⟨56,28,20⟩⟩,
  ⟨⟨40,20,-20⟩,⟨24,36,12⟩,⟨56,-56,8⟩⟩,
  ⟨⟨40,20,20⟩,⟨24,-48,0⟩,⟨56,28,-20⟩⟩,
  ⟨⟨40,20,20⟩,⟨24,36,-12⟩,⟨56,-56,-8⟩⟩,
  ⟨⟨40,-50,-10⟩,⟨24,36,-12⟩,⟨56,14,22⟩⟩,
  ⟨⟨40,-50,10⟩,⟨24,36,12⟩,⟨56,14,-22⟩⟩,
  ⟨⟨40,50,-10⟩,⟨24,-36,-12⟩,⟨56,-14,22⟩⟩,
  ⟨⟨40,50,10⟩,⟨24,-36,12⟩,⟨56,-14,-22⟩⟩,
  ⟨⟨50,-40,-10⟩,⟨36,24,12⟩,⟨14,56,-22⟩⟩,
  ⟨⟨50,-40,10⟩,⟨36,24,-12⟩,⟨14,56,22⟩⟩,
  ⟨⟨50,40,-10⟩,⟨36,-24,12⟩,⟨14,-56,-22⟩⟩,
  ⟨⟨50,40,10⟩,⟨36,-24,-12⟩,⟨14,-56,22⟩⟩,
  ⟨⟨5,-20,-25⟩,⟨18,-48,6⟩,⟨77,28,-1⟩⟩,
  ⟨⟨5,-20,25⟩,⟨18,-48,-6⟩,⟨77,28,1⟩⟩,
  ⟨⟨5,20,-25⟩,⟨18,48,6⟩,⟨77,-28,-1⟩⟩,
  ⟨⟨5,20,25⟩,⟨18,48,-6⟩,⟨77,-28,1⟩⟩,
  ⟨⟨20,-65,-5⟩,⟨48,18,-6⟩,⟨28,-7,29⟩⟩,
  ⟨⟨20,-65,5⟩,⟨48,18,6⟩,⟨28,-7,-29⟩⟩,
  ⟨⟨20,-5,-25⟩,⟨48,-18,6⟩,⟨28,77,1⟩⟩,
  ⟨⟨20,-5,25⟩,⟨48,-18,-6⟩,⟨28,77,-1⟩⟩,
  ⟨⟨40,-55,-5⟩,⟨24,6,18⟩,⟨56,49,-13⟩⟩,
  ⟨⟨40,-55,5⟩,⟨24,6,-18⟩,⟨56,49,13⟩⟩,
  ⟨⟨40,55,-5⟩,⟨24,-6,18⟩,⟨56,-49,-13⟩⟩,
  ⟨⟨40,55,5⟩,⟨24,-6,-18⟩,⟨56,-49,13⟩⟩,
  ⟨⟨55,-40,-5⟩,⟨6,24,-18⟩,⟨49,56,13⟩⟩,
  ⟨⟨55,-40,5⟩,⟨6,24,18⟩,⟨49,56,-13⟩⟩,
  ⟨⟨55,40,5⟩,⟨6,-24,18⟩,⟨49,-56,-13⟩⟩]

def fromEven : List M := [
  ⟨⟨120,0,0⟩,⟨0,48,-72⟩,⟨0,168,48⟩⟩,
  ⟨⟨120,0,0⟩,⟨0,48,72⟩,⟨0,168,-48⟩⟩,
  ⟨⟨20,0,-100⟩,⟨0,120,0⟩,⟨140,0,20⟩⟩,
  ⟨⟨20,0,100⟩,⟨0,120,0⟩,⟨140,0,-20⟩⟩,
  ⟨⟨70,-100,-50⟩,⟨60,0,60⟩,⟨70,140,-50⟩⟩,
  ⟨⟨70,-100,50⟩,⟨60,0,-60⟩,⟨70,140,50⟩⟩,
  ⟨⟨70,100,-50⟩,⟨60,0,60⟩,⟨70,-140,-50⟩⟩,
  ⟨⟨70,100,50⟩,⟨60,0,-60⟩,⟨70,-140,50⟩⟩,
  ⟨⟨40,-80,-80⟩,⟨48,96,-24⟩,⟨112,-56,64⟩⟩,
  ⟨⟨40,-80,80⟩,⟨48,96,24⟩,⟨112,-56,-64⟩⟩,
  ⟨⟨40,80,-80⟩,⟨48,-96,-24⟩,⟨112,56,64⟩⟩,
  ⟨⟨40,80,80⟩,⟨48,-96,24⟩,⟨112,56,-64⟩⟩,
  ⟨⟨30,-60,-90⟩,⟨36,-96,36⟩,⟨126,84,6⟩⟩,
  ⟨⟨30,-60,90⟩,⟨36,-96,-36⟩,⟨126,84,-6⟩⟩,
  ⟨⟨30,60,-90⟩,⟨36,96,36⟩,⟨126,-84,6⟩⟩,
  ⟨⟨30,60,90⟩,⟨36,96,-36⟩,⟨126,-84,-6⟩⟩]

def integral (a : V) (A : M) : Bool :=
  decide (A.u.dot a % 120 = 0) && decide (A.v.dot a % 120 = 0) &&
  decide (A.w.dot a % 120 = 0)

def toOdd (a : V) (A : M) : Bool :=
  integral a A && decide ((A.w.quot 2).dot a % 120 = 60)

def fromA (i j k : ℕ) : Bool :=
  (7*i*i+7*j*j+k*k) % 120 != 119 ||
    fromDiagonal.any (integral ⟨i,j,k⟩)

def fromB (i j k : ℕ) : Bool :=
  (21*i*i+35*j*j+15*k*k) % 120 != 119 || k%2 == 1 ||
    (k%12 == 0 && (i%12 == 2*j%12 || (i+2*j)%12 == 0)) ||
    fromEven.any (toOdd ⟨i,j,k⟩)

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_get {f : ℕ → Bool} {n : ℕ} (e : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at e
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact e.1
    · exact ih e.2 i h

def rows (f : ℕ → ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  every (fun j => every (f i j) 61) 61

def grid (f : ℕ → ℕ → ℕ → Bool) : Bool := every (rows f) 61

theorem grid_get {f : ℕ → ℕ → ℕ → Bool} (h : grid f = true) {i j k : ℕ}
    (hi : i ≤ 60) (hj : j ≤ 60) (hk : k ≤ 60) : f i j k = true := by
  have e : rows f i = true := every_get h i (Nat.lt_succ_of_le hi)
  have d : every (f i j) 61 = true := every_get e j (Nat.lt_succ_of_le hj)
  exact every_get d k (Nat.lt_succ_of_le hk)

theorem gram_first : fromDiagonal.all (gramOK first) = true := by decide +kernel

theorem gram_even : fromEven.all (fun A => gramOK target A &&
    decide ((A.w.quot 2).scale 2 = A.w)) = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem gridA : grid fromA = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem gridB : grid fromB = true := by decide +kernel

end Nona
