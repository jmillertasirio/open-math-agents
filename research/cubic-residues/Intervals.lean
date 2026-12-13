import Mathlib.Data.Nat.Basic

/-!
Exact check for fixed sets of primes with arbitrarily large exponents.
The local density at q^e is weight q times (1+err(q,e)/den(q,e)).
An entry (q,l) means every e ≥ l remains possible. In each node we
test the least exponent separately and reinsert a higher lower bound.
The two equal consecutive densities at 3i and 3i+1 share a branch.
-/

namespace CubicResidues.Interval

abbrev Item := ℕ × ℕ

def err (x : Item) : ℕ :=
  let q := x.1
  let r := x.2%3
  if r=0 then q+1 else if r=1 then q^2+q else q^2+1

def den (x : Item) : ℕ := x.1^(x.2+2)

def advance (x : Item) : Item := (x.1, if x.2%3=0 then x.2+2 else x.2+1)

def place (x : Item) : List Item → List Item
  | [] => [x]
  | y::ys =>
    if err x * den y ≥ err y * den x then x::y::ys
    else y::place x ys

def upper : List Item → ℕ × ℕ
  | [] => (1,1)
  | x::xs =>
    let v := upper xs
    ((den x + err x)*v.1,den x * v.2)

def branch : ℕ → ℕ → ℕ → List Item → Bool
  | 0,_,_,_ => false
  | d+1,A,B,xs =>
    decide (A*10^29 > B*(10^29+2)) ||
    decide (A*(upper xs).1 ≤ B*(upper xs).2) ||
    match xs with
    | [] => false
    | x::ys =>
      branch d (A*(den x+err x)) (B*den x) ys &&
      branch d A B (place (advance x) ys)

def base : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | q::qs => let p := base qs
             (q^2*p.1,(q^2+q+1)*p.2)

def initial : List ℕ → List Item
  | [] => []
  | q::qs => place (q, if q=2 then 1 else 2) (initial qs)

def safe (s : List ℕ) : Bool :=
  branch 52 (3*(base s).1) (base s).2 (initial s)

def checkSets : List ℕ → ℕ → List ℕ → Bool
  | [],k,acc => if k=0 then safe acc else true
  | p::ps,k,acc =>
    if k=0 then safe acc
    else checkSets ps (k-1) (p::acc) && checkSets ps k acc

def pool : List ℕ := [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137]

end CubicResidues.Interval

namespace CubicResidues.Interval

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem eleven : checkSets pool 10 [2] = true := by decide +kernel

#print axioms eleven
end CubicResidues.Interval
