import Mathlib.Data.Nat.Factorial.Basic

namespace CubicResidues.Check

/- The parameters A, B encode the current equation
   A * cubes y = B*y + 2 for the unprocessed part y. -/

def scan (keep take : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,i => keep i && (take i || scan keep take n (i+1))

def probable (p : ℕ) : Bool := p.gcd (Nat.factorial (min (p-1) 100)) == 1

def cost (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => q
  | 2 => q^2-q+1
  | e+3 => q^(e+2)*(q-1)+cost q e

def finalTest (N A B lo : ℕ) : Bool :=
  let x := A/(A-B)
  let q := x-(if x%6=0 then 1 else 0)
  decide (lo ≤ q) && (q%6 == 5) && ((A-2)%q == 0) &&
    scan (fun e => decide (B*q^e ≤ N)) (fun e => A*cost q e == B*q^e+2) 40 2

def search (N : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | 1,A,B,lo => finalTest N A B lo
  | k+2,A,B,lo =>
    let lb := max lo (A/(A-B)-1)
    scan (fun i =>
       let q := 6*i+5
       decide (q*(A-B) < (k+2)*A) && decide (B*q^(2*(k+2)) ≤ N))
      (fun i =>
        let q := 6*i+5
        probable q && scan (fun e => decide (B*q^e*(q+6)^(2*(k+1)) ≤ N))
          (fun e =>
            let a := A*cost q e
            let b := B*q^e
            (e%3 != 1) && decide (b < a) && search N (k+1) a b (q+6))
          40 2)
      1000000 (lb/6)

def block (N t start len : ℕ) : Bool :=
  scan (fun j =>
      let p := 6*j+1
      decide (p*((p+3)/2)^(2*t) ≤ N))
    (fun j =>
      let p := 6*j+1
      probable p && search N t (p+2) p ((p+3)/2))
    len start

def row (N t : ℕ) : Bool := block N t 1 10000

def possible (N : ℕ) : Bool :=
  scan (fun t => decide (7*5^(2*t) ≤ N)) (row N) 20 3

/-- Join two disjoint, consecutive negative certificates. If a
condition fails early, the rest of that scan is irrelevant. -/
theorem append {keep take : ℕ → Bool} {n m i : ℕ}
    (a : scan keep take n i = false) (b : scan keep take m (i+n) = false) :
    scan keep take (n+m) i = false := by
  induction n generalizing i with
  | zero => simpa using b
  | succ n ih =>
    rw [Nat.succ_add,scan]
    rw [scan] at a
    cases hk : keep i with
    | false => rfl
    | true =>
      rw [hk,Bool.true_and,Bool.or_eq_false_iff] at a
      rw [Bool.true_and,a.1,Bool.false_or]
      exact ih a.2 (by rw [show i+1+n=i+(n+1) by omega]; exact b)

theorem parts {N t i n m : ℕ} (a : block N t i n=false) (b : block N t (i+n) m=false) :
    block N t i (n+m)=false := append a b

end CubicResidues.Check
