import Tally

/-!
# Simultaneous evaluation of the finite bounds

Use one base-2^64 digit for each length. The digit bound is independent
of the certificate, since a length-l word has at most 3^l possibilities.
-/

namespace TriCount

def base : ℕ := 18446744073709551616

def collect (T : Exclusions) : ℕ → List ℕ → ℕ
  | 0, w => if reject T w then 0 else 1
  | k+1, w => if reject T w then 0 else
      1 + base*(collect T k (0::w) + collect T k (1::w) + collect T k (2::w))

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | k+1, f => f 0 + base*pack k (fun i => f (i+1))

theorem pack_sum (k : ℕ) (f g : ℕ → ℕ) :
    pack k (fun i => f i + g i)=pack k f + pack k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,pack,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem pack_nothing (k : ℕ) : pack k (fun _ => 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,ih,mul_zero,add_zero]

theorem packed (T : Exclusions) (k : ℕ) (w : List ℕ) :
    collect T k w=pack k (fun i => tally T i w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases h : reject T w
    · have e : (fun i => tally T (i+1) w) = (fun i =>
          tally T i (0::w) + tally T i (1::w) + tally T i (2::w)) := by
        funext i
        simp only [tally,h,Bool.false_eq_true,↓reduceIte]
      rw [collect,pack,e,pack_sum,pack_sum,ih,ih,ih,tally,h]
      rfl
    · have e : (fun i => tally T i w) = (fun _ => 0) := by
        funext i
        cases i <;> simp only [tally,h,↓reduceIte]
      rw [e,pack_nothing,collect,h]
      rfl

theorem gross (T : Exclusions) (k : ℕ) (w : List ℕ) : tally T k w≤3^k := by
  induction k generalizing w with
  | zero => rw [tally,pow_zero]; split <;> omega
  | succ k ih =>
    rw [tally,pow_succ]
    split
    · exact Nat.zero_le _
    have a := ih (0::w)
    have b := ih (1::w)
    have c := ih (2::w)
    omega

theorem unpack {k l : ℕ} (f : ℕ → ℕ) (b : l ≤ k) (h : ∀ i, i ≤ k → f i < base) :
    (pack k f / base^l)%base=f l := by
  induction l generalizing k f with
  | zero =>
    rw [pow_zero,Nat.div_one]
    cases k with
    | zero => exact Nat.mod_eq_of_lt (h 0 (by omega))
    | succ k => rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (fun i => f (i+1)) (by omega) (fun i u => h _ (by omega))

theorem extract {T : Exclusions} {n l a x : ℕ} (h : valid T=true)
    (c : collect T n []=x) (u : 3^n<base) (v : l≤n)
    (b : (x / base^l)%base ≤ a) : Bound l a := by
  rw [← c,packed,unpack _ v] at b
  · exact finite h b
  intro i w
  exact lt_of_le_of_lt ((gross T i []).trans (Nat.pow_le_pow_right (by decide) w)) u

end TriCount
