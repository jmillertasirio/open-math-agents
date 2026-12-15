import Runs

/-!
# Prefixes after singleton runs

The age is the number of initial singleton runs. Only a lower bound
on the age is needed. Use the Fibonacci numbers starting at 2,3.
-/

namespace Gaps
namespace Rank

def Single (p : ℕ) : List ℕ → Prop
  | [] => True
  | q::_ => p ≠ q

def Age : ℕ → List ℕ → Prop
  | 0, _ => True
  | _+1, [] => False
  | k+1, p::l => Single p l ∧ Age k l

def fib : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | k+2 => fib (k+1) + fib k

variable {k j p q : ℕ} {l : List ℕ}

theorem age_length (h : Age k l) : k ≤ l.length := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons p l => exact Nat.succ_le_succ (ih h.2)

theorem age_le (h : Age k l) (e : j ≤ k) : Age j l := by
  induction k generalizing j l with
  | zero => rw [Nat.eq_zero_of_le_zero e];trivial
  | succ k ih =>
    cases j with
    | zero => trivial
    | succ j =>
      cases l with
      | nil => contradiction
      | cons p l => exact ⟨h.1,ih h.2 (Nat.le_of_succ_le_succ e)⟩

theorem single_ratio (h : Legal (p::l)) (g : Single p l) : l.sum ≤ 2*p := by
  cases l with
  | nil => simp
  | cons q l =>
    have a := switch h g
    have b := ordered h
    rw [List.sum_cons]
    omega

theorem remaining (h : Legal l) (a : Age k l) :
    fib k * (l.drop k).sum ≤ 2*l.sum := by
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    match k, l with
    | 0, l => simp [fib]
    | _+1, [] => contradiction
    | 1, p::l =>
      have v := single_ratio h a.1
      rw [fib,List.drop_succ_cons,List.drop_zero,List.sum_cons]
      omega
    | _+2, _::[] =>
      have v := age_length a
      simp only [List.length_cons,List.length_nil] at v
      omega
    | k+2, p::q::l =>
      have b := ih (k+1) (by omega) h.1 a.2
      have c := ih k (by omega) h.1.1 a.2.2
      have v := switch h a.1
      rw [fib,List.drop_succ_cons,List.drop_succ_cons,List.sum_cons,Nat.add_mul]
      rw [List.drop_succ_cons] at b
      omega

theorem age_prefix (h : Legal l) (a : Age k l) (e : j ≤ k) :
    (fib j-2)*l.sum ≤ fib j * part l j := by
  have b := remaining h (age_le a e)
  have c : part l j + (l.drop j).sum = l.sum := by
    rw [part,← List.sum_append,List.take_append_drop]
  have p := congrArg (fun t => fib j * t) c
  simp only [Nat.mul_add] at p
  rw [Nat.sub_mul]
  omega

theorem free_prefix (v : l.sum < p) : (p::l).sum ≤ 2*part (p::l) 1 := by
  rw [List.sum_cons,part_succ,part_zero]
  omega

end Rank
end Gaps
