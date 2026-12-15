import Lifting

/-!
# Weights attached to the reaches

The front is linear in the first free gap and the chosen prefix lengths.
Each new reach doubles the earlier weights. The coefficient attached to
a stop is the sum over the prefix it copies.
-/

namespace Gaps
namespace Script

open Finset

variable {s : Script} {l : List ℕ} {p i j : ℕ} {u v : ℕ → ℕ}

def Split (a b c : List ℕ) : Prop :=
  a.sum = b.sum+c.sum ∧ ∀ i, part a i = part b i+part c i

theorem split_cons {a b c : List ℕ} (h : Split a b c) {x y z : ℕ} (e : x = y+z) :
    Split (x::a) (y::b) (z::c) := by
  constructor
  · rw [List.sum_cons,List.sum_cons,List.sum_cons,h.1,e]
    omega
  intro i
  cases i with
  | zero => simp [part_zero]
  | succ i =>
    rw [part_succ,part_succ,part_succ,h.2 i,e]
    omega

theorem linear (s : Script) (p q : ℕ) (u v : ℕ → ℕ) :
    Split (s.front (p+q) (fun i => u i+v i)) (s.front p u) (s.front q v) := by
  induction s with
  | empty => simp [Split,front,part]
  | stop i s ih =>
    rw [front,front,front]
    exact split_cons ih (ih.2 i)
  | reach j s ih =>
    rw [front,front,front]
    apply split_cons ih
    rw [ih.1]
    omega

theorem scale (s : Script) (p : ℕ) (u : ℕ → ℕ) (x : ℕ) :
    (s.front (x*p) (fun i => x*u i)).sum = x*(s.front p u).sum := by
  induction x with
  | zero =>
    simp only [Nat.zero_mul]
    have e := (linear s 0 0 (fun _ => 0) (fun _ => 0)).1
    simp only [Nat.add_zero] at e
    omega
  | succ x ih =>
    simp only [Nat.succ_mul]
    rw [(linear s (x*p) p (fun i => x*u i) u).1,ih]

def basis (i j : ℕ) : ℕ := if j = i then 1 else 0
def weight (s : Script) (i : ℕ) := (s.front 0 (basis i)).sum

theorem partial_weights (s : Script) (n : ℕ) (u : ℕ → ℕ) :
    (s.front 0 (fun i => if i < n then u i else 0)).sum =
      ∑ i ∈ range n, s.weight i * u i := by
  induction n with
  | zero =>
    have q := scale s 0 u 0
    simpa using q
  | succ n ih =>
    have g : (fun i => if i < n+1 then u i else 0) =
        (fun i => (if i < n then u i else 0)+u n*basis n i) := by
      funext i
      rcases lt_trichotomy i n with h|rfl|h
      · simp only [if_pos h,if_pos (Nat.lt_succ_of_lt h),basis,if_neg h.ne,
          Nat.mul_zero,Nat.add_zero]
      · simp [basis]
      simp [basis,h.ne',show ¬i < n+1 by omega,show ¬i < n by omega]
    have t := scale s 0 (basis n) (u n)
    simp only [Nat.mul_zero] at t
    rw [g,(linear s 0 0 _ _).1,ih,t,sum_range_succ,weight,Nat.mul_comm (u n)]

theorem evaluate (s : Script) (u : ℕ → ℕ) :
    (s.front 0 u).sum = ∑ i ∈ range s.marks, s.weight i * u i := by
  rw [←partial_weights]
  exact congrArg List.sum (agree (fun i h => (if_pos h).symm))

theorem all_one (s : Script) : s.front 0 (fun _ => 1) = s.core := by
  induction s with
  | empty => rfl
  | stop i s ih => rw [front,core_stop,ih]
  | reach j s ih => rw [front,core_reach,ih,Nat.add_zero]

theorem weight_sum (s : Script) : ∑ i ∈ range s.marks, s.weight i = s.core.sum := by
  simpa only [all_one,Nat.mul_one] using (evaluate s (fun _ => 1)).symm

theorem decompose (s : Script) (p : ℕ) (u : ℕ → ℕ) :
    (s.front p u).sum = p*s.core.sum+∑ i ∈ range s.marks, s.weight i*u i := by
  have h := (linear s p 0 (fun _ => 0) u).1
  simp only [Nat.add_zero,Nat.zero_add] at h
  have e := scale s 1 (fun _ => 0) p
  simp only [Nat.mul_one,Nat.mul_zero] at e
  rw [h,e,evaluate]
  rfl

theorem length_formula (f : s.Fit l) (x : ℕ) :
    ((s.lift l).eval x).sum = l.sum+(s.core.sum+1)*(l.sum+1+x)+
      ∑ i ∈ range s.marks, s.weight i*part l (s.entry i) := by
  rw [Form.affine,start f,step f,actual,decompose]
  unfold values
  ring

theorem birth_formula (f : s.Fit l) :
    (s.lift l).start = (s.core.sum+1+1)*l.sum+(s.core.sum+1)+
      ∑ i ∈ range s.marks, s.weight i*part l (s.entry i) := by
  rw [start f,actual,decompose]
  unfold values
  ring

theorem power (s : Script) : 2^s.marks ≤ s.core.sum+1 := by
  induction s with
  | empty => simp [marks,core,front]
  | stop i s ih => rw [marks,core_stop,List.sum_cons];omega
  | reach i s ih => rw [marks,pow_succ,core_reach,List.sum_cons];omega

theorem valid_entry (f : s.Fit l) (v : i < s.marks) : s.entry i ≤ l.length := by
  induction s with
  | empty => simp [marks] at v
  | stop j s ih => exact ih f.1 v
  | reach j s ih =>
    rw [marks] at v
    rw [entry]
    split
    next => exact f.2
    next => exact ih f.1 (by omega)

theorem weight_lower (s : Script) (v : i < s.marks) :
    2^(s.marks-1-i) ≤ s.weight i := by
  induction s with
  | empty => simp [marks] at v
  | stop j s ih =>
    have e := ih v
    rw [weight] at e
    rw [weight,front,List.sum_cons,marks]
    omega
  | reach j s ih =>
    rw [marks] at v
    rw [weight,front,List.sum_cons,marks]
    by_cases h : s.marks = i
    · simp only [h,basis,if_true,Nat.add_sub_cancel,Nat.sub_self,pow_zero]
      omega
    have w := ih (by omega)
    rw [weight] at w
    rw [show s.marks+1-1-i = s.marks-1-i+1 by omega,pow_succ]
    omega

theorem no_mark (f : s.Fit l) (v : s.marks = 0) : s = empty := by
  induction s with
  | empty => rfl
  | stop i s ih =>
    have a := f.2.1
    have b := f.2.2
    rw [ih f.1 v,height] at b
    omega
  | reach i s ih => simp [marks] at v

theorem first_bound (f : s.Fit l) :
    (∀ i, part s.core i ≤ 2*part (s.front 0 (basis 0)) i) ∧
    (0 < s.marks → s.core.sum+1 ≤ 2*s.weight 0) := by
  induction s with
  | empty => simp [core,front,part,marks]
  | stop j s ih =>
    obtain ⟨r,t⟩ := ih f.1
    have g := r j
    constructor
    · intro i
      cases i with
      | zero => simp [part_zero]
      | succ i =>
        rw [core_stop,front,part_succ,part_succ]
        have := r i
        omega
    intro w
    have e := t w
    rw [weight] at e
    rw [core_stop,weight,front,List.sum_cons,List.sum_cons]
    omega
  | reach j s ih =>
    obtain ⟨r,t⟩ := ih f.1
    have g : s.core.sum+1 ≤ 2*((s.front 0 (basis 0)).sum+basis 0 s.marks) := by
      by_cases h : s.marks = 0
      · rw [no_mark f.1 h]
        simp [core,front,basis,marks]
      have w := t (by omega)
      rw [weight] at w
      omega
    constructor
    · intro i
      cases i with
      | zero => simp [part_zero]
      | succ i =>
        rw [core_reach,front,part_succ,part_succ]
        have := r i
        omega
    intro _
    rw [core_reach,weight,front,List.sum_cons,List.sum_cons]
    by_cases h : s.marks = 0
    · rw [no_mark f.1 h]
      simp [core,front,basis,marks]
    have w := t (by omega)
    rw [weight] at w
    omega

end Script
end Gaps
