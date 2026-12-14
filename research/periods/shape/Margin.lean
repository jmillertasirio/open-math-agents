import Leading
import Tiny

/-!
# A signed sum over marked periods and a remainder

The gap in the conjecture separates into three parts. Step one
contributes a six-step difference at even indices and zero at odd ones.
Step two gives the alternating sum in a window of twelve starts.
The remaining steps are kept as a separate count.
-/

namespace Gaps
open Finset OMA.S_oeis_a005434

def gap (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  (f (n+13) : ℤ)-f (n+12)-(f (n+1)-f n)

def free (n : ℕ) : ℤ :=
  if 2∣n then (a (n/2+6) : ℤ)-a (n/2) else 0

noncomputable def swing (d n r : ℕ) : ℤ :=
  ∑ j∈range r, ((births d (n+1+d*(j+1)) : ℤ)-births d (n+d*(j+1)))

def marked (d n r : ℕ) : ℤ :=
  ∑ j∈range r, ((startsAt d (n+1+d*(j+1)) : ℤ)-startsAt d (n+d*(j+1)))

noncomputable def rest (k n : ℕ) := ∑ d∈Ioc k n, total d n

theorem telescope (d n r : ℕ) :
    (total d (n+1+d*r) : ℤ)-total d (n+d*r)-(total d (n+1)-total d n)=
      swing d n r := by
  induction r with
  | zero => simp [swing]
  | succ r ih =>
    unfold swing at ih ⊢
    rw [sum_range_succ,←ih]
    simp only [Nat.mul_succ,←Nat.add_assoc,increment]
    omega

theorem period (d n r : ℕ) (h : d*r=12) : gap (total d) n=swing d n r := by
  have e := telescope d n r
  rw [h,Nat.add_assoc] at e
  exact e

theorem change_one (n : ℕ) : gap (total 1) n=free n := by
  have s : gap (total 1) n=(births 1 (n+13) : ℤ)-births 1 (n+1) := by
    unfold gap
    rw [show n+13=n+12+1 by omega,increment 1 (n+12),increment 1 n]
    omega
  rw [s]
  by_cases h : 2∣n
  · rw [free,if_pos h,show n+13=2*(n/2+6)+1 by omega,show n+1=2*(n/2)+1 by omega,
      births_one,births_one]
  rw [free,if_neg h,show n+13=2*(n/2+7) by omega,show n+1=2*(n/2+1) by omega,
    births_even,births_even]
  omega

theorem change_two (n : ℕ) : gap (total 2) n=marked 2 n 6 := by
  rw [period 2 n 6 rfl]
  simp only [swing,marked,births_two]

theorem change_three (n : ℕ) : gap (total 3) n=marked 3 n 4 := by
  rw [period 3 n 4 rfl]
  simp only [swing,marked,births_three]

theorem after (k n : ℕ) : rest k n=total (k+1) n+rest (k+1) n := by
  by_cases h : k< n
  · unfold rest
    rw [show Ioc k n=insert (k+1) (Ioc (k+1) n) by
      ext x; simp only [mem_insert,mem_Ioc];omega,sum_insert (by simp)]
  simp [rest,Finset.Ioc_eq_empty_of_le (show n≤ k by omega),
    Finset.Ioc_eq_empty_of_le (show n≤ k+1 by omega),within (show n< k+1 by omega)]

theorem split_gap (k n : ℕ) :
    gap (rest k) n=gap (total (k+1)) n+gap (rest (k+1)) n := by
  simp only [gap,after k, Nat.cast_add]
  ring

theorem split_two {n : ℕ} (h : 1≤ n) :
    gap a n=free n+marked 2 n 6+gap (rest 2) n := by
  have b (x : ℕ) (w : 0< x) : a x=rest 0 x := by
    rw [partition w,rest,show Icc 1 x=Ioc 0 x by ext i;simp only [mem_Icc,mem_Ioc];omega]
  have c : gap a n=gap (rest 0) n := by
    unfold gap
    rw [b _ (by omega),b (n+12) (by omega),b (n+1) (by omega),b n h]
  rw [c,split_gap 0,split_gap 1,change_one,change_two,add_assoc]

theorem split_three {n : ℕ} (h : 1≤ n) :
    gap a n=free n+marked 2 n 6+marked 3 n 4+gap (rest 3) n := by
  rw [split_two h,split_gap 2,change_three,add_assoc (free n+marked 2 n 6)]

def Lead : Prop :=
  ∀ n : ℕ, 1≤ n → 4*(a ((n+12)/4) : ℤ)< 5*(free n+marked 2 n 6)

def Tail : Prop :=
  ∀ n : ℕ, 4≤ n → -(4*(a ((n+12)/4) : ℤ))≤ 5*gap (rest 2) n

theorem first_three (n : ℕ) (h : 1≤ n) (v : n≤ 3) : 0< gap a n := by
  unfold gap
  exact sub_pos.mpr (PeriodCertificate.Example16.result n h v)

theorem sufficient (s : Lead) (t : Tail) : type_of% @OMA.S_oeis_a005434.main := by
  intro n h
  suffices 0< gap a n by unfold gap at this;omega
  by_cases v : n≤ 3
  · exact first_three n h v
  rw [split_two h]
  linarith only [s n h,t n (by omega)]

end Gaps
