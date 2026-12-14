import Reps

/-!
# Exact counts for 0 through 960

Multiply three generating polynomials at base 65536. At most
44·31·26 = 35464 terms contribute altogether, so no coefficient
can produce a carry.
-/

namespace Multiplicity

open Finset

def radix : ℕ := 65536

def box : Finset Solution := range 44 ×ˢ range 31 ×ˢ range 26

def part (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => part f k+radix^(f k)

def polynomial :=
  part (fun i => i*(i+1)/2) 44 *
  (part (fun j => j^2) 31 * part (fun k => k*(3*k-1)/2) 26)

def level (n : ℕ) := ∑ t∈box, if n≤valueOf t then radix^(valueOf t-n) else 0

def exactAt (n : ℕ) := (polynomial/radix^n)%radix

theorem part_sum (f : ℕ → ℕ) (n : ℕ) : part f n=∑ i∈range n, radix^(f i) := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part,ih,sum_range_succ]

theorem expansion : polynomial=level 0 := by
  unfold polynomial level box
  simp only [part_sum,sum_product,sum_mul]
  simp only [mul_sum,Nat.zero_le,↓reduceIte,
    Nat.sub_zero,valueOf,pow_add,mul_assoc]

theorem local_count (n : ℕ) (hn : n≤960) :
    OeisA240088.a n=∑ t∈box, if valueOf t=n then 1 else 0 := by
  have q : reps n=box.filter fun t => valueOf t=n := by
    ext x
    rw [member,Finset.mem_filter]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    obtain ⟨i,j,k⟩ := x
    simp only [box,mem_product,mem_range]
    change i*(i+1)/2+j^2+k*(3*k-1)/2=n at h
    have l : i*(i+1)≤1921 := by omega
    have m : j^2≤960 := by omega
    have r : k*(3*k-1)≤1921 := by omega
    refine ⟨?_,?_,?_⟩
    · by_contra! e
      nlinarith
    · by_contra! e
      nlinarith
    by_contra! e
    have d := Nat.mul_le_mul e (show 77≤3*k-1 by omega)
    omega
  rw [←solution_count,q,Finset.card_filter]

theorem split_level (n : ℕ) (hn : n≤960) :
    level n=OeisA240088.a n+radix*level (n+1) := by
  rw [local_count n hn,level,level,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  rcases lt_trichotomy (valueOf t) n with h|h|h
  · simp [h.ne,show ¬n≤valueOf t by omega,show ¬n+1≤valueOf t by omega]
  · simp [h]
  rw [if_pos (by omega),if_neg h.ne',if_pos (by omega),
    show valueOf t-n=(valueOf t-(n+1))+1 by omega,pow_succ',zero_add]

theorem no_carry (n : ℕ) (hn : n≤960) : OeisA240088.a n<radix := by
  rw [local_count n hn]
  have u (t : Solution) (_ : t∈box) : (if valueOf t=n then 1 else 0 : ℕ)≤1 := by
    split <;> decide
  apply lt_of_le_of_lt (Finset.sum_le_sum u)
  simp [box,radix]

theorem read_level (n : ℕ) (hn : n≤960) : polynomial/radix^n=level n := by
  induction n with
  | zero => simpa using expansion
  | succ n ih =>
    rw [pow_succ,←Nat.div_div_eq_div_mul,ih (by omega),split_level n (by omega),
      Nat.add_mul_div_left _ _ (by decide : 0<radix),
      Nat.div_eq_of_lt (no_carry n (by omega)),zero_add]

theorem read_count {n : ℕ} (hn : n≤960) : OeisA240088.a n=exactAt n := by
  rw [exactAt,read_level n hn,split_level n hn,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (no_carry n hn)]

end Multiplicity
