import RanksSwitch

/-!
# Two initial singleton runs

Weight changes depend on the number of initial singleton runs capped
at two. A switch above two such runs has a stronger length bound.
-/

namespace Gaps
namespace Tall

variable {p q k : ℕ} {l : List ℕ}

def phase : List ℕ → ℕ
  | [] => 0
  | p::l => if l.head? = some p then 0 else min 2 (phase l+1)

theorem phase_bound (l : List ℕ) : phase l ≤ 2 := by
  cases l with
  | nil => simp [phase]
  | cons p l => rw [phase];split <;> omega

theorem head_test : Rank.Single p l ↔ l.head? ≠ some p := by
  cases l with
  | nil => simp [Rank.Single]
  | cons q l => simp [Rank.Single,ne_comm]

theorem one_phase (a : Rank.Single p l) : phase (p::l) = min 2 (phase l+1) := by
  rw [phase,if_neg (head_test.mp a)]

theorem two_phase (e : phase l = 2) : Rank.Age 2 l := by
  cases l with
  | nil => contradiction
  | cons p l =>
    rw [phase] at e
    split at e
    · contradiction
    rename_i a
    refine ⟨head_test.mpr a,?_⟩
    cases l with
    | nil => rw [phase] at e;omega
    | cons q l =>
      rw [phase] at e
      split at e
      · omega
      rename_i b
      exact ⟨head_test.mpr b,trivial⟩

theorem reset (l : List ℕ) (p k : ℕ) :
    phase (List.replicate (k+2) p ++ l) = 0 := by
  simp only [List.replicate_succ,List.cons_append]
  rw [phase,if_pos (by rfl : (p :: (List.replicate k p ++ l)).head? = some p)]

/-- Weight exponents drop by one until the terminal phase. -/
theorem exponents (a : Rank.Single p l) :
    2-phase (p::l) ≤ 2-phase l ∧
      (phase l < 2 → 2-phase (p::l)+1 = 2-phase l) := by
  rw [one_phase a]
  omega

theorem two_switch (e : Switch p l) (b : phase l = 2) :
    3*l.sum ≤ 5*p := by
  have x := Rank.age_prefix e.1.1 (two_phase b) (Nat.le_refl 2)
  change 3*l.sum ≤ 5*part l 2 at x
  apply le_trans x
  apply Nat.mul_le_mul_left
  cases l with
  | nil =>
    rw [part]
    simp
  | cons q l =>
    obtain ⟨i,a,d,t⟩ := switch_pos e
    rw [t,part_succ]
    apply Nat.add_le_add_left
    rcases a.eq_or_lt with rfl|r
    · exact Nat.le_refl _
    exact (part_strict (positive e.1.1.1) r d).le

theorem improved (e : Switch p l) (b : phase l = 2) :
    8*l.sum ≤ 5*(p::l).sum := by
  rw [List.sum_cons]
  have := two_switch e b
  omega

theorem general (g : Legal (p::l)) (s : Rank.Single p l) (k : ℕ) :
    (k+2)*l.sum ≤ 2*(List.replicate k p ++ l).sum := by
  rw [List.sum_append,List.sum_replicate,smul_eq_mul]
  calc
    _ = k*l.sum + 2*l.sum := by ring
    _ ≤ k*(2*p) + 2*l.sum := Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Rank.single_ratio g s)) _
    _ = _ := by ring

theorem fresh (a : l.sum < p) (k : ℕ) :
    (List.replicate k p ++ l).sum = (k+1)*l.sum + k*(p-l.sum) := by
  rw [List.sum_append,List.sum_replicate,smul_eq_mul]
  calc
    _ = k*(l.sum+(p-l.sum))+l.sum := by rw [Nat.add_sub_of_le a.le]
    _ = _ := by ring

end Tall
end Gaps
