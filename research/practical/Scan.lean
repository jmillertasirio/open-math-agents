import TwoSteps

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- Sum of all divisors up to the specified cutoff. -/
def tally (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally x j + if x%(j+1)=0 then j+1 else 0

/-- Search upwards for a missed target on either side of the split. -/
def checkPair (x y R : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => decide (tally x (R-r) < R-r) || decide (tally y (R-r) < R-r) || checkPair x y R r

def excludes (z R D : ℕ) : Bool :=
  (List.range D).all fun i => checkPair (z+(i+1)) (z+1-i) R R

lemma tally_eq (x i : ℕ) :
    tally x i = ∑ j ∈ Finset.range (i+1), if x%j = 0 then j else 0 := by
  induction i with
  | zero => simp [tally]
  | succ i ih => rw [tally,Finset.sum_range_succ,ih]

def Supports (x R : ℕ) : Prop := ∀ i, 0 < i → i ≤ R → i ≤ tally x i

lemma supports_of_practical {x n R : ℕ} (pr : IsPractical n) (le : R ≤ n)
    (res : ∀ i, 0 < i → i ≤ R → n ≡ x [MOD i]) : Supports x R := by
  intro i pos hi
  obtain ⟨s,sub,eq⟩ := pr.2 i pos (hi.trans le)
  have ss : s ⊆ (Finset.range (i+1)).filter (fun j => x%j = 0) := by
    intro j hj
    have jl : j ≤ i := (member_bound hj).trans_eq eq
    have jp := Nat.pos_of_mem_divisors (sub hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    exact (res j jp (jl.trans hi)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_divisors (sub hj)))
  have h := Finset.sum_le_sum_of_subset (f := id) ss
  rw [tally_eq,← Finset.sum_filter]
  simpa only [id,eq] using h

lemma scan {R x y : ℕ} (a : Supports x R) (b : Supports y R)
    (r : ℕ) (le : r ≤ R) : checkPair x y R r = false := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ax := a (R-r) (by omega) (by omega)
    have by' := b (R-r) (by omega) (by omega)
    rw [checkPair]
    simp only [decide_eq_false (not_lt.mpr ax),decide_eq_false (not_lt.mpr by'),
      Bool.false_or]
    exact ih (by omega)

/-- If every candidate fails on at least one side, the true minimum
lies beyond all the checked candidates. z is just a representative. -/
theorem gap_of_excludes {n z R D : ℕ} (hn : R+D ≤ n) (large : 4 ≤ n)
    (hz : D ≤ z) (res : ∀ i, 0 < i → i ≤ R → n ≡ z [MOD i])
    (checks : excludes z R D = true) : n+D < q n := by
  obtain ⟨lo,hi,x,y⟩ := q_ready large
  by_contra! neg
  obtain ⟨j,eq⟩ : ∃ j, q n = n+(j+1) ∧ j < D := ⟨q n - (n+1), by omega⟩
  obtain ⟨eq,lt⟩ := eq
  have c := List.all_eq_true.mp checks j (List.mem_range.mpr lt)
  have l : Supports (z+(j+1)) R := by
    rw [eq] at x
    exact supports_of_practical x (by omega) (fun i hp hl => (res i hp hl).add_right _)
  have r : Supports (z+1-j) R := by
    apply supports_of_practical y (by omega)
    intro i hp hl
    apply Nat.ModEq.add_right_cancel' j
    rw [show 2*(n+1)-q n+j = n+1 by omega,show z+1-j+j = z+1 by omega]
    exact (res i hp hl).add_right _
  exact Bool.noConfusion (c.symm.trans (scan l r R le_rfl))

end Runs

end PracticalOrbit
