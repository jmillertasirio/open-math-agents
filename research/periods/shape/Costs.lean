import Payments

/-!
# A bound from cumulative counts

The price increments are nonnegative and can be moved to earlier
locations. A single upper bound works at every length through the
right endpoint. For each increment it suffices to count assignments
through one smaller endpoint.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {α : Type} [Fintype α] [DecidableEq α]

def demand (a : Finset (List ℕ)) (c : ℕ) (w : α → ℕ) (m : ℕ) : ℕ :=
  ∑ l ∈ a, ((univ : Finset (Places α l)).filter fun x => exponent c w l x ≤ m).card

def cost (N : ℕ) (u : ℕ → ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (N+1), u i * f (N-i)

theorem by_list (l : List ℕ) (c : ℕ) (w : α → ℕ) (N : ℕ) (u : ℕ → ℕ) :
    ∑ x : Places α l, bill N u (exponent c w l x) =
    ∑ i ∈ range (N+1), (u i : ℤ) *
      ((univ : Finset (Places α l)).filter fun x => exponent c w l x ≤ N-i).card := by
  unfold bill
  rw [sum_comm]
  apply sum_congr rfl
  intro i h
  have p := mem_range.mp h
  have e : ∀ z, z+i ≤ N ↔ z ≤ N-i := fun _ => by omega
  simp only [e,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm]

theorem sum_bills (a : Finset (List ℕ)) (c : ℕ) (w : α → ℕ) (N : ℕ) (u : ℕ → ℕ) :
    ∑ l ∈ a, ∑ x : Places α l, bill N u (exponent c w l x) =
      (cost N u (demand a c w) : ℤ) := by
  simp only [by_list,cost,demand,Nat.cast_sum,Nat.cast_mul,mul_sum]
  rw [sum_comm]

theorem adverse {p : Polynomial ℤ} {N n : ℕ} {u : ℕ → ℕ} (v : Covers N p u)
    (h : n ≤ N) (a : Finset (List ℕ)) (c : ℕ) (w : α → ℕ) :
    -((p * ∑ l ∈ a, row c w X l).coeff n) ≤ (cost N u (demand a c w) : ℤ) := by
  rw [← sum_bills,mul_sum,finsetSum_coeff,← sum_neg_distrib]
  apply sum_le_sum
  intro l _
  rw [row_coeff,← sum_neg_distrib]
  exact sum_le_sum (fun _ _ => pay_bound v h _)

theorem cost_mono (N : ℕ) (u f g : ℕ → ℕ) (h : ∀ m ≤ N, f m ≤ g m) :
    cost N u f ≤ cost N u g :=
  sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (h _ (Nat.sub_le _ _)))

/-- A cutoff plus cumulative upper bounds on the discarded assignments
gives a lower bound for the original coefficient. -/
theorem lower {p : Polynomial ℤ} {N n : ℕ} {u : ℕ → ℕ}
    (v : Covers N p u) (h : n ≤ N) (c r : ℕ) (w : α → ℕ) (hc : 0 < c)
    (g : ℕ → ℕ) (hg : ∀ m ≤ N, demand (late N r) c w m ≤ g m) :
    (p * partialSum N c r w X).coeff n - (cost N u g : ℤ) ≤
      (p * F N (c+∑ i, w i) w X).coeff n := by
  rw [cutoff N c r n w hc h p]
  have a := adverse v h (late N r) c w
  have e := cost_mono N u _ g hg
  omega

end Borders
end Gaps
