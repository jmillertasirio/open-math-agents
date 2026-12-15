import Support

/-!
# Reducing the estimate to height moments

At each bin tuple and each subset of marks on the uniform part, all
lists are subject to the same length cutoff. Only their cumulative
height moment enters, with a nonnegative coefficient.
-/

namespace Gaps
namespace Rank
open Finset Borders

def moment (a : Finset (List ℕ)) (r s n : ℕ) :=
  ∑ l ∈ a with l.sum ≤ n, (l.length-r)^s

variable {α : Type} [Fintype α] [DecidableEq α] {B V c : ℕ}
  {w : α → ℕ} {p : Profile}

def threshold (B V c N i : ℕ) := B*N / (B*c+i*V)

def combine (p : Profile) (B V : ℕ) (w : α → ℕ) (c N : ℕ) (M : ℕ → ℕ → ℕ) :=
  ∑ y : α → Fin (B+1) with level y ≤ B,
    ∑ U ∈ (univ : Finset α).powerset,
      coefficient p B V w y U * M U.card (threshold B V c N (level y))

theorem grouped (b : 0 < B) (v : 0 < V) (e : ∑ i, w i = V) (hc : 0 < c)
    (p : Profile) (N : ℕ) (a : Finset (List ℕ)) :
    ∑ l ∈ a, estimate p B V w c N l.sum l.length =
    combine p B V w c N (moment a p.r) := by
  unfold estimate combine
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro y _
  split
  next h =>
    have q : 0 < B*c+level y*V := Nat.add_pos_left (Nat.mul_pos b hc) _
    unfold moment
    simp only [bin_split,sum_mul,mul_sum,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    apply sum_congr rfl
    intro l _
    unfold threshold
    simp only [Nat.le_div_iff_mul_le q,Nat.mul_comm l.sum (B*c+level y*V)]
    simp only [level,sum_mul]
    split <;> simp_all only [Nat.mul_one,Nat.mul_zero]
  next h =>
    apply sum_eq_zero
    intro l _
    have z : binWeight p B V w l.length y = 0 := by
      by_contra t
      exact h (support v e y t)
    rw [z,zero_mul]

theorem combine_mono (p : Profile) (B V : ℕ) (w : α → ℕ) (c N : ℕ) (M T : ℕ → ℕ → ℕ)
    (h : ∀ s n, M s n ≤ T s n) :
    combine p B V w c N M ≤ combine p B V w c N T :=
  sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (h _ _)))

theorem moment_bound (b : 0 < B) (v : 0 < V) (e : ∑ i, w i = V) (hc : 0 < c)
    (N : ℕ) (a : Finset (List ℕ)) (h : ∀ l ∈ a, Legal l) (f : ∀ l ∈ a, p.Fits l)
    (M : ℕ → ℕ → ℕ) (upper : ∀ s n, moment a p.r s n ≤ M s n) :
    denominator p B w * demand a c w N ≤ combine p B V w c N M := by
  have k (i : α) : w i ≤ V := by
    rw [← e]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply le_trans (estimate_set b v k c N a h f)
  rw [grouped b v e hc]
  exact combine_mono _ _ _ _ _ _ _ _ upper

end Rank
end Gaps
