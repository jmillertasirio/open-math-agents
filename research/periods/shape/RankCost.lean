import StartsOnly

/-!
# A finite charge using binomial counts

Only orders up to the number of marks and lengths at most N / c
are needed. At each length and order, one may use all late lists or
a multiple of their starts.
-/

namespace Gaps
namespace Rank
open Finset Borders Polynomial

variable {α : Type} [Fintype α] [DecidableEq α] {B V c N r : ℕ}
  {w : α → ℕ} {p : Profile} {R F₀ : ℕ → ℕ → ℕ}

theorem threshold_le (b : 0 < B) (hc : 0 < c) (m : ℕ) (hm : m ≤ N) (V i : ℕ) :
    threshold B V c m i ≤ N/c := by
  apply (Nat.le_div_iff_mul_le hc).mpr
  apply (Nat.mul_le_mul_left_iff b).mp
  rw [Nat.mul_comm (threshold _ _ _ _ _),← Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ (i*V)))
    ((Nat.mul_div_le (B*m) (B*c+i*V)).trans (Nat.mul_le_mul_left _ hm))

theorem sufficient (b : 0 < B) (hc : 0 < c)
    (p : Profile) (V : ℕ) (w : α → ℕ) (m : ℕ) (hm : m ≤ N)
    (M T : ℕ → ℕ → ℕ)
    (h : ∀ s ≤ Fintype.card α, ∀ n ≤ N/c, M s n ≤ T s n) :
    combine p B V w c m M ≤ combine p B V w c m T := by
  refine sum_le_sum fun y _ => sum_le_sum fun U _ => Nat.mul_le_mul_left _ ?_
  exact h _ (card_le_univ U) _ (threshold_le b hc m hm _ _)

def charge (p : Profile) (B V : ℕ) (w : α → ℕ) (c : ℕ) (T : ℕ → ℕ → ℕ) (m : ℕ) :=
  combine p B V w c m (heights T) / denominator p B w

theorem demand_le_charge (b : 0 < B) (v : 0 < V) (e : ∑ i, w i = V)
    (pos : ∀ i, 0 < w i) (hc : 0 < c) (m : ℕ) (hm : m ≤ N)
    (a : Finset (List ℕ)) (h : ∀ l ∈ a, Legal l) (f : ∀ l ∈ a, p.Fits l)
    (T : ℕ → ℕ → ℕ) (upper : ∀ j ≤ Fintype.card α, ∀ n ≤ N/c,
      binomial a p.r j n ≤ T j n) :
    demand a c w m ≤ charge p B V w c T m := by
  have d : 0 < denominator p B w :=
    prod_pos (fun i _ => p.scale_pos (Nat.mul_pos b (pos i)))
  apply (Nat.le_div_iff_mul_le d).mpr
  rw [Nat.mul_comm]
  apply le_trans (moment_bound b v e hc m a h f _ (fun _ _ => le_rfl))
  apply sufficient b hc _ _ _ _ hm
  intro s g n k
  exact heights_le (fun j t => upper _ (t.trans g) n k)

def smaller (R F₀ : ℕ → ℕ → ℕ) (t j n : ℕ) := min (R j n) (t*F₀ j n)

theorem charge_early (b : 0 < B) (v : 0 < V) (e : ∑ i, w i = V)
    (pos : ∀ i, 0 < w i) (hc : 0 < c) (t m : ℕ) (hm : m ≤ N)
    (ha : ∀ j ≤ Fintype.card α, ∀ n ≤ N/c, binomial (late N r) 0 j n ≤ R j n)
    (hf : ∀ j ≤ Fintype.card α, ∀ n ≤ N/c, binomial (early N r 1) 0 j n ≤ F₀ j n) :
    demand (early N r t) c w m ≤
      charge (Profile.singletons 0) B V w c (smaller R F₀ t) m := by
  apply demand_le_charge b v e pos hc m hm _ (fun _ h => (lawful (mem_filter.mp h).1).1)
    (fun l _ => Profile.general l)
  intro j x n y
  exact le_trans (two_bounds N r t j n)
    (min_le_min (ha _ x _ y) (Nat.mul_le_mul_left t (hf _ x _ y)))

theorem lower {q : Polynomial ℤ} {n a J : ℕ} {u : ℕ → ℕ}
    (span : Span N q a J) (covers : Covers N q u) (h : n ≤ N) (hr : 0 < r)
    (b : 0 < B) (v : 0 < V) (e : ∑ i, w i = V) (pos : ∀ i, 0 < w i) (hc : 0 < c)
    (ha : ∀ j ≤ Fintype.card α, ∀ k ≤ N/c, binomial (late N r) 0 j k ≤ R j k)
    (hf : ∀ j ≤ Fintype.card α, ∀ k ≤ N/c, binomial (early N r 1) 0 j k ≤ F₀ j k) :
    (q * partialSum N c r w X).coeff n -
      (cost N u (charge (Profile.singletons 0) B V w c (smaller R F₀ (J/(c*r)+1))) : ℤ) ≤
        (q * F N (c+V) w X).coeff n := by
  conv_rhs => rw [← e]
  exact early_lower span covers h hc hr w _
    (fun m y => charge_early b v e pos hc _ m y ha hf)

theorem no_marks [IsEmpty α] (hc : 0 < c)
    (a : Finset (List ℕ)) (w : α → ℕ) (m : ℕ) :
    demand a c w m = binomial a 0 0 (m/c) := by
  rw [demand,binomial,sum_filter]
  apply sum_congr rfl
  intro l _
  simp [exponent,Nat.le_div_iff_mul_le hc,Nat.mul_comm c,filter_const,Places]
  split <;> simp

theorem empty_lower [IsEmpty α] {q : Polynomial ℤ} {n a J : ℕ} {u : ℕ → ℕ}
    (span : Span N q a J) (covers : Covers N q u) (h : n ≤ N) (hr : 0 < r)
    (w : α → ℕ) (hc : 0 < c)
    (ha : ∀ k ≤ N/c, binomial (late N r) 0 0 k ≤ R 0 k)
    (hf : ∀ k ≤ N/c, binomial (early N r 1) 0 0 k ≤ F₀ 0 k) :
    (q * partialSum N c r w X).coeff n -
      (cost N u (fun m => smaller R F₀ (J/(c*r)+1) 0 (m/c)) : ℤ) ≤
        (q * F N c w X).coeff n := by
  have e : c = c + ∑ i, w i := by simp
  conv_rhs => rw [e]
  apply early_lower span covers h hc hr w
  intro m z
  rw [no_marks hc]
  have k : m/c ≤ N/c := Nat.div_le_div_right z
  exact le_trans (two_bounds _ _ _ _ _) (min_le_min (ha _ k) (Nat.mul_le_mul_left _ (hf _ k)))

end Rank
end Gaps
