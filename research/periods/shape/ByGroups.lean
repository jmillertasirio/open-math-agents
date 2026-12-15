import Shifted

/-!
# Splitting the cumulative count by profiles

Every list is assigned to a group. The group supplies its own rank
bounds, shift for the binomial counts and upper table.
A second bound can use the same profile for all lists.
-/

namespace Gaps
namespace Rank
open Finset Borders Script Polynomial

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {N B V c q : ℕ} {w : α → ℕ} {p : Profile} {T : ℕ → ℕ → ℕ}

def price (p : Profile) (q B V : ℕ) (w : α → ℕ) (c : ℕ) (T : ℕ → ℕ → ℕ) (m : ℕ) :=
  if V = 0 then T 0 (m/c)
  else combine p B V w c m (shifted_bound (p.r-q) T) / denominator p B w

theorem demand_le_price (b : 0 < B) (e : ∑ i, w i = V) (pos : ∀ i, 0 < w i)
    (hc : 0 < c) (hq : q ≤ p.r) (m : ℕ) (hm : m ≤ N)
    (a : Finset (List ℕ)) (h : ∀ l ∈ a, Legal l) (f : ∀ l ∈ a, p.Fits l)
    (upper : ∀ j ≤ Fintype.card α, ∀ n ≤ N/c, binomial a q j n ≤ T j n) :
    demand a c w m ≤ price p q B V w c T m := by
  unfold price
  split
  next v =>
    have : IsEmpty α := by
      constructor
      intro i
      have d : w i ≤ V := e ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact (pos i).not_ge (d.trans v.le)
    rw [no_marks hc]
    simpa only [binomial,Nat.choose_zero_right] using
      (upper 0 (Nat.zero_le _) _ (Nat.div_le_div_right hm : m/c ≤ N/c))
  next v =>
    have d : 0 < denominator p B w :=
      prod_pos (fun i _ => p.scale_pos (Nat.mul_pos b (pos i)))
    apply (Nat.le_div_iff_mul_le d).mpr
    rw [Nat.mul_comm]
    apply le_trans (moment_bound b (Nat.pos_of_ne_zero v) e hc m a h f _ (fun _ _ => le_rfl))
    apply sufficient b hc _ _ _ _ hm
    intro s g n k
    exact shifted_le hq (fun _ y => (f _ y).1) (fun _ t => upper _ (t.trans g) n k)

def group (a : Finset (List ℕ)) (g : List ℕ → ι) (i : ι) := a.filter fun l => g l = i

theorem group_demand (a : Finset (List ℕ)) (g : List ℕ → ι) (c : ℕ) (w : α → ℕ) (m : ℕ) :
    demand a c w m = ∑ i, demand (group a g i) c w m := by
  unfold demand group
  exact (sum_fiberwise_of_maps_to (fun l (_ : l ∈ a) => mem_univ (g l)) _).symm

variable {g : List ℕ → ι} {P : ι → Profile} {Q : ι → ℕ} {U : ι → ℕ → ℕ → ℕ}

theorem by_group (b : 0 < B) (e : ∑ i, w i = V) (pos : ∀ i, 0 < w i) (hc : 0 < c)
    (hq : ∀ i, Q i ≤ (P i).r) (m : ℕ) (hm : m ≤ N)
    (fit : ∀ l ∈ tails N, (P (g l)).Fits l)
    (upper : ∀ i, ∀ j ≤ Fintype.card α, ∀ n ≤ N/c,
      binomial (group (tails N) g i) (Q i) j n ≤ U i j n) :
    demand (tails N) c w m ≤ ∑ i, price (P i) (Q i) B V w c (U i) m := by
  rw [group_demand _ g]
  apply sum_le_sum
  intro i _
  refine demand_le_price b e pos hc (hq i) m hm _
    (fun _ h => (mem_tails.mp (mem_filter.mp h).1).1) ?_ (upper i)
  intro l a
  obtain ⟨y,z⟩ := mem_filter.mp a
  exact z ▸ fit l y

theorem full_lower {p₀ : Polynomial ℤ} {n : ℕ} {u : ℕ → ℕ}
    (covers : Covers N p₀ u) (h : n ≤ N) (b : 0 < B) (e : ∑ i, w i = V)
    (pos : ∀ i, 0 < w i) (hc : 0 < c)
    (hq : ∀ i, Q i ≤ (P i).r) (fit : ∀ l ∈ tails N, (P (g l)).Fits l)
    (upper : ∀ i, ∀ j ≤ Fintype.card α, ∀ k ≤ N/c,
      binomial (group (tails N) g i) (Q i) j k ≤ U i j k)
    (all : ∀ j ≤ Fintype.card α, ∀ k ≤ N/c, binomial (tails N) 0 j k ≤ T j k) :
    -(cost N u (fun m => min (price (Profile.singletons 0) 0 B V w c T m)
      (∑ i, price (P i) (Q i) B V w c (U i) m)) : ℤ) ≤
      (p₀ * F N (c+V) w X).coeff n := by
  rw [← e,← convert_series]
  have a := adverse covers h (tails N) c w
  rw [neg_le,marked]
  refine le_trans a (Int.ofNat_le.mpr (cost_mono _ _ _ _ ?_))
  intro m y
  refine le_min ?_ (by_group b rfl pos hc hq m y fit upper)
  exact demand_le_price b rfl pos hc (Nat.zero_le _) m y _ (fun _ k => (mem_tails.mp k).1)
    (fun l _ => Profile.general l) all

end Rank
end Gaps
