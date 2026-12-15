import Binning

/-!
# Support and dependence on height

The sum of the bins is at most B even when all right endpoints
are chosen. The weight at a bin is a constant plus a multiple of
the number of ranks after the precise ones.
-/

namespace Gaps
namespace Rank
open Finset

variable {α : Type} [Fintype α] {B a V k h : ℕ}

theorem no_overlap {t : ℕ} (e : a < k*V) (q : ℕ) :
    overlap t (a*q) (V*q) k = 0 := by
  have g := Nat.mul_le_mul_right q e.le
  rw [Nat.mul_assoc] at g
  exact Nat.sub_eq_zero_of_le
    ((min_le_left _ _).trans (g.trans (le_max_right _ _)))

theorem no_hits (p : Profile) (e : a < k*V) : hits p.r (p.point a V) k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i b
  have z : 0 < p.num i+p.width := Nat.add_pos_right _ p.pos
  have c := bin_le (q := p.num i+p.width) (a := a) (t := p.num i) (V := V)
    (m := 1) (x := 1) z (by simp)
  simp only [Nat.mul_one] at c
  have w : p.point a V i = k := (mem_filter.mp b).2
  exact Nat.not_le.mpr e (w ▸ (show p.point a V i * V ≤ a from c))

theorem mass_support (p : Profile) (g : p.weight h a V k ≠ 0) : k*V ≤ a := by
  by_contra! e
  exact g (by simp [Profile.weight,mass,no_hits p e,no_overlap e])

def level (y : α → Fin (B+1)) := ∑ i, (y i).val

theorem support {p : Profile} {w : α → ℕ} (v : 0 < V) (e : ∑ i, w i = V)
    (y : α → Fin (B+1)) (b : binWeight p B V w h y ≠ 0) : level y ≤ B := by
  have q (i : α) : (y i).val*V ≤ B*w i := by
    apply mass_support (h := h) p
    intro z
    exact b (prod_eq_zero (mem_univ i) z)
  apply Nat.le_of_mul_le_mul_right _ v
  rw [level,sum_mul]
  exact (sum_le_sum (fun i _ => q i)).trans_eq (by rw [← mul_sum,e])

def front (p : Profile) (a V k : ℕ) := units a p.width * hits p.r (p.point a V) k

def spreadBin (p : Profile) (a V k : ℕ) :=
  overlap (a*p.num p.r) (a*(p.num p.r+p.width)) (V*(p.num p.r+p.width)) k

variable [DecidableEq α]

def coefficient (p : Profile) (B V : ℕ) (w : α → ℕ)
    (y : α → Fin (B+1)) (U : Finset α) :=
  (∏ i ∈ U, spreadBin p (B*w i) V (y i).val) *
    ∏ i ∈ univ \ U, front p (B*w i) V (y i).val

theorem bin_split (p : Profile) (B V : ℕ) (w : α → ℕ) (h : ℕ) (y : α → Fin (B+1)) :
    binWeight p B V w h y =
      ∑ U ∈ (univ : Finset α).powerset, coefficient p B V w y U * (h-p.r)^U.card := by
  have g (i : α) : p.weight h (B*w i) V (y i).val =
      (h-p.r) * spreadBin p (B*w i) V (y i).val + front p (B*w i) V (y i).val :=
    Nat.add_comm _ _
  simp only [binWeight,g,prod_add]
  apply sum_congr rfl
  intro U _
  rw [prod_mul_distrib,prod_const,coefficient]
  ring

end Rank
end Gaps
