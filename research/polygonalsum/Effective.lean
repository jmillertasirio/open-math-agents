import Reserve
import AllClasses

/-!
# A completely explicit bound for every positive modulus

The closed form is meant to quantify the theorem. Evaluating it would be
prohibitively expensive even at c = 1. For odd c and indices modulo c
alone, the much smaller estimate of Uniform.lean is available.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

def liftBound (c : ℕ) : ℕ :=
  2^210*c*c + 665*gapThreshold*c + loss c*(1330*c*c+Gaps.reserve (8*loss c)*c)

theorem effective_lifts {n K c X : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hk : liftBound c ≤ K) (hx : Roots n K c X) : Realizes n c (K+X) := by
  unfold liftBound at hk
  have hp : 0 < loss c := lt_of_lt_of_le (by decide) (loss_large hc)
  apply of_gap_bound (N:=Gaps.reserve (8*loss c)) hb hc hx
  · exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hk
  · exact le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hk
  · exact le_trans (Nat.le_add_left _ _) hk
  · exact fun _ hd => Gaps.explicit_within hp hd

def threshold (c : ℕ) : ℕ := 3*(liftBound (2*c)+c)^2+1

/-- Every admissible class occurs above a threshold depending only on c. -/
theorem quantitative {n c r : ℕ} (hc : 0 < c) (hn : threshold c ≤ n) :
    polygonal r ≡ n [MOD c] ↔ Realizes n (2*c) r := by
  refine ⟨?_,fun h => h.in_class.necessary⟩
  intro hr
  unfold threshold at hn
  have hp : 0 < n := lt_of_lt_of_le (Nat.zero_lt_succ _) hn
  obtain ⟨K,hb⟩ := boundary_exists n hp
  have hk := large_K (N:=liftBound (2*c)+c) hb
    ((show 3*(liftBound (2*c)+c)^2 < n from hn).trans_le (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨X,hx,hxr⟩ := lift_any hc ((Nat.le_add_left _ _).trans hk) hr
  exact (effective_lifts hb (by positivity : 0 < 2*c) ((Nat.le_add_right _ _).trans hk) hx).transfer hxr

theorem exact_criterion {n c r : ℕ} (hc : 0 < c) (hn : threshold c ≤ n) :
    InClass n c r ↔ polygonal r ≡ n [MOD c] :=
  ⟨InClass.necessary,fun h => ((quantitative hc hn).mp h).in_class⟩

end Factor
end PentagonalTail
