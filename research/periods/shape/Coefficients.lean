import Signed

/-!
# The signed coefficient formula

The cutoff may be larger than the requested coefficient. This permits
a whole table of coefficients to be computed from the same polynomial.
-/

namespace Gaps
namespace Script
open Finset Polynomial

def tails (b : ℕ) := (range (b+1)).biUnion family

theorem mem_tails {l : List ℕ} {b : ℕ} :
    l ∈ tails b ↔ Legal l ∧ l.sum ≤ b := by
  simp only [tails,mem_biUnion,mem_range,member]
  constructor
  · rintro ⟨m,h,v,rfl⟩
    exact ⟨v,Nat.le_of_lt_succ h⟩
  rintro ⟨v,h⟩
  exact ⟨l.sum,Nat.lt_succ_of_le h,v,rfl⟩

theorem bounded_tail {b n d : ℕ} (h : n ≤ b) (x : List ℕ × Script)
    (a : x ∈ pairs d n) : x.1 ∈ tails b := by
  obtain ⟨l,s⟩ := x
  obtain ⟨v,_,e⟩ := mem_pairs.mp a
  have c : l.sum ≤ (d+1)*l.sum := by rw [Nat.succ_mul];omega
  unfold origin at e
  exact mem_tails.mpr ⟨v,show l.sum ≤ b by omega⟩

variable {R : Type*} [CommRing R]

def spectrum (d b : ℕ) (z : R) : R :=
  ∑ l ∈ tails b, signed d z l

theorem fibre_coeff (d n : ℕ) (l : List ℕ) (v : Legal l) :
    ∑ x ∈ pairs d n with x.1 = l, (1:R) =
      (signed d (X : Polynomial R) l).coeff n := by
  rw [← signed_sum,finsetSum_coeff]
  have w : ∑ s ∈ plans d l.length with origin d l s = n, (1:R) =
      ∑ s ∈ plans d l.length, ((X : Polynomial R) ^ origin d l s).coeff n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    simp only [coeff_X_pow,@eq_comm _ n (origin d l s)]
  rw [← w]
  symm
  apply sum_bij (fun s _ => (l,s))
  · intro s a
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨v,mem_filter.mp a⟩,rfl⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  · rintro ⟨u,s⟩ a
    obtain ⟨z,e⟩ := mem_filter.mp a
    change u = l at e
    subst u
    exact ⟨s,mem_filter.mpr (mem_pairs.mp z).2,rfl⟩
  · intros
    rfl

/-- A uniform expansion of the starts at every step into signed products
of sums over a single prefix of the old list. -/
theorem signed_births (d n b : ℕ) (h : n ≤ b) :
    (births d n : R) = (spectrum d b (X : Polynomial R)).coeff n := by
  rw [projection,spectrum,finsetSum_coeff]
  have a : ((pairs d n).card : R) = ∑ _ ∈ pairs d n, (1:R) := by simp
  rw [a,← sum_fiberwise_of_maps_to (g := Prod.fst) (bounded_tail h)]
  exact sum_congr rfl (fun l w => fibre_coeff d n l (mem_tails.mp w).1)

end Script
end Gaps
