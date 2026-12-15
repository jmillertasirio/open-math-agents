import Phases

/-!
# Finite sets for the marked recurrence

Each extension is specified by a run size and a free excess or a
prefix position. No injectivity is needed for an upper estimate.
-/

namespace Gaps
namespace Tall
open Finset
open scoped Classical
noncomputable section

def pool (n : ℕ) := (range (n+1)).biUnion family

def layer (K n : ℕ) := (pool n).filter (Marked K)

def seeds (K n : ℕ) :=
  ((Ico K (2*K) ×ˢ Icc 1 (n/K)) ×ˢ pool (2*n/K)).image
    (fun z => List.replicate z.1.1 z.1.2 ++ z.2)

def loose (K n k : ℕ) :=
  (Icc 1 (n/k)).biUnion fun u =>
    (layer K ((n-k*u)/(k+1))).image fun r => List.replicate k (r.sum+u) ++ r

def atSwitch (k : ℕ) (r : List ℕ) :=
  (Icc 1 (r.length-1)).image fun i => List.replicate k (part r (i+1)) ++ r

def switches (k : ℕ) (P : Finset (List ℕ)) := P.biUnion (atSwitch k)

def firstTwo (K n : ℕ) := (layer K (2*n/3)).filter (fun l => phase l < 2)

def cover (K n : ℕ) :=
  seeds K n ∪ loose K n 1 ∪ switches 1 (firstTwo K n) ∪
    switches 1 (layer K (5*n/8)) ∪
    (Icc 2 n).biUnion (fun k => loose K n k ∪ switches k (layer K (2*n/(k+2))))

variable {p k n K : ℕ} {l : List ℕ}

theorem mem_pool : l ∈ pool n ↔ Legal l ∧ l.sum ≤ n := by
  simp [pool,member]
  exact and_comm

theorem mem_layer : l ∈ layer K n ↔ (Legal l ∧ l.sum ≤ n) ∧ Marked K l := by
  rw [layer,mem_filter,mem_pool]

theorem empty_layer (a : n < K) : layer K n = ∅ := by
  ext l
  simp only [mem_layer,notMem_empty,iff_false]
  rintro ⟨⟨h,b⟩,m⟩
  have := minimum h m
  omega

theorem seed_mem (d : 0 < K) (a : K ≤ k) (b : k < 2*K) (s : Rank.Single p l)
    (h : Legal (p::l)) (u : (List.replicate k p ++ l).sum ≤ n) :
    List.replicate k p ++ l ∈ seeds K n := by
  obtain ⟨x,y⟩ := source a s h u
  rw [Nat.mul_comm] at x y
  apply mem_image.mpr
  refine ⟨((k,p),l),?_,rfl⟩
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨a,b⟩,
    mem_Icc.mpr ⟨h.2.1,(Nat.le_div_iff_mul_le d).mpr x⟩⟩,
      mem_pool.mpr ⟨h.1,(Nat.le_div_iff_mul_le d).mpr y⟩⟩

theorem loose_mem (d : 0 < k) (a : l.sum < p) (h : Legal l)
    (m : Marked K l) (u : (List.replicate k p ++ l).sum ≤ n) :
    List.replicate k p ++ l ∈ loose K n k := by
  rw [fresh a] at u
  apply mem_biUnion.mpr
  refine ⟨p-l.sum,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le d).mpr ?_⟩,?_⟩
  · rw [Nat.mul_comm];omega
  apply mem_image.mpr
  refine ⟨l,mem_layer.mpr ⟨⟨h,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,m⟩,?_⟩
  · rw [Nat.mul_comm];omega
  rw [Nat.add_sub_of_le a.le]

theorem switch_mem {P : Finset (List ℕ)} (a : Switch p l) (e : l ∈ P) (k : ℕ) :
    List.replicate k p ++ l ∈ switches k P := by
  apply mem_biUnion.mpr
  refine ⟨l,e,?_⟩
  cases l with
  | nil =>
    have c := a.2.2
    have := a.1.2.1
    rw [List.sum_nil] at c
    omega
  | cons q l =>
    obtain ⟨i,b,c,w⟩ := switch_pos a
    apply mem_image.mpr
    refine ⟨i,mem_Icc.mpr ⟨b,by simpa⟩,?_⟩
    rw [part_succ,w]

theorem extend (a : Switch p l) (m : Marked K l)
    (u : (List.replicate k p ++ l).sum ≤ n) :
    List.replicate k p ++ l ∈ switches k (layer K (2*n/(k+2))) := by
  have b := general a.1 a.2.1 k
  apply switch_mem a
  refine mem_layer.mpr ⟨⟨a.1.1,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,m⟩
  rw [Nat.mul_comm]
  omega

theorem exhaust (d : 0 < K) : layer K n ⊆ cover K n := by
  intro l e
  obtain ⟨⟨h,u⟩,m⟩ := mem_layer.mp e
  obtain ⟨p,k,r,rfl,f,s,g,_,v⟩ := remove h m
  have j : k ≤ n := by
    have b := Script.gap_limit h
    rw [List.length_append,List.length_replicate] at b
    omega
  simp only [cover,mem_union]
  rcases v with ⟨a,b⟩|⟨_,c⟩
  · exact .inl (.inl (.inl (.inl (seed_mem d a b s g u))))
  by_cases b : k = 1
  · subst k
    left
    by_cases r' : r.sum < p
    · exact .inl (.inl (.inr (loose_mem (by decide) r' g.1 c u)))
    have y : Switch p r := ⟨g,s,by omega⟩
    by_cases w : phase r < 2
    · left
      right
      apply switch_mem y
      have z := general g s 1
      refine mem_filter.mpr ⟨mem_layer.mpr ⟨⟨g.1,?_⟩,c⟩,w⟩
      omega
    right
    apply switch_mem y
    refine mem_layer.mpr ⟨⟨g.1,?_⟩,c⟩
    have t := phase_bound r
    have z := improved y (by omega)
    change (p::r).sum ≤ n at u
    omega
  right
  apply mem_biUnion.mpr
  refine ⟨k,mem_Icc.mpr ⟨by omega,j⟩,mem_union.mpr ?_⟩
  by_cases r' : r.sum < p
  · exact .inl (loose_mem f r' g.1 c u)
  exact .inr (extend ⟨g,s,by omega⟩ c u)

end
end Tall
end Gaps
