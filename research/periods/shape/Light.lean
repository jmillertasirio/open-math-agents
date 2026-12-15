import RankGrid

/-!
# A cover for the complementary height range
-/

namespace Gaps
namespace Tall
open Finset

def low (n : ℕ) := (pool n).filter (fun l => l.length*l.length < 64*n)
def limit (n : ℕ) := Nat.sqrt (64*n)
def base (n k : ℕ) := (pool (2*n/(k+2))).filter (fun l => l.length ≤ limit n)

def lightFree (n k : ℕ) :=
  (Icc 1 (n/k)).biUnion fun u =>
    (pool ((n-k*u)/(k+1))).image fun r => List.replicate k (r.sum+u) ++ r

def fromRank (n k : ℕ) (r : List ℕ) :=
  (ranks r k n).image (fun i => List.replicate k (part r (i+1)) ++ r)

def lightSwitch (n k : ℕ) := (base n k).biUnion (fromRank n k)

def lightCover (n : ℕ) :=
  {[]} ∪ lightFree n 1 ∪ lightSwitch n 1 ∪
    (Icc 2 n).biUnion (fun k => lightFree n k ∪ lightSwitch n k)

variable {p k n : ℕ} {l : List ℕ}

theorem mem_free (d : 0 < k) (a : l.sum < p) (h : Legal l)
    (u : (List.replicate k p ++ l).sum ≤ n) :
    List.replicate k p ++ l ∈ lightFree n k := by
  rw [fresh a] at u
  apply mem_biUnion.mpr
  refine ⟨p-l.sum,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le d).mpr ?_⟩,?_⟩
  · rw [Nat.mul_comm];omega
  apply mem_image.mpr
  refine ⟨l,mem_pool.mpr ⟨h,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,?_⟩
  · rw [Nat.mul_comm];omega
  rw [Nat.add_sub_of_le a.le]

theorem mem_switch (b : l.length ≤ limit n) (a : Switch p l)
    (u : (List.replicate k p ++ l).sum ≤ n) :
    List.replicate k p ++ l ∈ lightSwitch n k := by
  have t := general a.1 a.2.1 k
  obtain ⟨i,r,rfl⟩ := mem_image.mp (covered a u)
  apply mem_biUnion.mpr
  refine ⟨l,mem_filter.mpr ⟨mem_pool.mpr ⟨a.1.1,?_⟩,b⟩,mem_image.mpr ⟨i,r,rfl⟩⟩
  rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
  omega

theorem remove_light (h : Legal l) (e : l ≠ []) :
    ∃ p k r, l = List.replicate k p ++ r ∧ 0 < k ∧ Rank.Single p r ∧ Legal (p::r) := by
  obtain ⟨z,v⟩ := exists_sizes l
  cases v with
  | nil => contradiction
  | @more p k r u d s _ => exact ⟨p,k,r,rfl,d,s,copies d h⟩

theorem cover_low (n : ℕ) : low n ⊆ lightCover n := by
  intro l v
  obtain ⟨x,t⟩ := mem_filter.mp v
  obtain ⟨h,u⟩ := mem_pool.mp x
  simp only [lightCover,mem_union,mem_singleton]
  by_cases e : l = []
  · exact .inl (.inl (.inl e))
  obtain ⟨p,k,r,rfl,d,s,g⟩ := remove_light h e
  have b := (Script.gap_limit h).trans u
  have y := Nat.le_sqrt.mpr t.le
  rw [List.length_append,List.length_replicate] at b y
  have j : List.replicate k p ++ r ∈ lightFree n k ∪ lightSwitch n k := by
    by_cases q : r.sum < p
    · exact mem_union.mpr (.inl (mem_free d q g.1 u))
    exact mem_union.mpr (.inr (mem_switch (by unfold limit;omega) ⟨g,s,by omega⟩ u))
  by_cases a : k = 1
  · subst k
    rcases mem_union.mp j with z|z
    · exact .inl (.inl (.inr z))
    exact .inl (.inr z)
  exact .inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,j⟩)

theorem pool_halves (n : ℕ) : pool n = low n ∪ high n := by
  ext l
  rw [low,high,mem_union,mem_filter,mem_filter]
  exact ⟨fun a => (lt_or_ge (l.length*l.length) (64*n)).imp (And.intro a) (And.intro a),
    fun a => a.elim And.left And.left⟩

end Tall
end Gaps
