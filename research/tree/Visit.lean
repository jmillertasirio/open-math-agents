import Successor

open OMA.S_oeis_a222603

namespace PracticalTree

/-- A finite collection of practical vertices in one block. -/
noncomputable def block (B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico B (3*B)).filter IsPractical

lemma mem_block {p B : ℕ} :
    p ∈ block B ↔ B ≤ p ∧ p < 3*B ∧ IsPractical p := by
  simp only [block, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Mass on the part of S that a strictly increasing path can still visit. -/
def tail (S : Finset ℕ) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ p ∈ S.filter (x ≤ ·), w p

lemma tail_mono {x y : ℕ} (hxy : x ≤ y) (S : Finset ℕ) (w : ℕ → ℕ) :
    tail S w y ≤ tail S w x := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  have h := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h.1,hxy.trans h.2⟩

lemma tail_step {x y : ℕ} {S : Finset ℕ} (hxy : x < y) (hx : x ∈ S)
    (w : ℕ → ℕ) : w x + tail S w y ≤ tail S w x := by
  have ne : x ∉ S.filter (y ≤ ·) := fun a => hxy.not_ge (Finset.mem_filter.mp a).2
  unfold tail
  rw [← Finset.sum_insert ne]
  apply Finset.sum_le_sum_of_subset
  apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hx,le_rfl⟩)
  intro p hp
  have u := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨u.1,hxy.le.trans u.2⟩

/-- A path entering below B lands below 2B. Once it is in the block, it
cannot exit by jumping only from members of S unless they contribute B
in total displacement. The last jump is counted in full. -/
lemma escape_aux {B : ℕ} (S : Finset ℕ) (w : ℕ → ℕ)
    (bound : ∀ p ∈ S, h p ≤ p+w p) (x : ℕ) (hx : IsPractical x)
    (room : max (2*B) x + tail S w x < 3*B) :
    ∃ y ∈ block B, y ∉ S ∧ H.Reachable x y := by
  have lt : x < 3*B := by omega
  by_cases done : B ≤ x ∧ x ∉ S
  · exact ⟨x,mem_block.mpr ⟨done.1,lt,hx⟩,done.2,SimpleGraph.Reachable.refl _⟩
  obtain ⟨inc,good,twice_le⟩ := step hx
  have room' : max (2*B) (h x) + tail S w (h x) < 3*B := by
    have := tail_mono inc.le S w
    by_cases big : B ≤ x
    · have mem : x ∈ S := Classical.byContradiction fun bad => done ⟨big,bad⟩
      have cost := tail_step inc mem w
      have jump := bound x mem
      omega
    omega
  obtain ⟨y,mem,ne,path⟩ := escape_aux S w bound (h x) good room'
  exact ⟨y,mem,ne,(edge hx).reachable.trans path⟩
termination_by 3*B-x
decreasing_by omega

theorem escape {B : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (bound : ∀ p ∈ S, h p ≤ p+w p) (cost : ∑ p ∈ S, w p < B)
    {x : ℕ} (hx : IsPractical x) (small : x < B) :
    ∃ y ∈ block B, y ∉ S ∧ H.Reachable x y := by
  have le : tail S w x ≤ ∑ p ∈ S, w p :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact escape_aux S w bound x hx (by omega)

end PracticalTree
