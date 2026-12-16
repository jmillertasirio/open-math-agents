import PowerBridge
import Visit

open OMA.S_oeis_a222603

namespace PracticalTree

open PracticalOrbit.Drift

/-- An orbit from below u^18 must spend at least m steps between
u^18 inclusive and (u+8m)^18 exclusive. -/
theorem sample {u x : ℕ} (hx : IsPractical x) (low : x < u^18) (m : ℕ) :
    ∃ p, IsPractical p ∧ H.Reachable x p ∧
      ∀ i : ℕ, i < m → u^18 ≤ h^[i] p ∧ h^[i] p < (u+8*m)^18 := by
  obtain ⟨a,pa,r,lt,up⟩ := approach hx low
  have height_low : height a < u :=
    lt_of_not_ge fun e => lt.not_ge ((Nat.pow_le_pow_left e 18).trans (height_le _))
  refine ⟨h a,(step pa).2.1,r.trans (edge pa).reachable,fun i hi => ?_⟩
  have ge := (follow (step pa).2.1 i).2.1
  have ig := graph_growth (h a) i
  have hl := graph_height a
  exact ⟨by omega,(height_lt _).trans_le (Nat.pow_le_pow_left (by omega) _)⟩

def scale (m : ℕ) : ℕ := (128*m)^18

/-- The ratio 17/16 raised to the eighteenth power is less than 3. -/
lemma fits (m : ℕ) : (128*m+8*m)^18 ≤ 3*scale m := by
  rw [← add_mul,scale,mul_pow,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

/-- A set containing all vertices of one component inside this block
has at least m elements, unconditionally. -/
theorem component_card {m x : ℕ} (px : IsPractical x) (small : x < scale m)
    {A : Finset ℕ} (cover : ∀ y ∈ block (scale m), H.Reachable x y → y ∈ A) :
    m ≤ A.card := by
  obtain ⟨p,pr,r,le⟩ := sample (u := 128*m) px small m
  have sub : (Finset.range m).image (fun i => h^[i] p) ⊆ A := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,up⟩ := le i (Finset.mem_range.mp hi)
    obtain ⟨py,_,path⟩ := follow pr i
    exact cover _ (mem_block.mpr ⟨lo,up.trans_le (fits m),py⟩) (r.trans path)
  have c := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (strictly pr).injective, Finset.card_range] at c

/-- Only a partition test is needed if one is willing to use these
larger blocks. This alternative has no conjectural jump bound. -/
theorem local_suffices
    (cross : ∀ N : ℕ, ∃ m, N < m ∧
      ∀ A ⊆ block (scale m), m ≤ A.card → m ≤ (block (scale m) \ A).card →
        ∃ p ∈ block (scale m), h p ∈ block (scale m) ∧ ¬(p ∈ A ↔ h p ∈ A)) :
    ∀ x y : ℕ, IsPractical x → IsPractical y → H.Reachable x y := by
  classical
  intro x y px py
  by_contra dis
  obtain ⟨m,big,mix⟩ := cross (x+y)
  have large : 128*m ≤ scale m := Nat.le_self_pow (by decide) _
  let V := block (scale m)
  let A := V.filter (H.Reachable x)
  have reach {p : ℕ} (hp : p ∈ V) : p ∈ A ↔ H.Reachable x p :=
    ⟨fun hm => (Finset.mem_filter.mp hm).2,fun r => Finset.mem_filter.mpr ⟨hp,r⟩⟩
  have left : m ≤ A.card := component_card px (by omega : x < scale m)
    (fun _ hp => (reach hp).mpr)
  have right : m ≤ (V \ A).card := component_card py (by omega : y < scale m)
    (fun _ hp r => Finset.mem_sdiff.mpr ⟨hp,fun mem => dis (((reach hp).mp mem).trans r.symm)⟩)
  obtain ⟨p,hp,hq,bad⟩ := mix A (Finset.filter_subset _ _) left right
  have link := (edge (mem_block.mp hp).2.2).reachable
  apply bad
  rw [reach hp,reach hq]
  exact ⟨fun r => r.trans link,fun r => r.trans link.symm⟩

end PracticalTree
