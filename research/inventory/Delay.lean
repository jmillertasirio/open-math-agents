import Reports

/-!
A finite comparison of rows. If at most b-a+u labels have appeared by b,
a label active at a can report a newly printed y no more than u stages
after its first printing. Some y must either miss an early target or
be missed by an early source.
-/

namespace Inventory

open Finset

variable {s : List ℕ} {a b i j u x y : ℕ}

/-- Pack the outputs of one row through j, and all records strictly
after i, into disjoint parts of the terminal support. -/
theorem delay (h : Ready s a) (size : N s b + a ≤ b + u)
    (hx : x ∈ S s a) (hai : a ≤ i) (_hij : i ≤ j) (hjb : j < b)
    (hy : C s j x ≤ M s i) : j ≤ i + u := by
  let V := (Ico (i+1) b).image (M s)
  have cardV : V.card = b-(i+1) := by
    have hinj : Set.InjOn (M s) (↑(Ico (i+1) b) : Set ℕ) := by
      intro p hp q hq he
      have hp' := (mem_Ico.mp hp).1
      have hq' := (mem_Ico.mp hq).1
      have h1 := h.later (show a ≤ p by omega)
      have h2 := h.later (show a ≤ q by omega)
      exact le_antisymm (le_of_not_gt fun hlt => (h2.strictM hlt).ne he.symm)
        (le_of_not_gt fun hlt => (h1.strictM hlt).ne he)
    exact (card_image_of_injOn hinj).trans (Nat.card_Ico _ _)
  have sv : V ⊆ S s b := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    exact monoS h2 (writeMax (h.later (show a ≤ k by omega)).ne)
  have hd : Disjoint (outputs s a (j+1) x) V := by
    refine disjoint_left.mpr fun z hz hv => ?_
    obtain ⟨p, _, hp, he⟩ := out_mem.mp hz
    obtain ⟨q, hq, hq'⟩ := mem_image.mp hv
    have l := monoC (s := s) (x := x) (show p ≤ j by omega)
    have r := (h.later hai).strictM (show i < q from (mem_Ico.mp hq).1)
    omega
  have small : (outputs s a (j+1) x ∪ V).card ≤ N s b :=
    card_le_card (union_subset (Subset.trans (out_subset hx) (monoS hjb)) sv)
  rw [card_union_of_disjoint hd, out_card hx, cardV] at small
  omega

theorem enough (h : Ready s a) (size : N s b + a ≤ b + u)
    (hai : a ≤ i) (hy : y ∈ S s (i+1)) (hn : y ∉ S s i)
    (all : S s a ⊆ visitors s b y) :
    N s a + u ≤ C s (i+1+u) y := by
  obtain ⟨z, _, hz⟩ := reports hy hn
  have him : y ≤ M s i := hz ▸ bound s i z
  have sub : S s a ⊆ visitors s (i+1+u) y := by
    intro x hx
    obtain ⟨j, hj, hjx, he⟩ := visited.mp (all hx)
    have hij : i ≤ j := by
      by_contra! hlt
      exact hn (monoS hlt (he ▸ next hjx))
    have hu := delay h size hx hai hij hj (he ▸ him)
    exact visited.mpr ⟨j, by omega, hjx, he⟩
  rw [birth hy hn (by omega)]
  have : N s a ≤ (visitors s (i+1+u) y).card := card_le_card sub
  omega

/-- A newly born row cannot receive visits from every old row and,
in turn, visit more than u small targets by the terminal stage. -/
theorem obstruction (h : Ready s a) (size : N s b + a ≤ b + u)
    (hai : a ≤ i) (hy : y ∈ S s (i+1)) (hn : y ∉ S s i)
    {F : Finset ℕ} (num : u < F.card) (small : ∀ x ∈ F, x < N s a + u)
    (src : S s a ⊆ visitors s b y) (dst : ∀ x ∈ F, y ∈ visitors s b x) :
    False := by
  have lb := enough h size hai hy hn src
  have sub : F ⊆ outputs s (i+1) (i+1+u) y := by
    intro x hx
    obtain ⟨j, _, hjy, he⟩ := visited.mp (dst x hx)
    have ha : i < j := lt_of_not_ge fun hle => hn (monoS hle hjy)
    have hb : j < i+1+u := by
      by_contra! hle
      have := lb.trans (monoC hle)
      have := small x hx
      omega
    exact out_mem.mpr ⟨j, ha, hb, he⟩
  have := card_le_card sub
  rw [out_card hy] at this
  omega

/-- Either a source misses a new row or a new row misses a target.
The two totals bound the number of births in any such interval. -/
theorem cover (h : Ready s a) (hab : a ≤ b) (size : N s b + a ≤ b + u)
    {F : Finset ℕ} (num : u < F.card) (small : ∀ x ∈ F, x < N s a + u) :
    N s b - N s a ≤ N s a * u + ∑ x ∈ F, (N s b - (visitors s b x).card) := by
  let A := fun x => S s b \ outputs s a b x
  let B := fun x => S s b \ visitors s b x
  have sub : S s b \ S s a ⊆ (S s a).biUnion A ∪ F.biUnion B := by
    intro y hy
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hy
    obtain ⟨i, hi, _, hyi, he⟩ := began hab hm hn
    by_contra hv
    rw [mem_union, not_or] at hv
    refine obstruction h size hi hyi he num small ?_ ?_
    · intro x hx
      have good : y ∈ outputs s a b x :=
        Classical.byContradiction fun hg => hv.1 (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hm, hg⟩⟩)
      obtain ⟨j, hj, hjb, hjy⟩ := out_mem.mp good
      exact visited.mpr ⟨j, hjb, monoS hj hx, hjy⟩
    · intro x hx
      by_contra hg
      exact hv.2 (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hm, hg⟩⟩)
  have c1 : ((S s a).biUnion A).card ≤ N s a * u := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ S s a, u := sum_le_sum fun x hx => by
        rw [show (A x).card = _ from missed hx b]
        omega
      _ = _ := by simp [N]
  have c2 : (F.biUnion B).card ≤ ∑ x ∈ F, (N s b - (visitors s b x).card) := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro x _
    exact (card_sdiff_of_subset visitors_subset).le
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))
  rw [card_sdiff_of_subset (monoS hab)] at c
  exact c

end Inventory
