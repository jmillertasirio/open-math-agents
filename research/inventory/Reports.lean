import Growth

/-!
One row can report a given label at most once. Counting these visits in
the two directions gives useful estimates even when counts jump.
-/

namespace Inventory

open Finset

variable (s : List ℕ) (b x : ℕ)

/-- All rows that have reported x in one of the first b segments. -/
def visitors : Finset ℕ := (range b).biUnion fun i => hits s i x

/-- Values printed by row x at stages a through b-1, when active. -/
def outputs (s : List ℕ) (a b x : ℕ) : Finset ℕ := (Ico a b).image fun i => C s i x

variable {s b x} {a i j y : ℕ}

theorem visited : y ∈ visitors s b x ↔ ∃ i < b, y ∈ S s i ∧ C s i y = x := by
  simp [visitors, hits]

theorem visitors_subset : visitors s b x ⊆ S s b := by
  intro y hy
  obtain ⟨i, hi, hy, _⟩ := visited.mp hy
  exact monoS hi.le hy

theorem card_step (s : List ℕ) (i x : ℕ) :
    (visitors s (i+1) x).card = (visitors s i x).card + (hits s i x).card := by
  have dis : Disjoint (hits s i x) (visitors s i x) := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨j, hj, hmem, he⟩ := visited.mp h
    have he' := (mem_filter.mp hy).2
    have := strictC hmem hj
    omega
  unfold visitors at dis ⊢
  rw [range_add_one, biUnion_insert, card_union_of_disjoint dis, add_comm]

theorem cap (hab : a ≤ b) (x : ℕ) :
    C s b x ≤ C s a x + (b-a) + (visitors s b x).card := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [step, card_step]
    split <;> omega

theorem max_cap (h : (S s b).Nonempty) (hab : a ≤ b) :
    M s b ≤ M s a + (b-a) + N s b := by
  obtain ⟨x, _, he⟩ := maximum h
  have hx : (visitors s b x).card ≤ N s b := card_le_card visitors_subset
  have := cap (s := s) hab x
  have := bound s a x
  omega

theorem first_card (hn : x ∉ S s i) : (visitors s i x).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨j, hj, hm, rfl⟩ := visited.mp hy
  exact hn (monoS hj (next hm))

theorem birth (hx : x ∈ S s (i+1)) (hn : x ∉ S s i) (hib : i < b) :
    C s b x = b-(i+1) + (visitors s b x).card := by
  induction b, hib using Nat.le_induction with
  | base =>
    rw [step, if_neg hn, card_step, first_card hn]
    rw [active] at hn
    omega
  | succ j hj ih =>
    rw [step, if_pos (monoS hj hx), card_step, ih]
    omega

theorem began (hab : a ≤ b) (h : y ∈ S s b) (hn : y ∉ S s a) :
    ∃ i, a ≤ i ∧ i < b ∧ y ∈ S s (i+1) ∧ y ∉ S s i := by
  induction b, hab using Nat.le_induction with
  | base => contradiction
  | succ i hi ih =>
    by_cases he : y ∈ S s i
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih he
      exact ⟨j, h1, by omega, h3, h4⟩
    exact ⟨i, hi, by omega, h, he⟩

theorem out_mem : y ∈ outputs s a b x ↔ ∃ i, a ≤ i ∧ i < b ∧ C s i x = y := by
  simp only [outputs, mem_image, mem_Ico, and_assoc]

theorem out_subset (h : x ∈ S s a) : outputs s a b x ⊆ S s b := by
  intro y hy
  obtain ⟨i, hi, hib, rfl⟩ := out_mem.mp hy
  exact monoS hib (next (monoS hi h))

theorem out_card (h : x ∈ S s a) (b : ℕ) : (outputs s a b x).card = b-a := by
  have inj : Set.InjOn (fun i => C s i x) (↑(Ico a b) : Set ℕ) := by
    intro i hi j hj he
    have h1 := monoS (mem_Ico.mp hi).1 h
    have h2 := monoS (mem_Ico.mp hj).1 h
    change C s i x = C s j x at he
    exact le_antisymm (le_of_not_gt fun hlt => (strictC h2 hlt).ne he.symm)
      (le_of_not_gt fun hlt => (strictC h1 hlt).ne he)
  rw [outputs, card_image_of_injOn inj, Nat.card_Ico]

theorem missed (h : x ∈ S s a) (b : ℕ) :
    (S s b \ outputs s a b x).card = N s b - (b-a) := by
  rw [card_sdiff_of_subset (out_subset h), out_card h, N]

end Inventory
