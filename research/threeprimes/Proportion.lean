import Statement

/-! The proportion among all side counts, including the two obstructed classes. -/

namespace ThreePrimes

open Finset Filter Topology

theorem finite_iff {s : ℕ} (hs : 3 < s) :
    (exceptions s).Finite ↔ FiniteExceptions s := by
  refine ⟨fun h => ?_,finite_set hs⟩
  obtain ⟨b,hb⟩ := h.bddAbove
  refine ⟨b+1,fun n hn => ?_⟩
  have he : n ∉ exceptions s := fun h => (Nat.not_lt.mpr (hb h)) hn
  unfold exceptions at he
  simp only [Set.mem_ofPred_eq,not_and,not_not] at he
  obtain ⟨y,k,hy,hk⟩ := he (by omega)
  exact ⟨y,k,hy,by have h0 := polygonal_identity hs k; omega⟩

theorem obstructed {s : ℕ} (hs : 3 < s) (h : s%12 = 0 ∨ s%12 = 4) :
    ¬ (exceptions s).Finite := by
  classical
  intro hf
  obtain ⟨T,hT⟩ := (finite_iff hs).mp hf
  have he := PracticalPolygonal.obstruction_count s hs h (T+9)
  have hl : (T+9)^2 ≤ (range T).card+8*(T+9) := by
    apply he.trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro n hn
    apply mem_range.mpr
    by_contra! ht
    exact ((@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp hn).2 (hT n ht)
  rw [card_range] at hl
  nlinarith

def eligibleSides (X : ℕ) := {s ∈ range X | s%12 ≠ 0 ∧ s%12 ≠ 4}

theorem block_count (n : ℕ) : (eligibleSides (12*n)).card = 10*n := by
  induction n with
  | zero => simp [eligibleSides]
  | succ n ih =>
    have eq : eligibleSides (12*(n+1)) = eligibleSides 12 ∪
        (eligibleSides (12*n)).map (addLeftEmbedding 12) := by
      ext i
      simp only [eligibleSides,mem_filter,mem_range,mem_union,Finset.mem_map,addLeftEmbedding_apply]
      constructor
      · rintro ⟨ha,hb⟩
        by_cases hi : i < 12
        · exact Or.inl ⟨hi,hb⟩
        exact Or.inr ⟨i-12,by omega⟩
      rintro (⟨ha,hb⟩|⟨j,⟨hj,hj'⟩,rfl⟩) <;> omega
    have hd : Disjoint (eligibleSides 12) ((eligibleSides (12*n)).map (addLeftEmbedding 12)) := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      have hh := mem_range.mp (mem_filter.mp hi).1
      simp at hh
    rw [eq,card_union_of_disjoint hd,card_map,ih,show (eligibleSides 12).card = 10 by decide]
    omega

theorem count_bound (X : ℕ) :
    5*X ≤ 6*(eligibleSides X).card+60 ∧ 6*(eligibleSides X).card ≤ 5*X+60 := by
  have mono {a b : ℕ} (h : a ≤ b) : (eligibleSides a).card ≤ (eligibleSides b).card :=
    card_le_card (filter_subset_filter _ (range_mono h))
  have ha := mono (show 12*(X/12) ≤ X by omega)
  have hb := mono (show X ≤ 12*(X/12+1) by omega)
  rw [block_count] at ha hb
  omega

open scoped Classical in
noncomputable def finiteSides (X : ℕ) :=
  {s ∈ range X | 3 < s ∧ (exceptions s).Finite}

theorem finite_bounds (k : ℕ) : ∃ N, ∀ X ≥ N,
    k*(5*X) ≤ k*(6*(finiteSides X).card)+7*X ∧
    k*(6*(finiteSides X).card) ≤ k*(5*X)+7*X := by
  classical
  obtain ⟨N,hN⟩ := almost_all all_laws k
  refine ⟨max N (84*k),?_⟩
  intro X hX
  obtain ⟨hn,hk⟩ := max_le_iff.mp hX
  let B := {s ∈ range X | Candidate s ∧ ¬ FiniteExceptions s}
  have hB : k*B.card ≤ X := hN X hn
  have hi : finiteSides X ⊆ eligibleSides X := by
    intro s hs
    obtain ⟨hm,hs,hf⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hm,fun h => obstructed hs (.inl h) hf,
      fun h => obstructed hs (.inr h) hf⟩
  have hsub : eligibleSides X ⊆ (finiteSides X ∪ range 4) ∪ B := by
    intro s hs
    obtain ⟨hm,h0,h4⟩ := mem_filter.mp hs
    by_cases hh : 3 < s
    · by_cases hf : FiniteExceptions s
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,hh,finite_set hh hf⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hm,⟨hh,h0,h4⟩,hf⟩)
    exact mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega)))
  have hu := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hu
  obtain ⟨hl,hr⟩ := count_bound X
  have hh := card_le_card hi
  have h1 : 5*X ≤ 6*(finiteSides X).card+6*B.card+84 := by omega
  have h2 : 6*(finiteSides X).card ≤ 5*X+60 := by omega
  constructor
  · linarith only [Nat.mul_le_mul_left k h1,hB,hk]
  linarith only [Nat.mul_le_mul_left k h2,hk,Nat.zero_le k,Nat.zero_le X]

/-- The natural density of side counts s > 3 with only finitely many
exceptions is exactly 5/6. This denominator includes all side counts. -/
theorem five_sixths :
    Tendsto (fun X : ℕ => ((finiteSides X).card:ℝ)/X) atTop (𝓝 (5/6:ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hkp : (0:ℝ) < k := (by positivity : (0:ℝ) < 2/ε).trans hk
  obtain ⟨N,hN⟩ := finite_bounds k
  refine ⟨max N 1,?_⟩
  intro X hx
  have hp : (0:ℝ) < X := by exact_mod_cast (le_max_right N 1).trans hx
  obtain ⟨hl,hu⟩ := hN X ((le_max_left _ _).trans hx)
  have h1 : (k:ℝ)*(5*X) ≤ k*(6*((finiteSides X).card:ℝ))+7*X := by exact_mod_cast hl
  have h2 : (k:ℝ)*(6*((finiteSides X).card:ℝ)) ≤ k*(5*X)+7*X := by exact_mod_cast hu
  have h3 := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hk) hp
  rw [Real.dist_eq,abs_lt]
  constructor <;> field_simp <;> apply lt_of_mul_lt_mul_left _ hkp.le <;> linarith

end ThreePrimes
