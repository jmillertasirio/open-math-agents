import Fiber
import Growth

/-!
# An upper bound involving the actual number of representations

Besides the strings counted before, count all segments with at least
one outgoing projection. Each natural solution accounts for at most
four outgoing points at each possible time.
-/

namespace Multiplicity

open TriCount

variable {n k a : ℕ}

theorem union_limit {A B : Type} [DecidableEq B] (U : Finset A) (V : A → Finset B)
    (m : ℕ) (h : ∀ u∈U, (V u).card ≤ m) : (U.biUnion V).card ≤ U.card*m := by
  apply le_trans Finset.card_biUnion_le
  exact (Finset.sum_le_sum h).trans (by simp)

theorem shifted (S : Finset V) (h : ∀ v∈S, Point (radius n) v) (i : ℕ) :
    (S.image (walk i)).card=S.card ∧ ∀ t∈S.image (walk i), Point (radius n) t := by
  constructor
  · apply Finset.card_image_of_injOn
    intro t p u q
    exact walk_inj i (h _ p) (h _ q)
  intro t p
  obtain ⟨v,j,rfl⟩ := Finset.mem_image.mp p
  exact walk_pt i (h _ j)

theorem normalized (w : radius n<3*9^(k+1)) (c : Size (2*k+1) a)
    (S : Finset V) (h : ∀ v∈S, Point (radius n) v) :
    S.card ≤ a+8*(k+1)*OeisA240088.a n := by
  classical
  let l := 2*k+1
  let A := S.filter (fun t => Fits l (step t))
  let D := fun i : ℕ => S.filter (fun t => Out (walk i t))
  have e : A.card≤a := by
    have q := shifted A (fun t p => h t (Finset.mem_filter.mp p).1) 1
    rw [←q.1]
    apply fitting w c _ q.2
    intro t p
    obtain ⟨v,j,rfl⟩ := Finset.mem_image.mp p
    exact (Finset.mem_filter.mp j).2
  let I := Finset.range (l+1)
  have d : (I.biUnion D).card≤I.card*(4*OeisA240088.a n) := by
    apply union_limit
    intro i _
    have r := shifted (D i) (fun t p => h t (Finset.mem_filter.mp p).1) i
    rw [←r.1]
    apply outgoing _ r.2
    intro t j
    obtain ⟨v,p,rfl⟩ := Finset.mem_image.mp j
    exact (Finset.mem_filter.mp p).2
  have sub : S⊆A ∪ I.biUnion D := by
    intro t p
    by_cases f : ∃ i, i<l+1 ∧ Out (walk i t)
    · obtain ⟨i,x,y⟩ := f
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_range.mpr x,Finset.mem_filter.mpr ⟨p,y⟩⟩))
    refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨p,?_⟩))
    exact safe_distance (h _ p) (fun i j r => f ⟨i,j,r⟩)
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  apply le_trans (b.trans (Nat.add_le_add e d))
  simp only [I,l,Finset.card_range]
  apply le_of_eq
  ring

theorem all_triples (w : radius n<3*9^(k+1)) (c : Size (2*k+1) a)
    (S : Finset Triple) (h : ∀ v∈S, On (radius n) v) :
    S.card ≤ 12*(a+8*(k+1)*OeisA240088.a n) := by
  classical
  let f (u : Triple) := if p : u∈S then (normalize (h u p)).choose else zero
  have t (u : Triple) (p : u∈S) : Point (radius n) (f u) ∧ u∈orbit (f u) := by
    unfold f
    rw [dif_pos p]
    exact (normalize (h u p)).choose_spec
  let W := S.image f
  have d : ∀ v∈W, Point (radius n) v := by
    intro v q
    obtain ⟨u,p,rfl⟩ := Finset.mem_image.mp q
    exact (t u p).1
  let R := fun v : V => (orbit v).toFinset
  have s : S⊆W.biUnion R := by
    intro u p
    exact Finset.mem_biUnion.mpr ⟨f u,Finset.mem_image_of_mem _ p,
      List.mem_toFinset.mpr (t u p).2⟩
  have r : ∀ v∈W, (R v).card≤12 := fun v _ => List.toFinset_card_le (orbit v)
  apply le_trans ((Finset.card_le_card s).trans (union_limit W R 12 r))
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (normalized w c W d)

end Multiplicity
