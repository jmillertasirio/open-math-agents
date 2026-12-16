import Successor

open OMA.S_oeis_a222603

namespace PracticalTree

/-- Visits use only forward steps. -/
def Visits (x y : ℕ) : Prop := ∃ i : ℕ, h^[i] x = y

def Meet (x y : ℕ) : Prop := ∃ z, Visits x z ∧ Visits y z

lemma here (x : ℕ) : Visits x x := ⟨0,rfl⟩

lemma advance (x : ℕ) : Visits x (h x) := ⟨1,rfl⟩

lemma Visits.trans {x y z : ℕ} (a : Visits x y) (b : Visits y z) : Visits x z := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨j+i,Function.iterate_add_apply h j i x⟩

lemma ordered {x y z : ℕ} (a : Visits x y) (b : Visits x z) :
    Visits y z ∨ Visits z y := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rcases le_total i j with l|l
  · exact Or.inl ⟨j-i, by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]⟩
  exact Or.inr ⟨i-j, by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]⟩

lemma follow {x : ℕ} (hx : IsPractical x) (i : ℕ) :
    IsPractical (h^[i] x) ∧ x+i ≤ h^[i] x ∧ H.Reachable x (h^[i] x) := by
  induction i with
  | zero => exact ⟨hx,le_rfl,SimpleGraph.Reachable.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨px,ge,r⟩ := ih
    obtain ⟨lt,py,_⟩ := step px
    exact ⟨py,by omega,r.trans (edge px).reachable⟩

lemma Visits.path {x y : ℕ} (v : Visits x y) (px : IsPractical x) : H.Reachable x y := by
  obtain ⟨i,rfl⟩ := v
  exact (follow px i).2.2

lemma Meet.trans {x y z : ℕ} (a : Meet x y) (b : Meet y z) : Meet x z := by
  obtain ⟨u,xu,yu⟩ := a
  obtain ⟨v,yv,zv⟩ := b
  rcases ordered yu yv with uv|vu
  · exact ⟨v,xu.trans uv,zv⟩
  exact ⟨u,xu,zv.trans vu⟩

lemma adjacent_meet {x y : ℕ} (e : H.Adj x y) : Meet x y := by
  rcases e.2 with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact ⟨_,advance x,here _⟩
  exact ⟨_,here _,advance y⟩

lemma common_of_reachable {x y : ℕ} (path : H.Reachable x y) : Meet x y := by
  have walk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp path
  clear path
  induction walk with
  | refl => exact ⟨_,here _,here _⟩
  | tail _ e ih => exact ih.trans (adjacent_meet e)

/-- For two practical vertices, undirected reachability is exactly
intersection of the two forward paths. -/
theorem meet_iff {x y : ℕ} (px : IsPractical x) (py : IsPractical y) :
    Meet x y ↔ H.Reachable x y := by
  refine ⟨?_,common_of_reachable⟩
  rintro ⟨_,vx,vy⟩
  exact (vx.path px).trans (vy.path py).symm

end PracticalTree
