import Paths

open OMA.S_oeis_a222603

namespace PracticalTree

open SimpleGraph

lemma visits_step {x z : ℕ} (ne : x ≠ z) : Visits x z ↔ Visits (h x) z := by
  constructor
  · rintro ⟨i,hit⟩
    cases i with
    | zero => exact (ne hit).elim
    | succ n => exact ⟨n,by rw [← Function.iterate_succ_apply]; exact hit⟩
  exact (advance x).trans

/-- An edge starting at z is the unique way out of the set of
vertices whose forward paths visit z. -/
lemma side {z x y : ℕ} (e : (H.deleteEdges {s(z, h z)}).Adj x y) :
    Visits x z ↔ Visits y z := by
  obtain ⟨e,ne⟩ := deleteEdges_adj.mp e
  rcases e.2 with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact visits_step (by rintro rfl; exact ne rfl)
  exact (visits_step (by rintro rfl; exact ne Sym2.eq_swap)).symm

theorem bridge {z : ℕ} (pz : IsPractical z) : H.IsBridge s(z, h z) := by
  apply isBridge_iff.mpr
  intro path
  have closed : ∀ x, (H.deleteEdges {s(z, h z)}).Reachable z x → Visits x z := by
    intro x w
    have r := (reachable_iff_reflTransGen _ _).mp w
    clear w
    induction r with
    | refl => exact here _
    | tail _ e ih => exact (side e).mp ih
  obtain ⟨i,eq⟩ := closed (h z) path
  obtain ⟨gt,pr,_⟩ := step pz
  have le := (follow pr i).2.1
  omega

theorem forest : H.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y e
  rcases e.2 with ⟨px,_,_,rfl⟩|⟨py,_,_,rfl⟩
  · exact bridge px
  rw [Sym2.eq_swap]
  exact bridge py

end PracticalTree
