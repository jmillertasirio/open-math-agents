import Band57
import Band59
import Band65
import Band67
import Band75
import Conversions

/-! Both conjectures of A253187 through one billion. -/

namespace PolygonCheck
open OeisA253187

theorem both (n : ℕ) (hn : n≤1000000000) :
    0 < OeisA253187.a n ∧
    ∀ k m : ℕ, (k,m) ∈ cPairs → ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y:ℤ)) +
        Nat.generalizedPolygonalNumber m z=n := by
  refine ⟨countPositive n hn,?_⟩
  intro k m h
  simp only [cPairs,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair57 n hn
  · exact pair59 n hn
  · exact pair513 n hn
  · exact pair65 n hn
  · exact pair67 n hn
  · exact pair75 n hn

end PolygonCheck
