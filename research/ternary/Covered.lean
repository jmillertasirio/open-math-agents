import Factor
import Conversions

/-! Consequences at 264n+265. -/

namespace ElevenThree

theorem diagonal (n : ℕ)
    (h : n≤1000000000 ∨ ¬Squarefree (264*n+265) ∨
         n%5=0 ∨ n%5=2 ∨ n%5=3 ∨
         (264*n+265)%7=1 ∨ (264*n+265)%7=2 ∨ (264*n+265)%7=4) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=264*(n:ℤ)+265 := by
  let m := 264*n+265
  have hm : m%24=1 := by unfold m;omega
  have h₁ : m%11=1 := by unfold m;omega
  have hs := seed hm (Or.inl h₁)
  have hn : (m:ℤ)=264*(n:ℤ)+265 := by unfold m;push_cast;rfl
  rw [←hn]
  by_cases hb : n≤1000000000
  · rw [hn];exact PolygonCheck.finiteDiagonal n hb
  by_cases hf : Squarefree m
  · by_cases h₇ : (m:ℤ)%7=1 ∨ (m:ℤ)%7=2 ∨ (m:ℤ)%7=4
    · exact splitSeven (by omega) h₇ hs
    rcases hs with ⟨x,y,z,e,-⟩ | ⟨x,y,z,e,-⟩
    · exact ⟨x,y,z,e⟩
    have h₅ : (m:ℤ)%5=0 ∨ (m:ℤ)%5=2 ∨ (m:ℤ)%5=3 := by
      have hh := (h.resolve_left hb).resolve_left (not_not.mpr hf)
      rcases hh with h|h|h|h
      · left
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · right;right
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · right;left
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · exact (h₇ (by exact_mod_cast (show m%7=1 ∨ m%7=2 ∨ m%7=4 from h))).elim
    obtain ⟨u,v,w,hw⟩ := OMA.PolygonalLocal.companion_thirteen_transfer e h₅
    exact ⟨u,v,w,by linarith only [hw]⟩
  exact repeated hm h₁ hf

end ElevenThree
