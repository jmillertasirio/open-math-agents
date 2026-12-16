import Outer
import Middle
import Endpoints
import Hundred

open OMA.S_oeis_a222603

namespace PracticalTree

open Cert

lemma far_interval : Covered 100000000000 1226 25000000000 := by
  have high : Covered 100000000000 14596608 25000000000 :=
    columns (by decide) regular Outer.rows
  exact Mod1.covered.join (Mod8.covered.join (Mod32.covered.join
    (Mod128.covered.join (Mod1024.covered.join high))))

/-- Every practical start through 100 billion reaches this specific vertex. -/
theorem reaches : ∀ p ≤ 100000000000, IsPractical p → Visits p 100000004922 :=
  all_paths (by decide) (by decide) ⟨18,Hundred.meeting.first⟩
    Endpoints.paths Endpoints.checked far_interval

/-- Exact first common vertex of the entire prefix, including the two
18-step paths that rule out every earlier vertex. -/
theorem first_common : IsLeast
    {z | ∀ p ≤ 100000000000, IsPractical p → Visits p z} 100000004922 := by
  refine ⟨reaches,?_⟩
  intro z hz
  exact Hundred.bound ⟨z,le_rfl,hz⟩

theorem common_by_iff (b : ℕ) : CommonBy b 100000000000 ↔ 100000004922 ≤ b :=
  ⟨Hundred.bound,fun h => ⟨_,h,reaches⟩⟩

theorem connected_through {p q : ℕ} (hp : p ≤ 100000000000) (hq : q ≤ 100000000000)
    (px : IsPractical p) (py : IsPractical q) : H.Reachable p q :=
  (meet_iff px py).mp ⟨_,reaches p hp px,reaches q hq py⟩

end PracticalTree
