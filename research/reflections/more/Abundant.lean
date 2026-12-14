import Panel1
import Panel2
import Panel3
import Panel4
import Panel5
import Panel6
import Panel7
import Panel8
import Panel9
import Panel10

/-! # The ten-way certificate through a billion -/

namespace Multiplicity

theorem ten (n : ℕ) (l : 961≤n) (h : n≤1000000000) : Many n := by
  by_cases e0 : n<76860289
  · exact block31 n (by omega) e0
  by_cases e1 : n<183792249
  · exact block8767 n (by omega) e1
  by_cases e2 : n<289340100
  · exact block13557 n (by omega) e2
  by_cases e3 : n<394499044
  · exact block17010 n (by omega) e3
  by_cases e4 : n<499388409
  · exact block19862 n (by omega) e4
  by_cases e5 : n<604127241
  · exact block22347 n (by omega) e5
  by_cases e6 : n<708730884
  · exact block24579 n (by omega) e6
  by_cases e7 : n<813276324
  · exact block26622 n (by omega) e7
  by_cases e8 : n<917726436
  · exact block28518 n (by omega) e8
  exact block30294 n (by omega) (by omega)

end Multiplicity
