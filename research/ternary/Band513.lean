import Wave

/-! Polygonal summands of orders 5, 5 and 13, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair513 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 5 x +
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 13 z=n := by
  intro n hn
  by_cases h0 : n<8638800
  · exact sweep (k:=5) (m:=13) (b:=0) (s:=0) (i:=2400) (x:=401) (j:=193) (d:=263265)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<8638800;omega)
  by_cases h1 : n<34557600
  · exact sweep (k:=5) (m:=13) (b:=2351) (s:=49) (i:=2449) (x:=534) (j:=329) (d:=664679)
      (by decide +kernel) n (by change 8638800≤n;omega) (by change n<34557600;omega)
  by_cases h2 : n<77756400
  · exact sweep (k:=5) (m:=13) (b:=4748) (s:=52) (i:=2452) (x:=773) (j:=372) (d:=957124)
      (by decide +kernel) n (by change 34557600≤n;omega) (by change n<77756400;omega)
  by_cases h3 : n<138235200
  · exact sweep (k:=5) (m:=13) (b:=7150) (s:=50) (i:=2450) (x:=781) (j:=481) (d:=1340265)
      (by decide +kernel) n (by change 77756400≤n;omega) (by change n<138235200;omega)
  by_cases h4 : n<215994000
  · exact sweep (k:=5) (m:=13) (b:=9542) (s:=58) (i:=2458) (x:=998) (j:=479) (d:=2039257)
      (by decide +kernel) n (by change 138235200≤n;omega) (by change n<215994000;omega)
  by_cases h5 : n<311032800
  · exact sweep (k:=5) (m:=13) (b:=11939) (s:=61) (i:=2461) (x:=1088) (j:=522) (d:=2499732)
      (by decide +kernel) n (by change 215994000≤n;omega) (by change n<311032800;omega)
  by_cases h6 : n<423351600
  · exact sweep (k:=5) (m:=13) (b:=14351) (s:=49) (i:=2449) (x:=1246) (j:=598) (d:=2291122)
      (by decide +kernel) n (by change 311032800≤n;omega) (by change n<423351600;omega)
  by_cases h7 : n<552950400
  · exact sweep (k:=5) (m:=13) (b:=16744) (s:=56) (i:=2456) (x:=1307) (j:=627) (d:=3188865)
      (by decide +kernel) n (by change 423351600≤n;omega) (by change n<552950400;omega)
  by_cases h8 : n<699829200
  · exact sweep (k:=5) (m:=13) (b:=19142) (s:=58) (i:=2458) (x:=1231) (j:=757) (d:=3440342)
      (by decide +kernel) n (by change 552950400≤n;omega) (by change n<699829200;omega)
  by_cases h9 : n<863988000
  · exact sweep (k:=5) (m:=13) (b:=21547) (s:=53) (i:=2453) (x:=1319) (j:=812) (d:=3806613)
      (by decide +kernel) n (by change 699829200≤n;omega) (by change n<863988000;omega)
  exact sweep (k:=5) (m:=13) (b:=23942) (s:=58) (i:=1879) (x:=1324) (j:=814) (d:=4287463)
    (by decide +kernel) n (by change 863988000≤n;omega) (by change n<1000073151;omega)

end PolygonCheck
