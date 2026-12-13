import Wave

/-! Polygonal summands of orders 5, 5 and 10, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair510 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 5 x +
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 10 z=n := by
  intro n hn
  by_cases h0 : n<8638800
  · exact sweep (k:=5) (m:=10) (b:=0) (s:=0) (i:=2400) (x:=413) (j:=184) (d:=232711)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<8638800;omega)
  by_cases h1 : n<34557600
  · exact sweep (k:=5) (m:=10) (b:=2360) (s:=40) (i:=2440) (x:=521) (j:=377) (d:=527080)
      (by decide +kernel) n (by change 8638800≤n;omega) (by change n<34557600;omega)
  by_cases h2 : n<77756400
  · exact sweep (k:=5) (m:=10) (b:=4756) (s:=44) (i:=2444) (x:=700) (j:=394) (d:=925736)
      (by decide +kernel) n (by change 34557600≤n;omega) (by change n<77756400;omega)
  by_cases h3 : n<138235200
  · exact sweep (k:=5) (m:=10) (b:=7154) (s:=46) (i:=2446) (x:=779) (j:=563) (d:=1282681)
      (by decide +kernel) n (by change 77756400≤n;omega) (by change n<138235200;omega)
  by_cases h4 : n<215994000
  · exact sweep (k:=5) (m:=10) (b:=9553) (s:=47) (i:=2447) (x:=853) (j:=616) (d:=1584919)
      (by decide +kernel) n (by change 138235200≤n;omega) (by change n<215994000;omega)
  by_cases h5 : n<311032800
  · exact sweep (k:=5) (m:=10) (b:=11948) (s:=52) (i:=2452) (x:=938) (j:=677) (d:=2257529)
      (by decide +kernel) n (by change 215994000≤n;omega) (by change n<311032800;omega)
  by_cases h6 : n<423351600
  · exact sweep (k:=5) (m:=10) (b:=14358) (s:=42) (i:=2442) (x:=1165) (j:=715) (d:=2028775)
      (by decide +kernel) n (by change 311032800≤n;omega) (by change n<423351600;omega)
  by_cases h7 : n<552950400
  · exact sweep (k:=5) (m:=10) (b:=16744) (s:=56) (i:=2456) (x:=877) (j:=840) (d:=2996932)
      (by decide +kernel) n (by change 423351600≤n;omega) (by change n<552950400;omega)
  by_cases h8 : n<699829200
  · exact sweep (k:=5) (m:=10) (b:=19146) (s:=54) (i:=2454) (x:=1244) (j:=700) (d:=3266089)
      (by decide +kernel) n (by change 552950400≤n;omega) (by change n<699829200;omega)
  by_cases h9 : n<863988000
  · exact sweep (k:=5) (m:=10) (b:=21555) (s:=45) (i:=2445) (x:=1436) (j:=881) (d:=3084334)
      (by decide +kernel) n (by change 699829200≤n;omega) (by change n<863988000;omega)
  exact sweep (k:=5) (m:=10) (b:=23946) (s:=54) (i:=1875) (x:=1082) (j:=1037) (d:=4110084)
    (by decide +kernel) n (by change 863988000≤n;omega) (by change n<1000073151;omega)

end PolygonCheck
