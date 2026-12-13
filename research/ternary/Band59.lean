import Wave

/-! Polygonal summands of orders 5, 5 and 9, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair59 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 5 x +
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 9 z=n := by
  intro n hn
  by_cases h0 : n<8638800
  · exact sweep (k:=5) (m:=9) (b:=0) (s:=0) (i:=2400) (x:=286) (j:=222) (d:=211875)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<8638800;omega)
  by_cases h1 : n<34557600
  · exact sweep (k:=5) (m:=9) (b:=2361) (s:=39) (i:=2439) (x:=573) (j:=272) (d:=549056)
      (by decide +kernel) n (by change 8638800≤n;omega) (by change n<34557600;omega)
  by_cases h2 : n<77756400
  · exact sweep (k:=5) (m:=9) (b:=4763) (s:=37) (i:=2437) (x:=536) (j:=415) (d:=789694)
      (by decide +kernel) n (by change 34557600≤n;omega) (by change n<77756400;omega)
  by_cases h3 : n<138235200
  · exact sweep (k:=5) (m:=9) (b:=7161) (s:=39) (i:=2439) (x:=778) (j:=468) (d:=1024560)
      (by decide +kernel) n (by change 77756400≤n;omega) (by change n<138235200;omega)
  by_cases h4 : n<215994000
  · exact sweep (k:=5) (m:=9) (b:=9565) (s:=35) (i:=2435) (x:=780) (j:=602) (d:=1223490)
      (by decide +kernel) n (by change 138235200≤n;omega) (by change n<215994000;omega)
  by_cases h5 : n<311032800
  · exact sweep (k:=5) (m:=9) (b:=11957) (s:=43) (i:=2443) (x:=829) (j:=639) (d:=1644904)
      (by decide +kernel) n (by change 215994000≤n;omega) (by change n<311032800;omega)
  by_cases h6 : n<423351600
  · exact sweep (k:=5) (m:=9) (b:=14362) (s:=38) (i:=2438) (x:=1167) (j:=702) (d:=1920217)
      (by decide +kernel) n (by change 311032800≤n;omega) (by change n<423351600;omega)
  by_cases h7 : n<552950400
  · exact sweep (k:=5) (m:=9) (b:=16760) (s:=40) (i:=2440) (x:=1036) (j:=799) (d:=2247539)
      (by decide +kernel) n (by change 423351600≤n;omega) (by change n<552950400;omega)
  by_cases h8 : n<699829200
  · exact sweep (k:=5) (m:=9) (b:=19156) (s:=44) (i:=2444) (x:=1118) (j:=862) (d:=2618953)
      (by decide +kernel) n (by change 552950400≤n;omega) (by change n<699829200;omega)
  by_cases h9 : n<863988000
  · exact sweep (k:=5) (m:=9) (b:=21559) (s:=41) (i:=2441) (x:=1152) (j:=889) (d:=2900198)
      (by decide +kernel) n (by change 699829200≤n;omega) (by change n<863988000;omega)
  exact sweep (k:=5) (m:=9) (b:=23954) (s:=46) (i:=1867) (x:=1333) (j:=801) (d:=3559361)
    (by decide +kernel) n (by change 863988000≤n;omega) (by change n<1000073151;omega)

end PolygonCheck
