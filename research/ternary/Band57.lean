import Wave

/-! Polygonal summands of orders 5, 5 and 7, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair57 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 5 x +
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 7 z=n := by
  intro n hn
  by_cases h0 : n<8638800
  · exact sweep (k:=5) (m:=7) (b:=0) (s:=0) (i:=2400) (x:=355) (j:=253) (d:=189732)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<8638800;omega)
  by_cases h1 : n<34557600
  · exact sweep (k:=5) (m:=7) (b:=2366) (s:=34) (i:=2434) (x:=526) (j:=374) (d:=417254)
      (by decide +kernel) n (by change 8638800≤n;omega) (by change n<34557600;omega)
  by_cases h2 : n<77756400
  · exact sweep (k:=5) (m:=7) (b:=4766) (s:=34) (i:=2434) (x:=620) (j:=441) (d:=688417)
      (by decide +kernel) n (by change 34557600≤n;omega) (by change n<77756400;omega)
  by_cases h3 : n<138235200
  · exact sweep (k:=5) (m:=7) (b:=7167) (s:=33) (i:=2433) (x:=739) (j:=526) (d:=907495)
      (by decide +kernel) n (by change 77756400≤n;omega) (by change n<138235200;omega)
  by_cases h4 : n<215994000
  · exact sweep (k:=5) (m:=7) (b:=9556) (s:=44) (i:=2444) (x:=900) (j:=505) (d:=1399810)
      (by decide +kernel) n (by change 138235200≤n;omega) (by change n<215994000;omega)
  by_cases h5 : n<311032800
  · exact sweep (k:=5) (m:=7) (b:=11965) (s:=35) (i:=2435) (x:=986) (j:=701) (d:=1474387)
      (by decide +kernel) n (by change 215994000≤n;omega) (by change n<311032800;omega)
  by_cases h6 : n<423351600
  · exact sweep (k:=5) (m:=7) (b:=14359) (s:=41) (i:=2441) (x:=999) (j:=710) (d:=2021901)
      (by decide +kernel) n (by change 311032800≤n;omega) (by change n<423351600;omega)
  by_cases h7 : n<552950400
  · exact sweep (k:=5) (m:=7) (b:=16760) (s:=40) (i:=2440) (x:=925) (j:=844) (d:=2162383)
      (by decide +kernel) n (by change 423351600≤n;omega) (by change n<552950400;omega)
  by_cases h8 : n<699829200
  · exact sweep (k:=5) (m:=7) (b:=19160) (s:=40) (i:=2440) (x:=1234) (j:=694) (d:=2450007)
      (by decide +kernel) n (by change 552950400≤n;omega) (by change n<699829200;omega)
  by_cases h9 : n<863988000
  · exact sweep (k:=5) (m:=7) (b:=21559) (s:=41) (i:=2441) (x:=1028) (j:=937) (d:=2729814)
      (by decide +kernel) n (by change 699829200≤n;omega) (by change n<863988000;omega)
  exact sweep (k:=5) (m:=7) (b:=23957) (s:=43) (i:=1864) (x:=1432) (j:=804) (d:=3212571)
    (by decide +kernel) n (by change 863988000≤n;omega) (by change n<1000073151;omega)

end PolygonCheck
