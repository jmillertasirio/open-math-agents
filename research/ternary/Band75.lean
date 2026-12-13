import Wave

/-! Polygonal summands of orders 7, 7 and 5, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair75 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 7 x +
      Nat.generalizedPolygonalNumber 7 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 5 z=n := by
  intro n hn
  by_cases h0 : n<14396400
  · exact sweep (k:=7) (m:=5) (b:=0) (s:=0) (i:=2400) (x:=382) (j:=357) (d:=323087)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<14396400;omega)
  by_cases h1 : n<57592800
  · exact sweep (k:=7) (m:=5) (b:=2367) (s:=33) (i:=2433) (x:=512) (j:=606) (d:=699565)
      (by decide +kernel) n (by change 14396400≤n;omega) (by change n<57592800;omega)
  by_cases h2 : n<129589200
  · exact sweep (k:=7) (m:=5) (b:=4765) (s:=35) (i:=2435) (x:=555) (j:=843) (d:=1180878)
      (by decide +kernel) n (by change 57592800≤n;omega) (by change n<129589200;omega)
  by_cases h3 : n<230385600
  · exact sweep (k:=7) (m:=5) (b:=7159) (s:=41) (i:=2441) (x:=836) (j:=782) (d:=1808843)
      (by decide +kernel) n (by change 129589200≤n;omega) (by change n<230385600;omega)
  by_cases h4 : n<359982000
  · exact sweep (k:=7) (m:=5) (b:=9557) (s:=43) (i:=2443) (x:=1007) (j:=764) (d:=2505484)
      (by decide +kernel) n (by change 230385600≤n;omega) (by change n<359982000;omega)
  by_cases h5 : n<518378400
  · exact sweep (k:=7) (m:=5) (b:=11961) (s:=39) (i:=2439) (x:=1047) (j:=979) (d:=2809614)
      (by decide +kernel) n (by change 359982000≤n;omega) (by change n<518378400;omega)
  by_cases h6 : n<705574800
  · exact sweep (k:=7) (m:=5) (b:=14361) (s:=39) (i:=2439) (x:=1003) (j:=1188) (d:=3073346)
      (by decide +kernel) n (by change 518378400≤n;omega) (by change n<705574800;omega)
  by_cases h7 : n<921571200
  · exact sweep (k:=7) (m:=5) (b:=16749) (s:=51) (i:=2451) (x:=1236) (j:=1156) (d:=4678172)
      (by decide +kernel) n (by change 705574800≤n;omega) (by change n<921571200;omega)
  exact sweep (k:=7) (m:=5) (b:=19157) (s:=43) (i:=844) (x:=1318) (j:=1000) (d:=4326029)
    (by decide +kernel) n (by change 921571200≤n;omega) (by change n<1000070001;omega)

end PolygonCheck
