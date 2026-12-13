import Wave

/-! Polygonal summands of orders 6, 6 and 5, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair65 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 6 x +
      Nat.generalizedPolygonalNumber 6 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 5 z=n := by
  intro n hn
  by_cases h0 : n<11517600
  · exact sweep (k:=6) (m:=5) (b:=0) (s:=0) (i:=2400) (x:=346) (j:=366) (d:=257934)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<11517600;omega)
  by_cases h1 : n<46075200
  · exact sweep (k:=6) (m:=5) (b:=2357) (s:=43) (i:=2443) (x:=457) (j:=620) (d:=711355)
      (by decide +kernel) n (by change 11517600≤n;omega) (by change n<46075200;omega)
  by_cases h2 : n<103672800
  · exact sweep (k:=6) (m:=5) (b:=4756) (s:=44) (i:=2444) (x:=723) (j:=604) (d:=1227716)
      (by decide +kernel) n (by change 46075200≤n;omega) (by change n<103672800;omega)
  by_cases h3 : n<184310400
  · exact sweep (k:=6) (m:=5) (b:=7157) (s:=43) (i:=2443) (x:=903) (j:=613) (d:=1606223)
      (by decide +kernel) n (by change 103672800≤n;omega) (by change n<184310400;omega)
  by_cases h4 : n<287988000
  · exact sweep (k:=6) (m:=5) (b:=9544) (s:=56) (i:=2456) (x:=936) (j:=783) (d:=2397191)
      (by decide +kernel) n (by change 184310400≤n;omega) (by change n<287988000;omega)
  by_cases h5 : n<414705600
  · exact sweep (k:=6) (m:=5) (b:=11956) (s:=44) (i:=2444) (x:=1123) (j:=940) (d:=2412752)
      (by decide +kernel) n (by change 287988000≤n;omega) (by change n<414705600;omega)
  by_cases h6 : n<564463200
  · exact sweep (k:=6) (m:=5) (b:=14349) (s:=51) (i:=2451) (x:=1302) (j:=884) (d:=3399246)
      (by decide +kernel) n (by change 414705600≤n;omega) (by change n<564463200;omega)
  by_cases h7 : n<737260800
  · exact sweep (k:=6) (m:=5) (b:=16756) (s:=44) (i:=2444) (x:=1281) (j:=1072) (d:=3340251)
      (by decide +kernel) n (by change 564463200≤n;omega) (by change n<737260800;omega)
  by_cases h8 : n<933098400
  · exact sweep (k:=6) (m:=5) (b:=19151) (s:=49) (i:=2449) (x:=1269) (j:=1343) (d:=4095936)
      (by decide +kernel) n (by change 737260800≤n;omega) (by change n<933098400;omega)
  exact sweep (k:=6) (m:=5) (b:=21549) (s:=51) (i:=812) (x:=1478) (j:=1003) (d:=4449167)
    (by decide +kernel) n (by change 933098400≤n;omega) (by change n<1000006281;omega)

end PolygonCheck
