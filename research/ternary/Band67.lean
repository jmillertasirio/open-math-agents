import Wave

/-! Polygonal summands of orders 6, 6 and 7, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair67 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 6 x +
      Nat.generalizedPolygonalNumber 6 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 7 z=n := by
  intro n hn
  by_cases h0 : n<11517600
  · exact sweep (k:=6) (m:=7) (b:=0) (s:=0) (i:=2400) (x:=369) (j:=303) (d:=347664)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<11517600;omega)
  by_cases h1 : n<46075200
  · exact sweep (k:=6) (m:=7) (b:=2351) (s:=49) (i:=2449) (x:=502) (j:=530) (d:=875046)
      (by decide +kernel) n (by change 11517600≤n;omega) (by change n<46075200;omega)
  by_cases h2 : n<103672800
  · exact sweep (k:=6) (m:=7) (b:=4741) (s:=59) (i:=2459) (x:=798) (j:=518) (d:=1359796)
      (by decide +kernel) n (by change 46075200≤n;omega) (by change n<103672800;omega)
  by_cases h3 : n<184310400
  · exact sweep (k:=6) (m:=7) (b:=7154) (s:=46) (i:=2446) (x:=906) (j:=743) (d:=1657624)
      (by decide +kernel) n (by change 103672800≤n;omega) (by change n<184310400;omega)
  by_cases h4 : n<287988000
  · exact sweep (k:=6) (m:=7) (b:=9549) (s:=51) (i:=2451) (x:=1010) (j:=830) (d:=2183995)
      (by decide +kernel) n (by change 184310400≤n;omega) (by change n<287988000;omega)
  by_cases h5 : n<414705600
  · exact sweep (k:=6) (m:=7) (b:=11954) (s:=46) (i:=2446) (x:=1087) (j:=892) (d:=2525293)
      (by decide +kernel) n (by change 287988000≤n;omega) (by change n<414705600;omega)
  by_cases h6 : n<564463200
  · exact sweep (k:=6) (m:=7) (b:=14348) (s:=52) (i:=2452) (x:=1022) (j:=1076) (d:=3355168)
      (by decide +kernel) n (by change 414705600≤n;omega) (by change n<564463200;omega)
  by_cases h7 : n<737260800
  · exact sweep (k:=6) (m:=7) (b:=16749) (s:=51) (i:=2451) (x:=1088) (j:=1145) (d:=3804628)
      (by decide +kernel) n (by change 564463200≤n;omega) (by change n<737260800;omega)
  by_cases h8 : n<933098400
  · exact sweep (k:=6) (m:=7) (b:=19146) (s:=54) (i:=2454) (x:=1374) (j:=1128) (d:=4306683)
      (by decide +kernel) n (by change 737260800≤n;omega) (by change n<933098400;omega)
  exact sweep (k:=6) (m:=7) (b:=21532) (s:=68) (i:=829) (x:=1688) (j:=888) (d:=5953451)
    (by decide +kernel) n (by change 933098400≤n;omega) (by change n<1000006281;omega)

end PolygonCheck
