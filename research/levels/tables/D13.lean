import Bundle

/-! Rounded polygonal sums for 13 ≤ d < 18. -/

namespace Levels.Sweep.D13

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_0 : Part 13 53248 57570296 :=
  verified (g:=1) (x:=237) (b:=0) (k:=84) (z:=2771) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_1 : Part 13 57570296 130765176 :=
  verified (g:=1) (x:=323) (b:=2737) (k:=34) (z:=1439) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_2 : Part 13 130765176 216322396 :=
  verified (g:=1) (x:=365) (b:=4148) (k:=28) (z:=1223) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_3 : Part 13 216322396 335025474 :=
  verified (g:=1) (x:=407) (b:=5344) (k:=27) (z:=1340) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_4 : Part 13 335025474 465302267 :=
  verified (g:=1) (x:=492) (b:=6652) (k:=32) (z:=1225) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_5 : Part 13 465302267 614074189 :=
  verified (g:=1) (x:=474) (b:=7852) (k:=25) (z:=1197) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_6 : Part 13 614074189 743499147 :=
  verified (g:=1) (x:=530) (b:=9022) (k:=27) (z:=935) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_7 : Part 13 743499147 876999179 :=
  verified (g:=1) (x:=517) (b:=9933) (k:=24) (z:=881) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s13_8 : Part 13 876999179 1000000001 :=
  verified (g:=1) (x:=530) (b:=10791) (k:=23) (z:=757) (by decide +kernel)

theorem d13 : Block 13 14 := singleton (join (join (join s13_0 s13_1) (join s13_2 s13_3)) (join (join s13_4 s13_5) (join s13_6 (join s13_7 s13_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_0 : Part 14 57344 52903468 :=
  verified (g:=1) (x:=229) (b:=0) (k:=85) (z:=2572) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_1 : Part 14 52903468 143655486 :=
  verified (g:=1) (x:=326) (b:=2535) (k:=37) (z:=1703) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_2 : Part 14 143655486 227489781 :=
  verified (g:=1) (x:=365) (b:=4210) (k:=28) (z:=1123) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_3 : Part 14 227489781 343174150 :=
  verified (g:=1) (x:=404) (b:=5306) (k:=27) (z:=1244) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_4 : Part 14 343174150 470700231 :=
  verified (g:=1) (x:=437) (b:=6524) (k:=26) (z:=1147) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_5 : Part 14 470700231 584896951 :=
  verified (g:=1) (x:=462) (b:=7646) (k:=25) (z:=905) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_6 : Part 14 584896951 741057625 :=
  verified (g:=1) (x:=489) (b:=8526) (k:=25) (z:=1099) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_7 : Part 14 741057625 870039325 :=
  verified (g:=1) (x:=509) (b:=9601) (k:=24) (z:=828) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s14_8 : Part 14 870039325 1000000001 :=
  verified (g:=1) (x:=527) (b:=10405) (k:=24) (z:=776) (by decide +kernel)

theorem d14 : Block 14 15 := singleton (join (join (join s14_0 s14_1) (join s14_2 s14_3)) (join (join s14_4 s14_5) (join s14_6 (join s14_7 s14_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_0 : Part 15 61440 49432734 :=
  verified (g:=1) (x:=247) (b:=0) (k:=85) (z:=2412) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_1 : Part 15 49432734 136446364 :=
  verified (g:=1) (x:=317) (b:=2374) (k:=38) (z:=1633) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_2 : Part 15 136446364 239807584 :=
  verified (g:=1) (x:=327) (b:=3983) (k:=24) (z:=1329) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_3 : Part 15 239807584 354121300 :=
  verified (g:=1) (x:=400) (b:=5285) (k:=27) (z:=1170) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_4 : Part 15 354121300 484592976 :=
  verified (g:=1) (x:=434) (b:=6429) (k:=26) (z:=1122) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_5 : Part 15 484592976 632402251 :=
  verified (g:=1) (x:=463) (b:=7526) (k:=25) (z:=1100) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_6 : Part 15 632402251 759643081 :=
  verified (g:=1) (x:=436) (b:=8606) (k:=20) (z:=848) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_7 : Part 15 759643081 889646836 :=
  verified (g:=1) (x:=505) (b:=9430) (k:=24) (z:=801) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s15_8 : Part 15 889646836 1000000001 :=
  verified (g:=1) (x:=515) (b:=10208) (k:=23) (z:=639) (by decide +kernel)

theorem d15 : Block 15 16 := singleton (join (join (join s15_0 s15_1) (join s15_2 s15_3)) (join (join s15_4 s15_5) (join s15_6 (join s15_7 s15_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_0 : Part 16 65536 70537600 :=
  verified (g:=1) (x:=238) (b:=0) (k:=85) (z:=2800) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_1 : Part 16 70537600 160545792 :=
  verified (g:=1) (x:=325) (b:=2766) (k:=34) (z:=1458) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_2 : Part 16 160545792 251909801 :=
  verified (g:=1) (x:=363) (b:=4196) (k:=28) (z:=1095) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_3 : Part 16 251909801 365026497 :=
  verified (g:=1) (x:=398) (b:=5264) (k:=27) (z:=1105) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_4 : Part 16 365026497 496650937 :=
  verified (g:=1) (x:=429) (b:=6343) (k:=26) (z:=1086) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_5 : Part 16 496650937 645143065 :=
  verified (g:=1) (x:=459) (b:=7404) (k:=25) (z:=1063) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_6 : Part 16 645143065 772487905 :=
  verified (g:=1) (x:=507) (b:=8440) (k:=27) (z:=825) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_7 : Part 16 772487905 901540657 :=
  verified (g:=1) (x:=498) (b:=9241) (k:=24) (z:=768) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s16_8 : Part 16 901540657 1000000001 :=
  verified (g:=1) (x:=507) (b:=9986) (k:=23) (z:=556) (by decide +kernel)

theorem d16 : Block 16 17 := singleton (join (join (join s16_0 s16_1) (join s16_2 s16_3)) (join (join s16_4 s16_5) (join s16_6 (join s16_7 s16_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_0 : Part 17 69632 66490011 :=
  verified (g:=1) (x:=232) (b:=0) (k:=86) (z:=2646) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_1 : Part 17 66490011 153031743 :=
  verified (g:=1) (x:=317) (b:=2611) (k:=35) (z:=1403) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_2 : Part 17 153031743 254371950 :=
  verified (g:=1) (x:=323) (b:=3991) (k:=23) (z:=1184) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_3 : Part 17 254371950 366660195 :=
  verified (g:=1) (x:=354) (b:=5153) (k:=22) (z:=1060) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_4 : Part 17 366660195 497768118 :=
  verified (g:=1) (x:=425) (b:=6187) (k:=26) (z:=1052) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_5 : Part 17 497768118 645583518 :=
  verified (g:=1) (x:=453) (b:=7213) (k:=26) (z:=1031) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_6 : Part 17 645583518 772161796 :=
  verified (g:=1) (x:=473) (b:=8220) (k:=24) (z:=796) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_7 : Part 17 772161796 900419356 :=
  verified (g:=1) (x:=492) (b:=8992) (k:=24) (z:=744) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s17_8 : Part 17 900419356 1000000001 :=
  verified (g:=1) (x:=500) (b:=9713) (k:=23) (z:=548) (by decide +kernel)

theorem d17 : Block 17 18 := singleton (join (join (join s17_0 s17_1) (join s17_2 s17_3)) (join (join s17_4 s17_5) (join s17_6 (join s17_7 s17_8))))

theorem checked : Block 13 18 :=
  (merge (merge d13 d14) (merge d15 (merge d16 d17)))

end Levels.Sweep.D13
