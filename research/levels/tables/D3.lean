import Bundle

/-! Rounded polygonal sums for 3 ≤ d < 5. -/

namespace Levels.Sweep.D3

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_0 : Part 3 12288 41406145 :=
  verified (g:=1) (x:=479) (b:=0) (k:=70) (z:=4070) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_1 : Part 3 41406145 106723089 :=
  verified (g:=1) (x:=607) (b:=4007) (k:=63) (z:=2527) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_2 : Part 3 106723089 163123093 :=
  verified (g:=1) (x:=675) (b:=6486) (k:=48) (z:=1592) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_3 : Part 3 163123093 239057434 :=
  verified (g:=1) (x:=742) (b:=8031) (k:=47) (z:=1748) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_4 : Part 3 239057434 301110100 :=
  verified (g:=1) (x:=874) (b:=9725) (k:=54) (z:=1250) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_5 : Part 3 301110100 364797880 :=
  verified (g:=1) (x:=825) (b:=10932) (k:=43) (z:=1148) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_6 : Part 3 364797880 446939046 :=
  verified (g:=1) (x:=867) (b:=12037) (k:=43) (z:=1334) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_7 : Part 3 446939046 513064201 :=
  verified (g:=1) (x:=897) (b:=13329) (k:=42) (z:=997) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_8 : Part 3 513064201 566233675 :=
  verified (g:=1) (x:=1022) (b:=14275) (k:=51) (z:=775) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_9 : Part 3 566233675 609312942 :=
  verified (g:=1) (x:=1042) (b:=15000) (k:=50) (z:=612) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_10 : Part 3 609312942 678868884 :=
  verified (g:=1) (x:=963) (b:=15571) (k:=41) (z:=908) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_11 : Part 3 678868884 749930020 :=
  verified (g:=1) (x:=986) (b:=16438) (k:=41) (z:=882) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_12 : Part 3 749930020 804402703 :=
  verified (g:=1) (x:=1004) (b:=17280) (k:=40) (z:=658) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_13 : Part 3 804402703 838112785 :=
  verified (g:=1) (x:=1127) (b:=17889) (k:=49) (z:=421) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_14 : Part 3 838112785 905514012 :=
  verified (g:=1) (x:=1034) (b:=18270) (k:=40) (z:=762) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_15 : Part 3 905514012 942423516 :=
  verified (g:=1) (x:=1160) (b:=18983) (k:=49) (z:=433) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_16 : Part 3 942423516 971673490 :=
  verified (g:=1) (x:=1170) (b:=19367) (k:=49) (z:=348) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s3_17 : Part 3 971673490 1000000001 :=
  verified (g:=1) (x:=1174) (b:=19667) (k:=48) (z:=334) (by decide +kernel)

theorem d3 : Block 3 4 := singleton (join (join (join (join s3_0 s3_1) (join s3_2 s3_3)) (join (join s3_4 s3_5) (join s3_6 (join s3_7 s3_8)))) (join (join (join s3_9 s3_10) (join s3_11 s3_12)) (join (join s3_13 s3_14) (join s3_15 (join s3_16 s3_17)))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_0 : Part 4 16384 77226280 :=
  verified (g:=1) (x:=434) (b:=0) (k:=74) (z:=5074) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_1 : Part 4 77226280 156414081 :=
  verified (g:=1) (x:=575) (b:=5025) (k:=49) (z:=2196) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_2 : Part 4 156414081 242011008 :=
  verified (g:=1) (x:=640) (b:=7179) (k:=42) (z:=1803) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_3 : Part 4 242011008 331927045 :=
  verified (g:=1) (x:=694) (b:=8942) (k:=40) (z:=1577) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_4 : Part 4 331927045 424377920 :=
  verified (g:=1) (x:=737) (b:=10481) (k:=38) (z:=1413) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_5 : Part 4 424377920 519372576 :=
  verified (g:=1) (x:=775) (b:=11857) (k:=37) (z:=1301) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_6 : Part 4 519372576 616362000 :=
  verified (g:=1) (x:=808) (b:=13121) (k:=37) (z:=1213) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_7 : Part 4 616362000 697931521 :=
  verified (g:=1) (x:=834) (b:=14298) (k:=36) (z:=955) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_8 : Part 4 697931521 764420181 :=
  verified (g:=1) (x:=908) (b:=15213) (k:=40) (z:=750) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_9 : Part 4 764420181 848199045 :=
  verified (g:=1) (x:=875) (b:=15928) (k:=35) (z:=887) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_10 : Part 4 848199045 927872533 :=
  verified (g:=1) (x:=895) (b:=16780) (k:=35) (z:=807) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s4_11 : Part 4 927872533 1000000001 :=
  verified (g:=1) (x:=908) (b:=17552) (k:=35) (z:=706) (by decide +kernel)

theorem d4 : Block 4 5 := singleton (join (join (join s4_0 (join s4_1 s4_2)) (join s4_3 (join s4_4 s4_5))) (join (join s4_6 (join s4_7 s4_8)) (join s4_9 (join s4_10 s4_11))))

theorem checked : Block 3 5 :=
  (merge d3 d4)

end Levels.Sweep.D3
