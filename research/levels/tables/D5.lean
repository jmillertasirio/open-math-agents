import Bundle

/-! Rounded polygonal sums for 5 ≤ d < 9. -/

namespace Levels.Sweep.D5

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_0 : Part 5 20480 58138026 :=
  verified (g:=1) (x:=352) (b:=0) (k:=76) (z:=4076) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_1 : Part 5 58138026 147086304 :=
  verified (g:=1) (x:=442) (b:=4039) (k:=37) (z:=2444) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_2 : Part 5 147086304 246233934 :=
  verified (g:=1) (x:=559) (b:=6446) (k:=37) (z:=1942) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_3 : Part 5 246233934 351025750 :=
  verified (g:=1) (x:=609) (b:=8354) (k:=34) (z:=1661) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_4 : Part 5 351025750 460273914 :=
  verified (g:=1) (x:=653) (b:=9982) (k:=33) (z:=1486) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_5 : Part 5 460273914 570276375 :=
  verified (g:=1) (x:=687) (b:=11436) (k:=32) (z:=1329) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_6 : Part 5 570276375 690087069 :=
  verified (g:=1) (x:=722) (b:=12733) (k:=32) (z:=1309) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_7 : Part 5 690087069 789879294 :=
  verified (g:=1) (x:=745) (b:=14011) (k:=31) (z:=1012) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_8 : Part 5 789879294 889587514 :=
  verified (g:=1) (x:=787) (b:=14991) (k:=32) (z:=952) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s5_9 : Part 5 889587514 1000000001 :=
  verified (g:=1) (x:=787) (b:=15913) (k:=30) (z:=991) (by decide +kernel)

theorem d5 : Block 5 6 := singleton (join (join (join s5_0 s5_1) (join s5_2 (join s5_3 s5_4))) (join (join s5_5 s5_6) (join s5_7 (join s5_8 s5_9))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_0 : Part 6 24576 66508102 :=
  verified (g:=1) (x:=350) (b:=0) (k:=78) (z:=4078) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_1 : Part 6 66508102 175807710 :=
  verified (g:=1) (x:=446) (b:=4039) (k:=39) (z:=2591) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_2 : Part 6 175807710 270972751 :=
  verified (g:=1) (x:=497) (b:=6600) (k:=30) (z:=1631) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_3 : Part 6 270972751 371072800 :=
  verified (g:=1) (x:=597) (b:=8196) (k:=35) (z:=1436) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_4 : Part 6 371072800 474509980 :=
  verified (g:=1) (x:=634) (b:=9599) (k:=33) (z:=1293) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_5 : Part 6 474509980 582703390 :=
  verified (g:=1) (x:=667) (b:=10859) (k:=33) (z:=1211) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_6 : Part 6 582703390 674921430 :=
  verified (g:=1) (x:=693) (b:=12038) (k:=32) (z:=952) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_7 : Part 6 674921430 770798050 :=
  verified (g:=1) (x:=716) (b:=12958) (k:=32) (z:=924) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_8 : Part 6 770798050 867258325 :=
  verified (g:=1) (x:=738) (b:=13851) (k:=31) (z:=874) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_9 : Part 6 867258325 972644562 :=
  verified (g:=1) (x:=683) (b:=14700) (k:=25) (z:=894) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s6_10 : Part 6 972644562 1000000001 :=
  verified (g:=1) (x:=760) (b:=15564) (k:=30) (z:=248) (by decide +kernel)

theorem d6 : Block 6 7 := singleton (join (join (join s6_0 s6_1) (join s6_2 (join s6_3 s6_4))) (join (join s6_5 (join s6_6 s6_7)) (join s6_8 (join s6_9 s6_10))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_0 : Part 7 28672 74711050 :=
  verified (g:=1) (x:=350) (b:=0) (k:=80) (z:=4075) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_1 : Part 7 74711050 177790081 :=
  verified (g:=1) (x:=435) (b:=4037) (k:=38) (z:=2249) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_2 : Part 7 177790081 267402083 :=
  verified (g:=1) (x:=534) (b:=6249) (k:=37) (z:=1460) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_3 : Part 7 267402083 362446400 :=
  verified (g:=1) (x:=518) (b:=7680) (k:=29) (z:=1295) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_4 : Part 7 362446400 461193758 :=
  verified (g:=1) (x:=550) (b:=8947) (k:=28) (z:=1177) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_5 : Part 7 461193758 565045741 :=
  verified (g:=1) (x:=644) (b:=10090) (k:=34) (z:=1116) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_6 : Part 7 565045741 653694455 :=
  verified (g:=1) (x:=667) (b:=11173) (k:=33) (z:=880) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_7 : Part 7 653694455 770078471 :=
  verified (g:=1) (x:=625) (b:=12026) (k:=27) (z:=1056) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_8 : Part 7 770078471 863402086 :=
  verified (g:=1) (x:=644) (b:=13056) (k:=26) (z:=796) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_9 : Part 7 863402086 949600936 :=
  verified (g:=1) (x:=733) (b:=13820) (k:=32) (z:=707) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s7_10 : Part 7 949600936 1000000001 :=
  verified (g:=1) (x:=738) (b:=14496) (k:=31) (z:=412) (by decide +kernel)

theorem d7 : Block 7 8 := singleton (join (join (join s7_0 s7_1) (join s7_2 (join s7_3 s7_4))) (join (join s7_5 (join s7_6 s7_7)) (join s7_8 (join s7_9 s7_10))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_0 : Part 8 32768 63674529 :=
  verified (g:=1) (x:=328) (b:=0) (k:=81) (z:=3569) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_1 : Part 8 63674529 158969049 :=
  verified (g:=1) (x:=412) (b:=3529) (k:=40) (z:=2110) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_2 : Part 8 158969049 266420800 :=
  verified (g:=1) (x:=421) (b:=5613) (k:=26) (z:=1687) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_3 : Part 8 266420800 381466185 :=
  verified (g:=1) (x:=512) (b:=7270) (k:=30) (z:=1465) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_4 : Part 8 381466185 502162332 :=
  verified (g:=1) (x:=493) (b:=8712) (k:=23) (z:=1310) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_5 : Part 8 502162332 632992512 :=
  verified (g:=1) (x:=580) (b:=9994) (k:=28) (z:=1258) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_6 : Part 8 632992512 744639264 :=
  verified (g:=1) (x:=604) (b:=11225) (k:=27) (z:=979) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_7 : Part 8 744639264 859045888 :=
  verified (g:=1) (x:=626) (b:=12177) (k:=27) (z:=931) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_8 : Part 8 859045888 971004736 :=
  verified (g:=1) (x:=646) (b:=13081) (k:=27) (z:=855) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s8_9 : Part 8 971004736 1000000001 :=
  verified (g:=1) (x:=719) (b:=13905) (k:=31) (z:=238) (by decide +kernel)

theorem d8 : Block 8 9 := singleton (join (join (join s8_0 s8_1) (join s8_2 (join s8_3 s8_4))) (join (join s8_5 s8_6) (join s8_7 (join s8_8 s8_9))))

theorem checked : Block 5 9 :=
  (merge (merge d5 d6) (merge d7 d8))

end Levels.Sweep.D5
