import Bundle

/-! Rounded polygonal sums for 9 ≤ d < 13. -/

namespace Levels.Sweep.D9

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_0 : Part 9 36864 55848988 :=
  verified (g:=1) (x:=279) (b:=0) (k:=82) (z:=3187) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_1 : Part 9 55848988 144268813 :=
  verified (g:=1) (x:=394) (b:=3145) (k:=42) (z:=1977) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_2 : Part 9 144268813 245393140 :=
  verified (g:=1) (x:=449) (b:=5088) (k:=34) (z:=1592) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_3 : Part 9 245393140 354255601 :=
  verified (g:=1) (x:=492) (b:=6649) (k:=31) (z:=1377) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_4 : Part 9 354255601 468620946 :=
  verified (g:=1) (x:=474) (b:=8002) (k:=24) (z:=1229) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_5 : Part 9 468620946 594833200 :=
  verified (g:=1) (x:=559) (b:=9202) (k:=29) (z:=1198) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_6 : Part 9 594833200 732011113 :=
  verified (g:=1) (x:=588) (b:=10372) (k:=28) (z:=1165) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_7 : Part 9 732011113 845215063 :=
  verified (g:=1) (x:=609) (b:=11510) (k:=27) (z:=887) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_8 : Part 9 845215063 968013388 :=
  verified (g:=1) (x:=630) (b:=12370) (k:=27) (z:=897) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s9_9 : Part 9 968013388 1000000001 :=
  verified (g:=1) (x:=632) (b:=13242) (k:=25) (z:=243) (by decide +kernel)

theorem d9 : Block 9 10 := singleton (join (join (join s9_0 s9_1) (join s9_2 (join s9_3 s9_4))) (join (join s9_5 s9_6) (join s9_7 (join s9_8 s9_9))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_0 : Part 10 40960 48175166 :=
  verified (g:=1) (x:=240) (b:=0) (k:=83) (z:=2834) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_1 : Part 10 48175166 127544871 :=
  verified (g:=1) (x:=340) (b:=2799) (k:=35) (z:=1812) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_2 : Part 10 127544871 220456754 :=
  verified (g:=1) (x:=389) (b:=4583) (k:=28) (z:=1479) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_3 : Part 10 220456754 349080164 :=
  verified (g:=1) (x:=436) (b:=6035) (k:=27) (z:=1593) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_4 : Part 10 349080164 457129001 :=
  verified (g:=1) (x:=466) (b:=7604) (k:=24) (z:=1125) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_5 : Part 10 457129001 576896786 :=
  verified (g:=1) (x:=549) (b:=8699) (k:=30) (z:=1107) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_6 : Part 10 576896786 707062136 :=
  verified (g:=1) (x:=519) (b:=9782) (k:=24) (z:=1074) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_7 : Part 10 707062136 843329136 :=
  verified (g:=1) (x:=543) (b:=10833) (k:=23) (z:=1023) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_8 : Part 10 843329136 942093111 :=
  verified (g:=1) (x:=558) (b:=11834) (k:=22) (z:=697) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s10_9 : Part 10 942093111 1000000001 :=
  verified (g:=1) (x:=626) (b:=12504) (k:=27) (z:=407) (by decide +kernel)

theorem d10 : Block 10 11 := singleton (join (join (join s10_0 s10_1) (join s10_2 (join s10_3 s10_4))) (join (join s10_5 s10_6) (join s10_7 (join s10_8 s10_9))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_0 : Part 11 45056 67376890 :=
  verified (g:=1) (x:=284) (b:=0) (k:=83) (z:=3220) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_1 : Part 11 67376890 147991650 :=
  verified (g:=1) (x:=345) (b:=3188) (k:=32) (z:=1584) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_2 : Part 11 147991650 240485322 :=
  verified (g:=1) (x:=350) (b:=4750) (k:=22) (z:=1333) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_3 : Part 11 240485322 340110127 :=
  verified (g:=1) (x:=472) (b:=6051) (k:=32) (z:=1183) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_4 : Part 11 340110127 445153626 :=
  verified (g:=1) (x:=504) (b:=7203) (k:=31) (z:=1073) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_5 : Part 11 445153626 562738485 :=
  verified (g:=1) (x:=480) (b:=8252) (k:=24) (z:=1053) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_6 : Part 11 562738485 690867945 :=
  verified (g:=1) (x:=562) (b:=9275) (k:=30) (z:=1035) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_7 : Part 11 690867945 797632617 :=
  verified (g:=1) (x:=583) (b:=10281) (k:=29) (z:=797) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_8 : Part 11 797632617 903461805 :=
  verified (g:=1) (x:=600) (b:=11050) (k:=28) (z:=740) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s11_9 : Part 11 903461805 1000000001 :=
  verified (g:=1) (x:=612) (b:=11762) (k:=28) (z:=642) (by decide +kernel)

theorem d11 : Block 11 12 := singleton (join (join (join s11_0 s11_1) (join s11_2 (join s11_3 s11_4))) (join (join s11_5 s11_6) (join s11_7 (join s11_8 s11_9))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_0 : Part 12 49152 62395456 :=
  verified (g:=1) (x:=273) (b:=0) (k:=84) (z:=2986) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_1 : Part 12 62395456 162935425 :=
  verified (g:=1) (x:=346) (b:=2951) (k:=35) (z:=1874) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_2 : Part 12 162935425 279558880 :=
  verified (g:=1) (x:=396) (b:=4796) (k:=29) (z:=1524) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_3 : Part 12 279558880 379555288 :=
  verified (g:=1) (x:=427) (b:=6295) (k:=25) (z:=1069) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_4 : Part 12 379555288 488826001 :=
  verified (g:=1) (x:=455) (b:=7339) (k:=25) (z:=1018) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_5 : Part 12 488826001 609678225 :=
  verified (g:=1) (x:=480) (b:=8333) (k:=24) (z:=1000) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_6 : Part 12 609678225 739687120 :=
  verified (g:=1) (x:=504) (b:=9309) (k:=24) (z:=971) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_7 : Part 12 739687120 845702496 :=
  verified (g:=1) (x:=522) (b:=10257) (k:=23) (z:=735) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_8 : Part 12 845702496 942825016 :=
  verified (g:=1) (x:=595) (b:=10964) (k:=28) (z:=642) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s12_9 : Part 12 942825016 1000000001 :=
  verified (g:=1) (x:=600) (b:=11579) (k:=27) (z:=374) (by decide +kernel)

theorem d12 : Block 12 13 := singleton (join (join (join s12_0 s12_1) (join s12_2 (join s12_3 s12_4))) (join (join s12_5 s12_6) (join s12_7 (join s12_8 s12_9))))

theorem checked : Block 9 13 :=
  (merge (merge d9 d10) (merge d11 d12))

end Levels.Sweep.D9
