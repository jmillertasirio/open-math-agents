import Bundle

/-! Rounded polygonal sums for 54 ≤ d < 72. -/

namespace Levels.Sweep.D54

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s54_0 : Part 54 221184 204652240 :=
  verified (g:=4) (x:=235) (b:=0) (k:=89) (z:=2704) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s54_1 : Part 54 204652240 684274320 :=
  verified (g:=4) (x:=353) (b:=2659) (k:=45) (z:=2285) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s54_2 : Part 54 684274320 1000000001 :=
  verified (g:=4) (x:=383) (b:=4916) (k:=28) (z:=1061) (by decide +kernel)

theorem d54 : Block 54 55 := singleton (join s54_0 (join s54_1 s54_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s55_0 : Part 55 225280 305776928 :=
  verified (g:=4) (x:=288) (b:=0) (k:=89) (z:=3276) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s55_1 : Part 55 305776928 829065892 :=
  verified (g:=4) (x:=369) (b:=3236) (k:=40) (z:=2158) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s55_2 : Part 55 829065892 1000000001 :=
  verified (g:=4) (x:=382) (b:=5368) (k:=26) (z:=556) (by decide +kernel)

theorem d55 : Block 55 56 := singleton (join s55_0 (join s55_1 s55_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s56_0 : Part 56 229376 202197604 :=
  verified (g:=4) (x:=258) (b:=0) (k:=89) (z:=2641) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s56_1 : Part 56 202197604 684550500 :=
  verified (g:=4) (x:=348) (b:=2597) (k:=44) (z:=2262) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s56_2 : Part 56 684550500 1000000001 :=
  verified (g:=4) (x:=378) (b:=4831) (k:=28) (z:=1042) (by decide +kernel)

theorem d56 : Block 56 57 := singleton (join s56_0 (join s56_1 s56_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s57_0 : Part 57 233472 198732888 :=
  verified (g:=4) (x:=255) (b:=0) (k:=89) (z:=2596) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s57_1 : Part 57 198732888 675866956 :=
  verified (g:=4) (x:=345) (b:=2552) (k:=44) (z:=2235) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s57_2 : Part 57 675866956 1000000001 :=
  verified (g:=4) (x:=377) (b:=4759) (k:=28) (z:=1064) (by decide +kernel)

theorem d57 : Block 57 58 := singleton (join s57_0 (join s57_1 s57_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s58_0 : Part 58 237568 301375070 :=
  verified (g:=5) (x:=254) (b:=0) (k:=89) (z:=3170) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s58_1 : Part 58 301375070 1000000001 :=
  verified (g:=5) (x:=376) (b:=3127) (k:=43) (z:=2647) (by decide +kernel)

theorem d58 : Block 58 59 := singleton (join s58_0 s58_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s59_0 : Part 59 241664 293202655 :=
  verified (g:=5) (x:=279) (b:=0) (k:=89) (z:=3101) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s59_1 : Part 59 293202655 824883805 :=
  verified (g:=5) (x:=360) (b:=3061) (k:=40) (z:=2140) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s59_2 : Part 59 824883805 1000000001 :=
  verified (g:=5) (x:=417) (b:=5169) (k:=32) (z:=558) (by decide +kernel)

theorem d59 : Block 59 60 := singleton (join s59_0 (join s59_1 s59_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s60_0 : Part 60 245760 285268820 :=
  verified (g:=5) (x:=277) (b:=0) (k:=89) (z:=3034) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s60_1 : Part 60 285268820 822362305 :=
  verified (g:=5) (x:=360) (b:=2993) (k:=41) (z:=2158) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s60_2 : Part 60 822362305 1000000001 :=
  verified (g:=5) (x:=374) (b:=5125) (k:=26) (z:=556) (by decide +kernel)

theorem d60 : Block 60 61 := singleton (join s60_0 (join s60_1 s60_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s61_0 : Part 61 249856 283975695 :=
  verified (g:=5) (x:=275) (b:=0) (k:=89) (z:=3003) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s61_1 : Part 61 283975695 821731625 :=
  verified (g:=5) (x:=358) (b:=2962) (k:=41) (z:=2146) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s61_2 : Part 61 821731625 1000000001 :=
  verified (g:=5) (x:=414) (b:=5076) (k:=32) (z:=559) (by decide +kernel)

theorem d61 : Block 61 62 := singleton (join s61_0 (join s61_1 s61_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s62_0 : Part 62 253952 282747165 :=
  verified (g:=5) (x:=274) (b:=0) (k:=89) (z:=2973) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s62_1 : Part 62 282747165 821426575 :=
  verified (g:=5) (x:=356) (b:=2932) (k:=41) (z:=2135) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s62_2 : Part 62 821426575 1000000001 :=
  verified (g:=5) (x:=370) (b:=5041) (k:=26) (z:=550) (by decide +kernel)

theorem d62 : Block 62 63 := singleton (join s62_0 (join s62_1 s62_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s63_0 : Part 63 258048 272292120 :=
  verified (g:=5) (x:=243) (b:=0) (k:=89) (z:=2895) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s63_1 : Part 63 272292120 817876360 :=
  verified (g:=5) (x:=319) (b:=2861) (k:=34) (z:=2156) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s63_2 : Part 63 817876360 1000000001 :=
  verified (g:=5) (x:=369) (b:=4991) (k:=26) (z:=557) (by decide +kernel)

theorem d63 : Block 63 64 := singleton (join s63_0 (join s63_1 s63_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s64_0 : Part 64 262144 274193485 :=
  verified (g:=5) (x:=243) (b:=0) (k:=89) (z:=2883) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s64_1 : Part 64 274193485 818582525 :=
  verified (g:=5) (x:=353) (b:=2841) (k:=42) (z:=2140) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s64_2 : Part 64 818582525 1000000001 :=
  verified (g:=5) (x:=367) (b:=4955) (k:=26) (z:=551) (by decide +kernel)

theorem d64 : Block 64 65 := singleton (join s64_0 (join s64_1 s64_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s65_0 : Part 65 266240 264239825 :=
  verified (g:=5) (x:=266) (b:=0) (k:=89) (z:=2809) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s65_1 : Part 65 264239825 815045060 :=
  verified (g:=5) (x:=352) (b:=2766) (k:=43) (z:=2167) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s65_2 : Part 65 815045060 1000000001 :=
  verified (g:=5) (x:=366) (b:=4907) (k:=26) (z:=558) (by decide +kernel)

theorem d65 : Block 65 66 := singleton (join s65_0 (join s65_1 s65_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s66_0 : Part 66 270336 260410675 :=
  verified (g:=5) (x:=265) (b:=0) (k:=89) (z:=2768) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s66_1 : Part 66 260410675 813515140 :=
  verified (g:=5) (x:=350) (b:=2725) (k:=43) (z:=2167) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s66_2 : Part 66 813515140 1000000001 :=
  verified (g:=5) (x:=365) (b:=4866) (k:=26) (z:=558) (by decide +kernel)

theorem d66 : Block 66 67 := singleton (join s66_0 (join s66_1 s66_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s67_0 : Part 67 274432 259677070 :=
  verified (g:=5) (x:=264) (b:=0) (k:=89) (z:=2744) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s67_1 : Part 67 259677070 769098115 :=
  verified (g:=5) (x:=345) (b:=2702) (k:=42) (z:=2020) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s67_2 : Part 67 769098115 1000000001 :=
  verified (g:=5) (x:=405) (b:=4688) (k:=34) (z:=697) (by decide +kernel)

theorem d67 : Block 67 68 := singleton (join s67_0 (join s67_1 s67_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s68_0 : Part 68 278528 366399340 :=
  verified (g:=5) (x:=258) (b:=0) (k:=89) (z:=3236) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s68_1 : Part 68 366399340 1000000001 :=
  verified (g:=5) (x:=326) (b:=3204) (k:=32) (z:=2142) (by decide +kernel)

theorem d68 : Block 68 69 := singleton (join s68_0 s68_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s69_0 : Part 69 282624 246955055 :=
  verified (g:=5) (x:=233) (b:=0) (k:=89) (z:=2638) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s69_1 : Part 69 246955055 808918495 :=
  verified (g:=5) (x:=348) (b:=2593) (k:=45) (z:=2181) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s69_2 : Part 69 808918495 1000000001 :=
  verified (g:=5) (x:=362) (b:=4748) (k:=26) (z:=560) (by decide +kernel)

theorem d69 : Block 69 70 := singleton (join s69_0 (join s69_1 s69_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s70_0 : Part 70 286720 358688874 :=
  verified (g:=6) (x:=283) (b:=0) (k:=89) (z:=3157) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s70_1 : Part 70 358688874 1000000001 :=
  verified (g:=6) (x:=359) (b:=3117) (k:=40) (z:=2154) (by decide +kernel)

theorem d70 : Block 70 71 := singleton (join s70_0 s70_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s71_0 : Part 71 290816 353829810 :=
  verified (g:=6) (x:=279) (b:=0) (k:=89) (z:=3114) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s71_1 : Part 71 353829810 1000000001 :=
  verified (g:=6) (x:=398) (b:=3064) (k:=50) (z:=2171) (by decide +kernel)

theorem d71 : Block 71 72 := singleton (join s71_0 s71_1)

theorem checked : Block 54 72 :=
  (merge (merge (merge (merge d54 d55) (merge d56 d57)) (merge (merge d58 d59) (merge d60 (merge d61 d62)))) (merge (merge (merge d63 d64) (merge d65 d66)) (merge (merge d67 d68) (merge d69 (merge d70 d71)))))

end Levels.Sweep.D54
