import Bundle

/-! Rounded polygonal sums for 31 ≤ d < 41. -/

namespace Levels.Sweep.D31

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s31_0 : Part 31 126976 91162376 :=
  verified (g:=2) (x:=219) (b:=0) (k:=88) (z:=2351) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s31_1 : Part 31 91162376 254391060 :=
  verified (g:=2) (x:=315) (b:=2311) (k:=40) (z:=1616) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s31_2 : Part 31 254391060 485163272 :=
  verified (g:=2) (x:=369) (b:=3894) (k:=33) (z:=1529) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s31_3 : Part 31 485163272 778189042 :=
  verified (g:=2) (x:=415) (b:=5393) (k:=30) (z:=1475) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s31_4 : Part 31 778189042 1000000001 :=
  verified (g:=2) (x:=437) (b:=6842) (k:=26) (z:=944) (by decide +kernel)

theorem d31 : Block 31 32 := singleton (join (join s31_0 s31_1) (join s31_2 (join s31_3 s31_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s32_0 : Part 32 131072 90362916 :=
  verified (g:=2) (x:=217) (b:=0) (k:=88) (z:=2306) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s32_1 : Part 32 90362916 250613760 :=
  verified (g:=2) (x:=279) (b:=2274) (k:=32) (z:=1566) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s32_2 : Part 32 250613760 480513242 :=
  verified (g:=2) (x:=364) (b:=3807) (k:=33) (z:=1510) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s32_3 : Part 32 480513242 773078208 :=
  verified (g:=2) (x:=409) (b:=5287) (k:=30) (z:=1457) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s32_4 : Part 32 773078208 1000000001 :=
  verified (g:=2) (x:=433) (b:=6718) (k:=26) (z:=953) (by decide +kernel)

theorem d32 : Block 32 33 := singleton (join (join s32_0 s32_1) (join s32_2 (join s32_3 s32_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s33_0 : Part 33 135168 87771040 :=
  verified (g:=2) (x:=214) (b:=0) (k:=88) (z:=2240) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s33_1 : Part 33 87771040 244983128 :=
  verified (g:=2) (x:=276) (b:=2208) (k:=32) (z:=1534) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s33_2 : Part 33 244983128 472204720 :=
  verified (g:=2) (x:=360) (b:=3709) (k:=33) (z:=1486) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s33_3 : Part 33 472204720 762191100 :=
  verified (g:=2) (x:=406) (b:=5165) (k:=30) (z:=1435) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s33_4 : Part 33 762191100 1000000001 :=
  verified (g:=2) (x:=430) (b:=6574) (k:=26) (z:=986) (by decide +kernel)

theorem d33 : Block 33 34 := singleton (join (join s33_0 s33_1) (join s33_2 (join s33_3 s33_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s34_0 : Part 34 139264 186924333 :=
  verified (g:=3) (x:=284) (b:=0) (k:=88) (z:=3223) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s34_1 : Part 34 186924333 441317289 :=
  verified (g:=3) (x:=352) (b:=3187) (k:=36) (z:=1765) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s34_2 : Part 34 441317289 788488377 :=
  verified (g:=3) (x:=406) (b:=4921) (k:=31) (z:=1698) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s34_3 : Part 34 788488377 1000000001 :=
  verified (g:=3) (x:=475) (b:=6587) (k:=32) (z:=868) (by decide +kernel)

theorem d34 : Block 34 35 := singleton (join (join s34_0 s34_1) (join s34_2 s34_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s35_0 : Part 35 143360 177730752 :=
  verified (g:=3) (x:=280) (b:=0) (k:=88) (z:=3100) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s35_1 : Part 35 177730752 503424849 :=
  verified (g:=3) (x:=403) (b:=3050) (k:=50) (z:=2167) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s35_2 : Part 35 503424849 887057877 :=
  verified (g:=3) (x:=425) (b:=5184) (k:=33) (z:=1741) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s35_3 : Part 35 887057877 1000000001 :=
  verified (g:=3) (x:=425) (b:=6900) (k:=25) (z:=453) (by decide +kernel)

theorem d35 : Block 35 36 := singleton (join (join s35_0 s35_1) (join s35_2 s35_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s36_0 : Part 36 147456 178784634 :=
  verified (g:=3) (x:=308) (b:=0) (k:=88) (z:=3068) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s36_1 : Part 36 178784634 508935378 :=
  verified (g:=3) (x:=359) (b:=3028) (k:=40) (z:=2148) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s36_2 : Part 36 508935378 888803280 :=
  verified (g:=3) (x:=420) (b:=5144) (k:=32) (z:=1696) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s36_3 : Part 36 888803280 1000000001 :=
  verified (g:=3) (x:=420) (b:=6816) (k:=24) (z:=440) (by decide +kernel)

theorem d36 : Block 36 37 := singleton (join (join s36_0 s36_1) (join s36_2 s36_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s37_0 : Part 37 151552 172184307 :=
  verified (g:=3) (x:=274) (b:=0) (k:=88) (z:=2972) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s37_1 : Part 37 172184307 495827760 :=
  verified (g:=3) (x:=355) (b:=2932) (k:=40) (z:=2111) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s37_2 : Part 37 495827760 885187905 :=
  verified (g:=3) (x:=409) (b:=5012) (k:=31) (z:=1726) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s37_3 : Part 37 885187905 1000000001 :=
  verified (g:=3) (x:=418) (b:=6714) (k:=24) (z:=448) (by decide +kernel)

theorem d37 : Block 37 38 := singleton (join (join s37_0 s37_1) (join s37_2 s37_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s38_0 : Part 38 155648 165948483 :=
  verified (g:=3) (x:=269) (b:=0) (k:=88) (z:=2881) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s38_1 : Part 38 165948483 475609917 :=
  verified (g:=3) (x:=349) (b:=2841) (k:=40) (z:=2036) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s38_2 : Part 38 475609917 879807753 :=
  verified (g:=3) (x:=407) (b:=4845) (k:=32) (z:=1788) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s38_3 : Part 38 879807753 1000000001 :=
  verified (g:=3) (x:=463) (b:=6602) (k:=31) (z:=470) (by decide +kernel)

theorem d38 : Block 38 39 := singleton (join (join s38_0 s38_1) (join s38_2 s38_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s39_0 : Part 39 159744 160092012 :=
  verified (g:=3) (x:=266) (b:=0) (k:=88) (z:=2795) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s39_1 : Part 39 160092012 472029642 :=
  verified (g:=3) (x:=347) (b:=2754) (k:=41) (z:=2045) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s39_2 : Part 39 472029642 878568120 :=
  verified (g:=3) (x:=405) (b:=4767) (k:=32) (z:=1780) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s39_3 : Part 39 878568120 1000000001 :=
  verified (g:=3) (x:=414) (b:=6522) (k:=25) (z:=463) (by decide +kernel)

theorem d39 : Block 39 40 := singleton (join (join s39_0 s39_1) (join s39_2 s39_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s40_0 : Part 40 163840 157950171 :=
  verified (g:=3) (x:=263) (b:=0) (k:=88) (z:=2743) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s40_1 : Part 40 157950171 461036796 :=
  verified (g:=3) (x:=343) (b:=2702) (k:=41) (z:=1984) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s40_2 : Part 40 461036796 782056731 :=
  verified (g:=3) (x:=434) (b:=4648) (k:=38) (z:=1455) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s40_3 : Part 40 782056731 1000000001 :=
  verified (g:=3) (x:=458) (b:=6070) (k:=33) (z:=832) (by decide +kernel)

theorem d40 : Block 40 41 := singleton (join (join s40_0 s40_1) (join s40_2 s40_3))

theorem checked : Block 31 41 :=
  (merge (merge (merge d31 d32) (merge d33 (merge d34 d35))) (merge (merge d36 d37) (merge d38 (merge d39 d40))))

end Levels.Sweep.D31
