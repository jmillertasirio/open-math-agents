import Bundle

/-! Rounded polygonal sums for 18 ≤ d < 23. -/

namespace Levels.Sweep.D18

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_0 : Part 18 73728 41393935 :=
  verified (g:=1) (x:=204) (b:=0) (k:=86) (z:=2035) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_1 : Part 18 41393935 117892654 :=
  verified (g:=1) (x:=264) (b:=2004) (k:=31) (z:=1430) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_2 : Part 18 117892654 211650601 :=
  verified (g:=1) (x:=339) (b:=3403) (k:=31) (z:=1198) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_3 : Part 18 211650601 317143552 :=
  verified (g:=1) (x:=337) (b:=4579) (k:=22) (z:=1053) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_4 : Part 18 317143552 439111647 :=
  verified (g:=1) (x:=366) (b:=5611) (k:=21) (z:=1016) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_5 : Part 18 439111647 578443906 :=
  verified (g:=1) (x:=392) (b:=6606) (k:=21) (z:=1000) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_6 : Part 18 578443906 732145477 :=
  verified (g:=1) (x:=462) (b:=7581) (k:=25) (z:=976) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_7 : Part 18 732145477 859245570 :=
  verified (g:=1) (x:=482) (b:=8532) (k:=25) (z:=738) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s18_8 : Part 18 859245570 1000000001 :=
  verified (g:=1) (x:=495) (b:=9246) (k:=24) (z:=755) (by decide +kernel)

theorem d18 : Block 18 19 := singleton (join (join (join s18_0 s18_1) (join s18_2 s18_3)) (join (join s18_4 s18_5) (join s18_6 (join s18_7 s18_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_0 : Part 19 77824 39295980 :=
  verified (g:=1) (x:=199) (b:=0) (k:=86) (z:=1935) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_1 : Part 19 39295980 137030251 :=
  verified (g:=1) (x:=270) (b:=1900) (k:=35) (z:=1713) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_2 : Part 19 137030251 259312235 :=
  verified (g:=1) (x:=353) (b:=3581) (k:=32) (z:=1389) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_3 : Part 19 259312235 371170131 :=
  verified (g:=1) (x:=346) (b:=4948) (k:=22) (z:=998) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_4 : Part 19 371170131 501289405 :=
  verified (g:=1) (x:=373) (b:=5925) (k:=21) (z:=985) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_5 : Part 19 501289405 647621205 :=
  verified (g:=1) (x:=442) (b:=6884) (k:=26) (z:=970) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_6 : Part 19 647621205 772530391 :=
  verified (g:=1) (x:=415) (b:=7834) (k:=20) (z:=744) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_7 : Part 19 772530391 898706898 :=
  verified (g:=1) (x:=478) (b:=8554) (k:=24) (z:=698) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s19_8 : Part 19 898706898 1000000001 :=
  verified (g:=1) (x:=488) (b:=9229) (k:=23) (z:=531) (by decide +kernel)

theorem d19 : Block 19 20 := singleton (join (join (join s19_0 s19_1) (join s19_2 s19_3)) (join (join s19_4 s19_5) (join s19_6 (join s19_7 s19_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_0 : Part 20 81920 56709141 :=
  verified (g:=1) (x:=215) (b:=0) (k:=86) (z:=2271) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_1 : Part 20 56709141 134176609 :=
  verified (g:=1) (x:=266) (b:=2242) (k:=29) (z:=1251) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_2 : Part 20 134176609 226782081 :=
  verified (g:=1) (x:=337) (b:=3463) (k:=30) (z:=1078) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_3 : Part 20 226782081 331606981 :=
  verified (g:=1) (x:=333) (b:=4519) (k:=22) (z:=972) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_4 : Part 20 331606981 454871061 :=
  verified (g:=1) (x:=400) (b:=5464) (k:=27) (z:=967) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_5 : Part 20 454871061 594982725 :=
  verified (g:=1) (x:=428) (b:=6405) (k:=26) (z:=950) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_6 : Part 20 594982725 748423521 :=
  verified (g:=1) (x:=407) (b:=7335) (k:=20) (z:=914) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_7 : Part 20 748423521 873964216 :=
  verified (g:=1) (x:=472) (b:=8224) (k:=25) (z:=690) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s20_8 : Part 20 873964216 1000000001 :=
  verified (g:=1) (x:=483) (b:=8890) (k:=24) (z:=646) (by decide +kernel)

theorem d20 : Block 20 21 := singleton (join (join (join s20_0 s20_1) (join s20_2 s20_3)) (join (join s20_4 s20_5) (join s20_6 (join s20_7 s20_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_0 : Part 21 86016 54079677 :=
  verified (g:=1) (x:=189) (b:=0) (k:=86) (z:=2169) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_1 : Part 21 54079677 153338350 :=
  verified (g:=1) (x:=272) (b:=2137) (k:=32) (z:=1515) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_2 : Part 21 153338350 273365626 :=
  verified (g:=1) (x:=349) (b:=3621) (k:=31) (z:=1255) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_3 : Part 21 273365626 386799100 :=
  verified (g:=1) (x:=342) (b:=4854) (k:=22) (z:=946) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_4 : Part 21 386799100 518015380 :=
  verified (g:=1) (x:=408) (b:=5774) (k:=26) (z:=938) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_5 : Part 21 518015380 664684672 :=
  verified (g:=1) (x:=390) (b:=6691) (k:=21) (z:=912) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_6 : Part 21 664684672 822012010 :=
  verified (g:=1) (x:=412) (b:=7583) (k:=20) (z:=872) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_7 : Part 21 822012010 962923126 :=
  verified (g:=1) (x:=476) (b:=8430) (k:=25) (z:=721) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s21_8 : Part 21 962923126 1000000001 :=
  verified (g:=1) (x:=477) (b:=9128) (k:=23) (z:=198) (by decide +kernel)

theorem d21 : Block 21 22 := singleton (join (join (join s21_0 s21_1) (join s21_2 s21_3)) (join (join s21_4 s21_5) (join s21_6 (join s21_7 s21_8))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s22_0 : Part 22 90112 130010956 :=
  verified (g:=2) (x:=288) (b:=0) (k:=87) (z:=3292) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s22_1 : Part 22 130010956 330062606 :=
  verified (g:=2) (x:=363) (b:=3255) (k:=37) (z:=1990) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s22_2 : Part 22 330062606 592804774 :=
  verified (g:=2) (x:=419) (b:=5214) (k:=31) (z:=1815) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s22_3 : Part 22 592804774 910064374 :=
  verified (g:=2) (x:=466) (b:=7001) (k:=28) (z:=1708) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s22_4 : Part 22 910064374 1000000001 :=
  verified (g:=2) (x:=473) (b:=8685) (k:=24) (z:=445) (by decide +kernel)

theorem d22 : Block 22 23 := singleton (join (join s22_0 s22_1) (join s22_2 (join s22_3 s22_4)))

theorem checked : Block 18 23 :=
  (merge (merge d18 d19) (merge d20 (merge d21 d22)))

end Levels.Sweep.D18
