import Bundle

/-! Rounded polygonal sums for 23 ≤ d < 31. -/

namespace Levels.Sweep.D23

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_0 : Part 23 94208 125812624 :=
  verified (g:=2) (x:=281) (b:=0) (k:=87) (z:=3173) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_1 : Part 23 125812624 277953966 :=
  verified (g:=2) (x:=380) (b:=3131) (k:=42) (z:=1585) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_2 : Part 23 277953966 427713976 :=
  verified (g:=2) (x:=380) (b:=4688) (k:=28) (z:=1162) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_3 : Part 23 427713976 604744206 :=
  verified (g:=2) (x:=462) (b:=5816) (k:=34) (z:=1140) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_4 : Part 23 604744206 801508708 :=
  verified (g:=2) (x:=445) (b:=6930) (k:=26) (z:=1078) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_5 : Part 23 801508708 958462408 :=
  verified (g:=2) (x:=465) (b:=7983) (k:=25) (z:=774) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s23_6 : Part 23 958462408 1000000001 :=
  verified (g:=2) (x:=577) (b:=8722) (k:=35) (z:=223) (by decide +kernel)

theorem d23 : Block 23 24 := singleton (join (join s23_0 (join s23_1 s23_2)) (join (join s23_3 s23_4) (join s23_5 s23_6)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_0 : Part 24 98304 118058380 :=
  verified (g:=2) (x:=275) (b:=0) (k:=87) (z:=3014) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_1 : Part 24 118058380 308514528 :=
  verified (g:=2) (x:=349) (b:=2976) (k:=38) (z:=1896) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_2 : Part 24 308514528 505789516 :=
  verified (g:=2) (x:=395) (b:=4842) (k:=30) (z:=1396) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_3 : Part 24 505789516 742316554 :=
  verified (g:=2) (x:=483) (b:=6203) (k:=35) (z:=1354) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_4 : Part 24 742316554 945567586 :=
  verified (g:=2) (x:=514) (b:=7525) (k:=32) (z:=1004) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s24_5 : Part 24 945567586 1000000001 :=
  verified (g:=2) (x:=516) (b:=8500) (k:=29) (z:=272) (by decide +kernel)

theorem d24 : Block 24 25 := singleton (join (join s24_0 (join s24_1 s24_2)) (join s24_3 (join s24_4 s24_5)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s25_0 : Part 25 102400 73891350 :=
  verified (g:=2) (x:=244) (b:=0) (k:=87) (z:=2340) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s25_1 : Part 25 73891350 246898380 :=
  verified (g:=2) (x:=328) (b:=2297) (k:=43) (z:=1980) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s25_2 : Part 25 246898380 478180704 :=
  verified (g:=2) (x:=429) (b:=4237) (k:=40) (z:=1715) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s25_3 : Part 25 478180704 774339252 :=
  verified (g:=2) (x:=436) (b:=5922) (k:=30) (z:=1652) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s25_4 : Part 25 774339252 1000000001 :=
  verified (g:=2) (x:=460) (b:=7548) (k:=26) (z:=1060) (by decide +kernel)

theorem d25 : Block 25 26 := singleton (join (join s25_0 s25_1) (join s25_2 (join s25_3 s25_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s26_0 : Part 26 106496 110351592 :=
  verified (g:=2) (x:=265) (b:=0) (k:=87) (z:=2808) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s26_1 : Part 26 110351592 293866570 :=
  verified (g:=2) (x:=338) (b:=2770) (k:=38) (z:=1812) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s26_2 : Part 26 293866570 542950812 :=
  verified (g:=2) (x:=394) (b:=4550) (k:=32) (z:=1678) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s26_3 : Part 26 542950812 852969426 :=
  verified (g:=2) (x:=440) (b:=6199) (k:=29) (z:=1607) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s26_4 : Part 26 852969426 1000000001 :=
  verified (g:=2) (x:=454) (b:=7782) (k:=24) (z:=671) (by decide +kernel)

theorem d26 : Block 26 27 := singleton (join (join s26_0 s26_1) (join s26_2 (join s26_3 s26_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s27_0 : Part 27 110592 104030928 :=
  verified (g:=2) (x:=234) (b:=0) (k:=87) (z:=2679) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s27_1 : Part 27 104030928 280023030 :=
  verified (g:=2) (x:=333) (b:=2640) (k:=39) (z:=1755) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s27_2 : Part 27 280023030 521223286 :=
  verified (g:=2) (x:=388) (b:=4363) (k:=32) (z:=1633) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s27_3 : Part 27 521223286 823372056 :=
  verified (g:=2) (x:=434) (b:=5967) (k:=29) (z:=1569) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s27_4 : Part 27 823372056 1000000001 :=
  verified (g:=2) (x:=452) (b:=7511) (k:=25) (z:=795) (by decide +kernel)

theorem d27 : Block 27 28 := singleton (join (join s27_0 s27_1) (join s27_2 (join s27_3 s27_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s28_0 : Part 28 114688 100429928 :=
  verified (g:=2) (x:=230) (b:=0) (k:=87) (z:=2588) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s28_1 : Part 28 100429928 273049598 :=
  verified (g:=2) (x:=365) (b:=2539) (k:=49) (z:=1728) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s28_2 : Part 28 273049598 511502240 :=
  verified (g:=2) (x:=383) (b:=4235) (k:=32) (z:=1605) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s28_3 : Part 28 511502240 811337406 :=
  verified (g:=2) (x:=429) (b:=5811) (k:=29) (z:=1544) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s28_4 : Part 28 811337406 1000000001 :=
  verified (g:=2) (x:=448) (b:=7330) (k:=25) (z:=836) (by decide +kernel)

theorem d28 : Block 28 29 := singleton (join (join s28_0 s28_1) (join s28_2 (join s28_3 s28_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s29_0 : Part 29 118784 151225030 :=
  verified (g:=2) (x:=280) (b:=0) (k:=88) (z:=3124) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s29_1 : Part 29 151225030 341598810 :=
  verified (g:=2) (x:=308) (b:=3096) (k:=28) (z:=1599) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s29_2 : Part 29 341598810 602668866 :=
  verified (g:=2) (x:=395) (b:=4664) (k:=31) (z:=1572) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s29_3 : Part 29 602668866 912450142 :=
  verified (g:=2) (x:=437) (b:=6207) (k:=29) (z:=1466) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s29_4 : Part 29 912450142 1000000001 :=
  verified (g:=2) (x:=443) (b:=7649) (k:=24) (z:=384) (by decide +kernel)

theorem d29 : Block 29 30 := singleton (join (join s29_0 s29_1) (join s29_2 (join s29_3 s29_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s30_0 : Part 30 122880 96160084 :=
  verified (g:=2) (x:=224) (b:=0) (k:=88) (z:=2452) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s30_1 : Part 30 96160084 264326626 :=
  verified (g:=2) (x:=287) (b:=2420) (k:=32) (z:=1645) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s30_2 : Part 30 264326626 499706902 :=
  verified (g:=2) (x:=374) (b:=4033) (k:=32) (z:=1556) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s30_3 : Part 30 499706902 796714130 :=
  verified (g:=2) (x:=419) (b:=5560) (k:=29) (z:=1497) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s30_4 : Part 30 796714130 1000000001 :=
  verified (g:=2) (x:=440) (b:=7031) (k:=26) (z:=876) (by decide +kernel)

theorem d30 : Block 30 31 := singleton (join (join s30_0 s30_1) (join s30_2 (join s30_3 s30_4)))

theorem checked : Block 23 31 :=
  (merge (merge (merge d23 d24) (merge d25 d26)) (merge (merge d27 d28) (merge d29 d30)))

end Levels.Sweep.D23
