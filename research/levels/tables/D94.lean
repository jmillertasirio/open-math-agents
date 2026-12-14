import Bundle

/-! Rounded polygonal sums for 94 ≤ d < 121. -/

namespace Levels.Sweep.D94

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s94_0 : Part 94 385024 602710360 :=
  verified (g:=8) (x:=298) (b:=0) (k:=90) (z:=3544) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s94_1 : Part 94 602710360 1000000001 :=
  verified (g:=8) (x:=334) (b:=3513) (k:=31) (z:=1052) (by decide +kernel)

theorem d94 : Block 94 95 := singleton (join s94_0 s94_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s95_0 : Part 95 389120 603843664 :=
  verified (g:=8) (x:=297) (b:=0) (k:=90) (z:=3529) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s95_1 : Part 95 603843664 1000000001 :=
  verified (g:=8) (x:=333) (b:=3499) (k:=30) (z:=1043) (by decide +kernel)

theorem d95 : Block 95 96 := singleton (join s95_0 s95_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s96_0 : Part 96 393216 597341520 :=
  verified (g:=8) (x:=297) (b:=0) (k:=90) (z:=3492) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s96_1 : Part 96 597341520 1000000001 :=
  verified (g:=8) (x:=333) (b:=3461) (k:=31) (z:=1058) (by decide +kernel)

theorem d96 : Block 96 97 := singleton (join s96_0 s96_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s97_0 : Part 97 397312 577114512 :=
  verified (g:=8) (x:=293) (b:=0) (k:=90) (z:=3415) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s97_1 : Part 97 577114512 1000000001 :=
  verified (g:=8) (x:=369) (b:=3376) (k:=39) (z:=1120) (by decide +kernel)

theorem d97 : Block 97 98 := singleton (join s97_0 s97_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s98_0 : Part 98 401408 606393784 :=
  verified (g:=8) (x:=295) (b:=0) (k:=90) (z:=3483) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s98_1 : Part 98 606393784 1000000001 :=
  verified (g:=8) (x:=330) (b:=3453) (k:=30) (z:=1020) (by decide +kernel)

theorem d98 : Block 98 99 := singleton (join s98_0 s98_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s99_0 : Part 99 405504 600208880 :=
  verified (g:=8) (x:=295) (b:=0) (k:=90) (z:=3448) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s99_1 : Part 99 600208880 1000000001 :=
  verified (g:=8) (x:=330) (b:=3417) (k:=31) (z:=1034) (by decide +kernel)

theorem d99 : Block 99 100 := singleton (join s99_0 s99_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s100_0 : Part 100 409600 601238456 :=
  verified (g:=8) (x:=294) (b:=0) (k:=90) (z:=3434) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s100_1 : Part 100 601238456 1000000001 :=
  verified (g:=8) (x:=329) (b:=3403) (k:=31) (z:=1026) (by decide +kernel)

theorem d100 : Block 100 101 := singleton (join s100_0 s100_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s101_0 : Part 101 413696 595168304 :=
  verified (g:=8) (x:=294) (b:=0) (k:=90) (z:=3400) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s101_1 : Part 101 595168304 1000000001 :=
  verified (g:=8) (x:=329) (b:=3369) (k:=31) (z:=1039) (by decide +kernel)

theorem d101 : Block 101 102 := singleton (join s101_0 s101_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s102_0 : Part 102 417792 596359256 :=
  verified (g:=8) (x:=293) (b:=0) (k:=90) (z:=3387) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s102_1 : Part 102 596359256 1000000001 :=
  verified (g:=8) (x:=328) (b:=3356) (k:=31) (z:=1030) (by decide +kernel)

theorem d102 : Block 102 103 := singleton (join s102_0 s102_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s103_0 : Part 103 421888 597834000 :=
  verified (g:=8) (x:=292) (b:=0) (k:=90) (z:=3375) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s103_1 : Part 103 597834000 1000000001 :=
  verified (g:=8) (x:=327) (b:=3344) (k:=31) (z:=1021) (by decide +kernel)

theorem d103 : Block 103 104 := singleton (join s103_0 s103_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s104_0 : Part 104 425984 592135568 :=
  verified (g:=8) (x:=262) (b:=0) (k:=90) (z:=3343) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s104_1 : Part 104 592135568 1000000001 :=
  verified (g:=8) (x:=327) (b:=3312) (k:=31) (z:=1033) (by decide +kernel)

theorem d104 : Block 104 105 := singleton (join s104_0 s104_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s105_0 : Part 105 430080 593437640 :=
  verified (g:=8) (x:=289) (b:=0) (k:=90) (z:=3331) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s105_1 : Part 105 593437640 1000000001 :=
  verified (g:=8) (x:=326) (b:=3300) (k:=31) (z:=1024) (by decide +kernel)

theorem d105 : Block 105 106 := singleton (join s105_0 s105_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s106_0 : Part 106 434176 646656705 :=
  verified (g:=9) (x:=266) (b:=0) (k:=90) (z:=3461) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s106_1 : Part 106 646656705 1000000001 :=
  verified (g:=9) (x:=326) (b:=3431) (k:=30) (z:=873) (by decide +kernel)

theorem d106 : Block 106 107 := singleton (join s106_0 s106_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s107_0 : Part 107 438272 646998561 :=
  verified (g:=9) (x:=296) (b:=0) (k:=90) (z:=3446) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s107_1 : Part 107 646998561 1000000001 :=
  verified (g:=9) (x:=325) (b:=3416) (k:=30) (z:=869) (by decide +kernel)

theorem d107 : Block 107 108 := singleton (join s107_0 s107_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s108_0 : Part 108 442368 646884288 :=
  verified (g:=9) (x:=296) (b:=0) (k:=90) (z:=3430) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s108_1 : Part 108 646884288 1000000001 :=
  verified (g:=9) (x:=325) (b:=3400) (k:=30) (z:=865) (by decide +kernel)

theorem d108 : Block 108 109 := singleton (join s108_0 s108_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s109_0 : Part 109 446464 646688421 :=
  verified (g:=9) (x:=293) (b:=0) (k:=90) (z:=3414) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s109_1 : Part 109 646688421 1000000001 :=
  verified (g:=9) (x:=322) (b:=3384) (k:=30) (z:=862) (by decide +kernel)

theorem d109 : Block 109 110 := singleton (join s109_0 s109_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s110_0 : Part 110 450560 646792317 :=
  verified (g:=9) (x:=293) (b:=0) (k:=90) (z:=3399) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s110_1 : Part 110 646792317 1000000001 :=
  verified (g:=9) (x:=322) (b:=3369) (k:=30) (z:=858) (by decide +kernel)

theorem d110 : Block 110 111 := singleton (join s110_0 s110_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s111_0 : Part 111 454656 646819452 :=
  verified (g:=9) (x:=292) (b:=0) (k:=90) (z:=3384) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s111_1 : Part 111 646819452 1000000001 :=
  verified (g:=9) (x:=320) (b:=3355) (k:=29) (z:=853) (by decide +kernel)

theorem d111 : Block 111 112 := singleton (join s111_0 s111_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s112_0 : Part 112 458752 647154585 :=
  verified (g:=9) (x:=292) (b:=0) (k:=90) (z:=3370) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s112_1 : Part 112 647154585 1000000001 :=
  verified (g:=9) (x:=320) (b:=3340) (k:=30) (z:=850) (by decide +kernel)

theorem d112 : Block 112 113 := singleton (join s112_0 s112_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s113_0 : Part 113 462848 646646175 :=
  verified (g:=9) (x:=289) (b:=0) (k:=90) (z:=3354) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s113_1 : Part 113 646646175 1000000001 :=
  verified (g:=9) (x:=319) (b:=3325) (k:=29) (z:=846) (by decide +kernel)

theorem d113 : Block 113 114 := singleton (join s113_0 s113_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s114_0 : Part 114 466944 646834428 :=
  verified (g:=9) (x:=288) (b:=0) (k:=90) (z:=3340) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s114_1 : Part 114 646834428 1000000001 :=
  verified (g:=9) (x:=318) (b:=3311) (k:=29) (z:=842) (by decide +kernel)

theorem d114 : Block 114 115 := singleton (join s114_0 s114_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s115_0 : Part 115 471040 646951905 :=
  verified (g:=9) (x:=289) (b:=0) (k:=90) (z:=3326) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s115_1 : Part 115 646951905 1000000001 :=
  verified (g:=9) (x:=318) (b:=3296) (k:=30) (z:=839) (by decide +kernel)

theorem d115 : Block 115 116 := singleton (join s115_0 s115_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s116_0 : Part 116 475136 646999200 :=
  verified (g:=9) (x:=260) (b:=0) (k:=90) (z:=3312) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s116_1 : Part 116 646999200 1000000001 :=
  verified (g:=9) (x:=318) (b:=3282) (k:=30) (z:=836) (by decide +kernel)

theorem d116 : Block 116 117 := singleton (join s116_0 s116_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d117 : Block 117 118 :=
  grouped (d:=117)
    [0x1005005a0000011d0009]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s118_0 : Part 118 483328 646885610 :=
  verified (g:=10) (x:=288) (b:=0) (k:=90) (z:=3284) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s118_1 : Part 118 646885610 1000000001 :=
  verified (g:=10) (x:=317) (b:=3254) (k:=30) (z:=829) (by decide +kernel)

theorem d118 : Block 118 119 := singleton (join s118_0 s118_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s119_0 : Part 119 487424 647121560 :=
  verified (g:=10) (x:=287) (b:=0) (k:=90) (z:=3271) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s119_1 : Part 119 647121560 1000000001 :=
  verified (g:=10) (x:=316) (b:=3241) (k:=30) (z:=826) (by decide +kernel)

theorem d119 : Block 119 120 := singleton (join s119_0 s119_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s120_0 : Part 120 491520 647292930 :=
  verified (g:=10) (x:=287) (b:=0) (k:=90) (z:=3258) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s120_1 : Part 120 647292930 1000000001 :=
  verified (g:=10) (x:=316) (b:=3228) (k:=30) (z:=822) (by decide +kernel)

theorem d120 : Block 120 121 := singleton (join s120_0 s120_1)

theorem checked : Block 94 121 :=
  (merge (merge (merge (merge d94 (merge d95 d96)) (merge d97 (merge d98 d99))) (merge (merge d100 (merge d101 d102)) (merge (merge d103 d104) (merge d105 d106)))) (merge (merge (merge d107 (merge d108 d109)) (merge (merge d110 d111) (merge d112 d113))) (merge (merge d114 (merge d115 d116)) (merge (merge d117 d118) (merge d119 d120)))))

end Levels.Sweep.D94
