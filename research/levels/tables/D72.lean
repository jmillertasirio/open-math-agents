import Bundle

/-! Rounded polygonal sums for 72 ≤ d < 94. -/

namespace Levels.Sweep.D72

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s72_0 : Part 72 294912 349065216 :=
  verified (g:=6) (x:=277) (b:=0) (k:=89) (z:=3072) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s72_1 : Part 72 349065216 1000000001 :=
  verified (g:=6) (x:=356) (b:=3032) (k:=40) (z:=2168) (by decide +kernel)

theorem d72 : Block 72 73 := singleton (join s72_0 s72_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s73_0 : Part 73 299008 344627736 :=
  verified (g:=6) (x:=276) (b:=0) (k:=89) (z:=3032) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s73_1 : Part 73 344627736 1000000001 :=
  verified (g:=6) (x:=395) (b:=2982) (k:=50) (z:=2183) (by decide +kernel)

theorem d73 : Block 73 74 := singleton (join s73_0 s73_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s74_0 : Part 74 303104 347841726 :=
  verified (g:=6) (x:=307) (b:=0) (k:=89) (z:=3026) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s74_1 : Part 74 347841726 1000000001 :=
  verified (g:=6) (x:=354) (b:=2986) (k:=40) (z:=2145) (by decide +kernel)

theorem d74 : Block 74 75 := singleton (join s74_0 s74_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s75_0 : Part 75 307200 343391496 :=
  verified (g:=6) (x:=275) (b:=0) (k:=89) (z:=2987) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s75_1 : Part 75 343391496 1000000001 :=
  verified (g:=6) (x:=354) (b:=2946) (k:=41) (z:=2151) (by decide +kernel)

theorem d75 : Block 75 76 := singleton (join s75_0 s75_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s76_0 : Part 76 311296 342745110 :=
  verified (g:=6) (x:=246) (b:=0) (k:=89) (z:=2965) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s76_1 : Part 76 342745110 1000000001 :=
  verified (g:=6) (x:=353) (b:=2924) (k:=41) (z:=2141) (by decide +kernel)

theorem d76 : Block 76 77 := singleton (join s76_0 s76_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s77_0 : Part 77 315392 498784356 :=
  verified (g:=6) (x:=269) (b:=0) (k:=89) (z:=3554) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s77_1 : Part 77 498784356 1000000001 :=
  verified (g:=6) (x:=352) (b:=3520) (k:=34) (z:=1513) (by decide +kernel)

theorem d77 : Block 77 78 := singleton (join s77_0 s77_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s78_0 : Part 78 319488 345394224 :=
  verified (g:=6) (x:=245) (b:=0) (k:=89) (z:=2939) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s78_1 : Part 78 345394224 1000000001 :=
  verified (g:=6) (x:=350) (b:=2898) (k:=41) (z:=2103) (by decide +kernel)

theorem d78 : Block 78 79 := singleton (join s78_0 s78_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s79_0 : Part 79 323584 344967420 :=
  verified (g:=6) (x:=272) (b:=0) (k:=89) (z:=2919) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s79_1 : Part 79 344967420 1000000001 :=
  verified (g:=6) (x:=349) (b:=2878) (k:=41) (z:=2092) (by decide +kernel)

theorem d79 : Block 79 80 := singleton (join s79_0 s79_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s80_0 : Part 80 327680 340663932 :=
  verified (g:=6) (x:=270) (b:=0) (k:=89) (z:=2883) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s80_1 : Part 80 340663932 1000000001 :=
  verified (g:=6) (x:=349) (b:=2842) (k:=41) (z:=2098) (by decide +kernel)

theorem d80 : Block 80 81 := singleton (join s80_0 s80_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s81_0 : Part 81 331776 344100960 :=
  verified (g:=6) (x:=270) (b:=0) (k:=89) (z:=2880) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s81_1 : Part 81 344100960 1000000001 :=
  verified (g:=6) (x:=347) (b:=2839) (k:=41) (z:=2071) (by decide +kernel)

theorem d81 : Block 81 82 := singleton (join s81_0 s81_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s82_0 : Part 82 335872 469240198 :=
  verified (g:=7) (x:=289) (b:=0) (k:=89) (z:=3343) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s82_1 : Part 82 469240198 1000000001 :=
  verified (g:=7) (x:=345) (b:=3308) (k:=35) (z:=1572) (by decide +kernel)

theorem d82 : Block 82 83 := singleton (join s82_0 s82_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s83_0 : Part 83 339968 468596422 :=
  verified (g:=7) (x:=288) (b:=0) (k:=89) (z:=3321) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s83_1 : Part 83 468596422 1000000001 :=
  verified (g:=7) (x:=344) (b:=3286) (k:=35) (z:=1566) (by decide +kernel)

theorem d83 : Block 83 84 := singleton (join s83_0 s83_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s84_0 : Part 84 344064 645842379 :=
  verified (g:=7) (x:=309) (b:=0) (k:=89) (z:=3876) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s84_1 : Part 84 645842379 1000000001 :=
  verified (g:=7) (x:=309) (b:=3852) (k:=24) (z:=971) (by decide +kernel)

theorem d84 : Block 84 85 := singleton (join s84_0 s84_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s85_0 : Part 85 348160 463013180 :=
  verified (g:=7) (x:=319) (b:=0) (k:=89) (z:=3263) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s85_1 : Part 85 463013180 1000000001 :=
  verified (g:=7) (x:=343) (b:=3228) (k:=35) (z:=1568) (by decide +kernel)

theorem d85 : Block 85 86 := singleton (join s85_0 s85_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s86_0 : Part 86 352256 462896098 :=
  verified (g:=7) (x:=318) (b:=0) (k:=89) (z:=3244) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s86_1 : Part 86 462896098 1000000001 :=
  verified (g:=7) (x:=342) (b:=3209) (k:=35) (z:=1559) (by decide +kernel)

theorem d86 : Block 86 87 := singleton (join s86_0 s86_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s87_0 : Part 87 356352 468156241 :=
  verified (g:=7) (x:=317) (b:=0) (k:=89) (z:=3244) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s87_1 : Part 87 468156241 1000000001 :=
  verified (g:=7) (x:=340) (b:=3209) (k:=35) (z:=1532) (by decide +kernel)

theorem d87 : Block 87 88 := singleton (join s87_0 s87_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s88_0 : Part 88 360448 462965734 :=
  verified (g:=7) (x:=285) (b:=0) (k:=89) (z:=3208) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s88_1 : Part 88 462965734 1000000001 :=
  verified (g:=7) (x:=340) (b:=3173) (k:=35) (z:=1542) (by decide +kernel)

theorem d88 : Block 88 89 := singleton (join s88_0 s88_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s89_0 : Part 89 364544 463160887 :=
  verified (g:=7) (x:=284) (b:=0) (k:=89) (z:=3191) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s89_1 : Part 89 463160887 1000000001 :=
  verified (g:=7) (x:=339) (b:=3156) (k:=35) (z:=1533) (by decide +kernel)

theorem d89 : Block 89 90 := singleton (join s89_0 s89_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s90_0 : Part 90 368640 463273867 :=
  verified (g:=7) (x:=283) (b:=0) (k:=90) (z:=3174) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s90_1 : Part 90 463273867 1000000001 :=
  verified (g:=7) (x:=338) (b:=3139) (k:=35) (z:=1525) (by decide +kernel)

theorem d90 : Block 90 91 := singleton (join s90_0 s90_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s91_0 : Part 91 372736 458036607 :=
  verified (g:=7) (x:=283) (b:=0) (k:=90) (z:=3139) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s91_1 : Part 91 458036607 1000000001 :=
  verified (g:=7) (x:=338) (b:=3104) (k:=35) (z:=1534) (by decide +kernel)

theorem d91 : Block 91 92 := singleton (join s91_0 s91_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s92_0 : Part 92 376832 458546970 :=
  verified (g:=7) (x:=282) (b:=0) (k:=90) (z:=3124) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s92_1 : Part 92 458546970 1000000001 :=
  verified (g:=7) (x:=337) (b:=3089) (k:=35) (z:=1525) (by decide +kernel)

theorem d92 : Block 92 93 := singleton (join s92_0 s92_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s93_0 : Part 93 380928 469976227 :=
  verified (g:=7) (x:=282) (b:=0) (k:=90) (z:=3146) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s93_1 : Part 93 469976227 1000000001 :=
  verified (g:=7) (x:=334) (b:=3112) (k:=34) (z:=1477) (by decide +kernel)

theorem d93 : Block 93 94 := singleton (join s93_0 s93_1)

theorem checked : Block 72 94 :=
  (merge (merge (merge (merge d72 d73) (merge d74 (merge d75 d76))) (merge (merge d77 (merge d78 d79)) (merge d80 (merge d81 d82)))) (merge (merge (merge d83 d84) (merge d85 (merge d86 d87))) (merge (merge d88 (merge d89 d90)) (merge d91 (merge d92 d93)))))

end Levels.Sweep.D72
