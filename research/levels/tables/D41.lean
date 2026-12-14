import Bundle

/-! Rounded polygonal sums for 41 ≤ d < 54. -/

namespace Levels.Sweep.D41

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s41_0 : Part 41 167936 155983947 :=
  verified (g:=3) (x:=260) (b:=0) (k:=88) (z:=2694) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s41_1 : Part 41 155983947 391185801 :=
  verified (g:=3) (x:=326) (b:=2656) (k:=38) (z:=1610) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s41_2 : Part 41 391185801 720649455 :=
  verified (g:=3) (x:=379) (b:=4234) (k:=32) (z:=1556) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s41_3 : Part 41 720649455 1000000001 :=
  verified (g:=3) (x:=454) (b:=5756) (k:=34) (z:=1065) (by decide +kernel)

theorem d41 : Block 41 42 := singleton (join (join s41_0 s41_1) (join s41_2 s41_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s42_0 : Part 42 172032 99392628 :=
  verified (g:=3) (x:=232) (b:=0) (k:=88) (z:=2126) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s42_1 : Part 42 99392628 297855522 :=
  verified (g:=3) (x:=304) (b:=2084) (k:=42) (z:=1596) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s42_2 : Part 42 297855522 595457337 :=
  verified (g:=3) (x:=360) (b:=3646) (k:=34) (z:=1557) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s42_3 : Part 42 595457337 910867815 :=
  verified (g:=3) (x:=445) (b:=5167) (k:=36) (z:=1268) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s42_4 : Part 42 910867815 1000000001 :=
  verified (g:=3) (x:=452) (b:=6405) (k:=30) (z:=338) (by decide +kernel)

theorem d42 : Block 42 43 := singleton (join (join s42_0 s42_1) (join s42_2 (join s42_3 s42_4)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s43_0 : Part 43 176128 149017869 :=
  verified (g:=3) (x:=229) (b:=0) (k:=88) (z:=2574) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s43_1 : Part 43 149017869 452294355 :=
  verified (g:=3) (x:=336) (b:=2532) (k:=42) (z:=1952) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s43_2 : Part 43 452294355 873436656 :=
  verified (g:=3) (x:=395) (b:=4451) (k:=33) (z:=1780) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s43_3 : Part 43 873436656 1000000001 :=
  verified (g:=3) (x:=404) (b:=6206) (k:=25) (z:=462) (by decide +kernel)

theorem d43 : Block 43 44 := singleton (join (join s43_0 s43_1) (join s43_2 s43_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s44_0 : Part 44 180224 142662063 :=
  verified (g:=3) (x:=252) (b:=0) (k:=88) (z:=2491) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s44_1 : Part 44 142662063 438529773 :=
  verified (g:=3) (x:=332) (b:=2448) (k:=43) (z:=1919) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s44_2 : Part 44 438529773 869499345 :=
  verified (g:=3) (x:=394) (b:=4333) (k:=34) (z:=1816) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s44_3 : Part 44 869499345 1000000001 :=
  verified (g:=3) (x:=403) (b:=6124) (k:=25) (z:=471) (by decide +kernel)

theorem d44 : Block 44 45 := singleton (join (join s44_0 s44_1) (join s44_2 s44_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s45_0 : Part 45 184320 142735827 :=
  verified (g:=3) (x:=249) (b:=0) (k:=89) (z:=2465) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s45_1 : Part 45 142735827 441723498 :=
  verified (g:=3) (x:=329) (b:=2423) (k:=42) (z:=1913) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s45_2 : Part 45 441723498 870288873 :=
  verified (g:=3) (x:=389) (b:=4303) (k:=33) (z:=1783) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s45_3 : Part 45 870288873 1000000001 :=
  verified (g:=3) (x:=399) (b:=6061) (k:=25) (z:=463) (by decide +kernel)

theorem d45 : Block 45 46 := singleton (join (join s45_0 s45_1) (join s45_2 s45_3))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s46_0 : Part 46 188416 238672644 :=
  verified (g:=4) (x:=283) (b:=0) (k:=89) (z:=3154) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s46_1 : Part 46 238672644 748484948 :=
  verified (g:=4) (x:=374) (b:=3111) (k:=43) (z:=2474) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s46_2 : Part 46 748484948 1000000001 :=
  verified (g:=4) (x:=398) (b:=5558) (k:=27) (z:=898) (by decide +kernel)

theorem d46 : Block 46 47 := singleton (join s46_0 (join s46_1 s46_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s47_0 : Part 47 192512 239031300 :=
  verified (g:=4) (x:=279) (b:=0) (k:=89) (z:=3124) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s47_1 : Part 47 239031300 627169292 :=
  verified (g:=4) (x:=395) (b:=3076) (k:=48) (z:=1984) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s47_2 : Part 47 627169292 1000000001 :=
  verified (g:=4) (x:=439) (b:=5024) (k:=36) (z:=1366) (by decide +kernel)

theorem d47 : Block 47 48 := singleton (join s47_0 (join s47_1 s47_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s48_0 : Part 48 196608 229146928 :=
  verified (g:=4) (x:=248) (b:=0) (k:=89) (z:=3028) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s48_1 : Part 48 229146928 730491156 :=
  verified (g:=4) (x:=369) (b:=2985) (k:=43) (z:=2421) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s48_2 : Part 48 730491156 1000000001 :=
  verified (g:=4) (x:=394) (b:=5379) (k:=27) (z:=947) (by decide +kernel)

theorem d48 : Block 48 49 := singleton (join s48_0 (join s48_1 s48_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s49_0 : Part 49 200704 227137608 :=
  verified (g:=4) (x:=274) (b:=0) (k:=89) (z:=2985) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s49_1 : Part 49 227137608 604413316 :=
  verified (g:=4) (x:=349) (b:=2946) (k:=39) (z:=1923) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s49_2 : Part 49 604413316 1000000001 :=
  verified (g:=4) (x:=436) (b:=4832) (k:=37) (z:=1431) (by decide +kernel)

theorem d49 : Block 49 50 := singleton (join s49_0 (join s49_1 s49_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s50_0 : Part 50 204800 225271936 :=
  verified (g:=4) (x:=273) (b:=0) (k:=89) (z:=2944) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s50_1 : Part 50 225271936 726629420 :=
  verified (g:=4) (x:=363) (b:=2901) (k:=43) (z:=2386) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s50_2 : Part 50 726629420 1000000001 :=
  verified (g:=4) (x:=389) (b:=5260) (k:=27) (z:=943) (by decide +kernel)

theorem d50 : Block 50 51 := singleton (join s50_0 (join s50_1 s50_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s51_0 : Part 51 208896 216232048 :=
  verified (g:=4) (x:=269) (b:=0) (k:=89) (z:=2857) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s51_1 : Part 51 216232048 707362300 :=
  verified (g:=4) (x:=360) (b:=2813) (k:=44) (z:=2354) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s51_2 : Part 51 707362300 1000000001 :=
  verified (g:=4) (x:=388) (b:=5139) (k:=28) (z:=1005) (by decide +kernel)

theorem d51 : Block 51 52 := singleton (join s51_0 (join s51_1 s51_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s52_0 : Part 52 212992 157798680 :=
  verified (g:=4) (x:=248) (b:=0) (k:=89) (z:=2418) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s52_1 : Part 52 157798680 601139256 :=
  verified (g:=4) (x:=344) (b:=2371) (k:=47) (z:=2348) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s52_2 : Part 52 601139256 1000000001 :=
  verified (g:=4) (x:=386) (b:=4689) (k:=30) (z:=1398) (by decide +kernel)

theorem d52 : Block 52 53 := singleton (join s52_0 (join s52_1 s52_2))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s53_0 : Part 53 217088 213069264 :=
  verified (g:=4) (x:=264) (b:=0) (k:=89) (z:=2784) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s53_1 : Part 53 213069264 582031104 :=
  verified (g:=4) (x:=339) (b:=2744) (k:=40) (z:=1857) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s53_2 : Part 53 582031104 1000000001 :=
  verified (g:=4) (x:=427) (b:=4563) (k:=38) (z:=1468) (by decide +kernel)

theorem d53 : Block 53 54 := singleton (join s53_0 (join s53_1 s53_2))

theorem checked : Block 41 54 :=
  (merge (merge (merge d41 (merge d42 d43)) (merge d44 (merge d45 d46))) (merge (merge d47 (merge d48 d49)) (merge (merge d50 d51) (merge d52 d53))))

end Levels.Sweep.D41
