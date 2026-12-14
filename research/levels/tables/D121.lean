import Bundle

/-! Rounded polygonal sums for 121 ≤ d < 152. -/

namespace Levels.Sweep.D121

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s121_0 : Part 121 495616 647001210 :=
  verified (g:=10) (x:=286) (b:=0) (k:=90) (z:=3244) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s121_1 : Part 121 647001210 1000000001 :=
  verified (g:=10) (x:=315) (b:=3214) (k:=30) (z:=819) (by decide +kernel)

theorem d121 : Block 121 122 := singleton (join s121_0 s121_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s122_0 : Part 122 499712 647043300 :=
  verified (g:=10) (x:=286) (b:=0) (k:=90) (z:=3231) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s122_1 : Part 122 647043300 1000000001 :=
  verified (g:=10) (x:=315) (b:=3201) (k:=30) (z:=816) (by decide +kernel)

theorem d122 : Block 122 123 := singleton (join s122_0 s122_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s123_0 : Part 123 503808 595408220 :=
  verified (g:=10) (x:=310) (b:=0) (k:=90) (z:=3087) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s123_1 : Part 123 595408220 1000000001 :=
  verified (g:=10) (x:=349) (b:=3048) (k:=39) (z:=953) (by decide +kernel)

theorem d123 : Block 123 124 := singleton (join s123_0 s123_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s124_0 : Part 124 507904 647342700 :=
  verified (g:=10) (x:=286) (b:=0) (k:=90) (z:=3206) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s124_1 : Part 124 647342700 1000000001 :=
  verified (g:=10) (x:=314) (b:=3176) (k:=30) (z:=809) (by decide +kernel)

theorem d124 : Block 124 125 := singleton (join s124_0 s124_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s125_0 : Part 125 512000 647198750 :=
  verified (g:=10) (x:=284) (b:=0) (k:=90) (z:=3193) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s125_1 : Part 125 647198750 1000000001 :=
  verified (g:=10) (x:=312) (b:=3163) (k:=30) (z:=806) (by decide +kernel)

theorem d125 : Block 125 126 := singleton (join s125_0 s125_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s126_0 : Part 126 516096 647400310 :=
  verified (g:=10) (x:=284) (b:=0) (k:=90) (z:=3181) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s126_1 : Part 126 647400310 1000000001 :=
  verified (g:=10) (x:=312) (b:=3151) (k:=30) (z:=803) (by decide +kernel)

theorem d126 : Block 126 127 := singleton (join s126_0 s126_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s127_0 : Part 127 520192 647135280 :=
  verified (g:=10) (x:=309) (b:=0) (k:=90) (z:=3168) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s127_1 : Part 127 647135280 1000000001 :=
  verified (g:=10) (x:=309) (b:=3139) (k:=29) (z:=799) (by decide +kernel)

theorem d127 : Block 127 128 := singleton (join s127_0 s127_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s128_0 : Part 128 524288 647219860 :=
  verified (g:=10) (x:=282) (b:=0) (k:=90) (z:=3156) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s128_1 : Part 128 647219860 1000000001 :=
  verified (g:=10) (x:=309) (b:=3127) (k:=29) (z:=796) (by decide +kernel)

theorem d128 : Block 128 129 := singleton (join s128_0 s128_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s129_0 : Part 129 528384 647247420 :=
  verified (g:=10) (x:=253) (b:=0) (k:=90) (z:=3144) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s129_1 : Part 129 647247420 1000000001 :=
  verified (g:=10) (x:=309) (b:=3114) (k:=30) (z:=794) (by decide +kernel)

theorem d129 : Block 129 130 := singleton (join s129_0 s129_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d130 : Block 130 131 :=
  grouped (d:=130)
    [0xf35005a00000134000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d131 : Block 131 132 :=
  grouped (d:=131)
    [0xf27005a00000134000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d132 : Block 132 133 :=
  grouped (d:=132)
    [0xf18005a00000133000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d133 : Block 133 134 :=
  grouped (d:=133)
    [0xf0a005a00000133000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d134 : Block 134 135 :=
  grouped (d:=134)
    [0xefc005a00000132000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d135 : Block 135 136 :=
  grouped (d:=135)
    [0xeee005a00000132000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d136 : Block 136 137 :=
  grouped (d:=136)
    [0xee0005a00000135000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d137 : Block 137 138 :=
  grouped (d:=137)
    [0xed2005a00000131000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d138 : Block 138 139 :=
  grouped (d:=138)
    [0xec5005a00000131000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d139 : Block 139 140 :=
  grouped (d:=139)
    [0xeb7005a00000130000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d140 : Block 140 141 :=
  grouped (d:=140)
    [0xeaa005a00000133000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d141 : Block 141 142 :=
  grouped (d:=141)
    [0xe9d005a00000130000b]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d142 : Block 142 143 :=
  grouped (d:=142)
    [0xe90005a0000012f000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d143 : Block 143 144 :=
  grouped (d:=143)
    [0xe83005a00000110000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d144 : Block 144 145 :=
  grouped (d:=144)
    [0xe76005a0000012f000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d145 : Block 145 146 :=
  grouped (d:=145)
    [0xe6a005a0000012c000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d146 : Block 146 147 :=
  grouped (d:=146)
    [0xe5d005a0000012c000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d147 : Block 147 148 :=
  grouped (d:=147)
    [0xe51005a0000012b000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d148 : Block 148 149 :=
  grouped (d:=148)
    [0xe44005a0000012b000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s149_0 : Part 149 610304 647941668 :=
  verified (g:=12) (x:=272) (b:=0) (k:=90) (z:=2930) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s149_1 : Part 149 647941668 1000000001 :=
  verified (g:=12) (x:=333) (b:=2893) (k:=37) (z:=747) (by decide +kernel)

theorem d149 : Block 149 150 := singleton (join s149_0 s149_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d150 : Block 150 151 :=
  grouped (d:=150)
    [0xe2c005a00000129000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d151 : Block 151 152 :=
  grouped (d:=151)
    [0xe21005a0000012c000c]
    (by decide +kernel)

theorem checked : Block 121 152 :=
  (merge (merge (merge (merge d121 (merge d122 d123)) (merge (merge d124 d125) (merge d126 d127))) (merge (merge (merge d128 d129) (merge d130 d131)) (merge (merge d132 d133) (merge d134 d135)))) (merge (merge (merge (merge d136 d137) (merge d138 d139)) (merge (merge d140 d141) (merge d142 d143))) (merge (merge (merge d144 d145) (merge d146 d147)) (merge (merge d148 d149) (merge d150 d151)))))

end Levels.Sweep.D121
