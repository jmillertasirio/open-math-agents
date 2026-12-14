import Bundle

/-! Rounded polygonal sums for 152 ≤ d < 189. -/

namespace Levels.Sweep.D152

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s152_0 : Part 152 622592 648242964 :=
  verified (g:=12) (x:=269) (b:=0) (k:=90) (z:=2902) (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem s152_1 : Part 152 648242964 1000000001 :=
  verified (g:=12) (x:=330) (b:=2865) (k:=37) (z:=740) (by decide +kernel)

theorem d152 : Block 152 153 := singleton (join s152_0 s152_1)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d153 : Block 153 154 :=
  grouped (d:=153)
    [0xe09005a0000012b000c]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d154 : Block 154 155 :=
  grouped (d:=154)
    [0xdfe005a00000128000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d155 : Block 155 156 :=
  grouped (d:=155)
    [0xdf2005a00000128000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d156 : Block 156 157 :=
  grouped (d:=156)
    [0xde7005a00000127000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d157 : Block 157 158 :=
  grouped (d:=157)
    [0xddc005a00000127000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d158 : Block 158 159 :=
  grouped (d:=158)
    [0xdd1005a00000127000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d159 : Block 159 160 :=
  grouped (d:=159)
    [0xdc6005a00000126000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d160 : Block 160 161 :=
  grouped (d:=160)
    [0xdbb005a00000126000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d161 : Block 161 162 :=
  grouped (d:=161)
    [0xdb0005a00000126000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d162 : Block 162 163 :=
  grouped (d:=162)
    [0xda5005a00000125000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d163 : Block 163 164 :=
  grouped (d:=163)
    [0xd9b005a00000129000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d164 : Block 164 165 :=
  grouped (d:=164)
    [0xd90005a00000125000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d165 : Block 165 166 :=
  grouped (d:=165)
    [0xd86005a00000124000d]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d166 : Block 166 167 :=
  grouped (d:=166)
    [0xd7b005a00000124000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d167 : Block 167 168 :=
  grouped (d:=167)
    [0xd71005a00000124000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d168 : Block 168 169 :=
  grouped (d:=168)
    [0xd67005a00000121000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d169 : Block 169 170 :=
  grouped (d:=169)
    [0xd5d005a00000121000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d170 : Block 170 171 :=
  grouped (d:=170)
    [0xd53005a00000121000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d171 : Block 171 172 :=
  grouped (d:=171)
    [0xd49005a00000120000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d172 : Block 172 173 :=
  grouped (d:=172)
    [0xd3f005a00000120000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d173 : Block 173 174 :=
  grouped (d:=173)
    [0xd36005a00000120000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d174 : Block 174 175 :=
  grouped (d:=174)
    [0xd2c005a00000120000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d175 : Block 175 176 :=
  grouped (d:=175)
    [0xd22005a0000013f000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d176 : Block 176 177 :=
  grouped (d:=176)
    [0xd19005a0000011f000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d177 : Block 177 178 :=
  grouped (d:=177)
    [0xd10005a0000011f000e]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d178 : Block 178 179 :=
  grouped (d:=178)
    [0xd06005a0000011d000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d179 : Block 179 180 :=
  grouped (d:=179)
    [0xcfd005a0000011d000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d180 : Block 180 181 :=
  grouped (d:=180)
    [0xcf4005a0000011d000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d181 : Block 181 182 :=
  grouped (d:=181)
    [0xceb005a0000011d000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d182 : Block 182 183 :=
  grouped (d:=182)
    [0xce2005a0000011c000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d183 : Block 183 184 :=
  grouped (d:=183)
    [0xcd9005a0000011c000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d184 : Block 184 185 :=
  grouped (d:=184)
    [0xcd0005a0000011c000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d185 : Block 185 186 :=
  grouped (d:=185)
    [0xcc7005a0000011b000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d186 : Block 186 187 :=
  grouped (d:=186)
    [0xcbf005a0000013b000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d187 : Block 187 188 :=
  grouped (d:=187)
    [0xcb6005a0000011b000f]
    (by decide +kernel)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 65536 in
theorem d188 : Block 188 189 :=
  grouped (d:=188)
    [0xcad005a0000013b000f]
    (by decide +kernel)

theorem checked : Block 152 189 :=
  (merge (merge (merge (merge (merge d152 d153) (merge d154 d155)) (merge (merge d156 d157) (merge d158 (merge d159 d160)))) (merge (merge (merge d161 d162) (merge d163 d164)) (merge (merge d165 d166) (merge d167 (merge d168 d169))))) (merge (merge (merge (merge d170 d171) (merge d172 d173)) (merge (merge d174 d175) (merge d176 (merge d177 d178)))) (merge (merge (merge d179 d180) (merge d181 (merge d182 d183))) (merge (merge d184 d185) (merge d186 (merge d187 d188))))))

end Levels.Sweep.D152
