import First

/-! First layer at 31 by intersecting pairs of lines. -/
namespace Oct.Shift.Lattice.P31

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def moves3 (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def movesP (i : ℕ) : M := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨-1,-64,192⟩,⟨-6,19,36⟩,⟨-3,-6,-13⟩⟩ else ⟨⟨-1,-64,-192⟩,⟨-6,19,-36⟩,⟨-3,-6,13⟩⟩) else (if i<3 then ⟨⟨7,-38,-228⟩,⟨-6,-25,36⟩,⟨-3,3,-13⟩⟩ else ⟨⟨7,-38,228⟩,⟨-6,-25,-36⟩,⟨-3,3,13⟩⟩)) else (if i<6 then (if i<5 then ⟨⟨15,-64,112⟩,⟨-8,-1,56⟩,⟨-2,-8,-17⟩⟩ else ⟨⟨15,-64,-112⟩,⟨-8,-1,-56⟩,⟨-2,-8,17⟩⟩) else (if i<7 then ⟨⟨-7,-72,-168⟩,⟨-8,-7,56⟩,⟨-2,6,-17⟩⟩ else ⟨⟨-7,-72,168⟩,⟨-8,-7,-56⟩,⟨-2,6,17⟩⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨-19,54,-108⟩,⟨-5,-7,76⟩,⟨-2,-9,-13⟩⟩ else ⟨⟨-19,54,108⟩,⟨-5,-7,-76⟩,⟨-2,-9,13⟩⟩) else (if i<11 then ⟨⟨24,71,32⟩,⟨-5,2,76⟩,⟨-2,7,-13⟩⟩ else ⟨⟨24,71,-32⟩,⟨-5,2,-76⟩,⟨-2,7,13⟩⟩)) else (if i<14 then (if i<13 then ⟨⟨1,-90,60⟩,⟨-10,1,20⟩,⟨-1,-3,-29⟩⟩ else ⟨⟨1,-90,-60⟩,⟨-10,1,-20⟩,⟨-1,-3,29⟩⟩) else (if i<15 then ⟨⟨9,-80,-80⟩,⟨-10,-11,20⟩,⟨-1,2,-29⟩⟩ else ⟨⟨9,-80,80⟩,⟨-10,-11,-20⟩,⟨-1,2,29⟩⟩)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then ⟨⟨18,-65,52⟩,⟨-9,-14,36⟩,⟨-1,-5,-27⟩⟩ else ⟨⟨18,-65,-52⟩,⟨-9,-14,-36⟩,⟨-1,-5,27⟩⟩) else (if i<19 then ⟨⟨-9,-88,-88⟩,⟨-9,5,36⟩,⟨-1,4,-27⟩⟩ else ⟨⟨-9,-88,88⟩,⟨-9,5,-36⟩,⟨-1,4,27⟩⟩)) else (if i<22 then (if i<21 then ⟨⟨25,-29,108⟩,⟨-7,-8,64⟩,⟨-1,-10,-13⟩⟩ else ⟨⟨25,-29,-108⟩,⟨-7,-8,-64⟩,⟨-1,-10,13⟩⟩) else (if i<23 then ⟨⟨25,54,108⟩,⟨-7,1,64⟩,⟨-1,9,-13⟩⟩ else ⟨⟨25,54,-108⟩,⟨-7,1,-64⟩,⟨-1,9,13⟩⟩))) else (if i<28 then (if i<26 then (if i<25 then ⟨⟨27,-32,40⟩,⟨-6,-17,60⟩,⟨-1,-8,-21⟩⟩ else ⟨⟨27,-32,-40⟩,⟨-6,-17,-60⟩,⟨-1,-8,21⟩⟩) else (if i<27 then ⟨⟨-21,-70,-100⟩,⟨-6,11,60⟩,⟨-1,7,-21⟩⟩ else ⟨⟨-21,-70,100⟩,⟨-6,11,-60⟩,⟨-1,7,21⟩⟩)) else (if i<30 then (if i<29 then ⟨⟨30,-11,28⟩,⟨-3,-2,84⟩,⟨-1,-11,-3⟩⟩ else ⟨⟨30,-11,-28⟩,⟨-3,-2,-84⟩,⟨-1,-11,3⟩⟩) else (if i<31 then ⟨⟨-27,-40,-112⟩,⟨-3,-1,84⟩,⟨-1,10,-3⟩⟩ else ⟨⟨-27,-40,112⟩,⟨-3,-1,-84⟩,⟨-1,10,3⟩⟩)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def inverseP (i : ℕ) : M := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨-1,-64,-192⟩,⟨-6,19,-36⟩,⟨3,6,-13⟩⟩ else ⟨⟨-1,-64,-192⟩,⟨-6,19,-36⟩,⟨-3,-6,13⟩⟩) else (if i<3 then ⟨⟨7,-38,-228⟩,⟨-6,-25,36⟩,⟨-3,3,-13⟩⟩ else ⟨⟨7,-38,-228⟩,⟨-6,-25,36⟩,⟨3,-3,13⟩⟩)) else (if i<6 then (if i<5 then ⟨⟨15,-64,-112⟩,⟨-8,-1,-56⟩,⟨2,8,-17⟩⟩ else ⟨⟨15,-64,-112⟩,⟨-8,-1,-56⟩,⟨-2,-8,17⟩⟩) else (if i<7 then ⟨⟨-7,-72,-168⟩,⟨-8,-7,56⟩,⟨-2,6,-17⟩⟩ else ⟨⟨-7,-72,-168⟩,⟨-8,-7,56⟩,⟨2,-6,17⟩⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨-25,-54,-108⟩,⟨7,-1,-64⟩,⟨-1,9,-13⟩⟩ else ⟨⟨-25,-54,-108⟩,⟨7,-1,-64⟩,⟨1,-9,13⟩⟩) else (if i<11 then ⟨⟨18,-37,-172⟩,⟨7,8,64⟩,⟨1,10,-13⟩⟩ else ⟨⟨18,-37,-172⟩,⟨7,8,64⟩,⟨-1,-10,13⟩⟩)) else (if i<14 then (if i<13 then ⟨⟨1,-90,-60⟩,⟨-10,1,-20⟩,⟨1,3,-29⟩⟩ else ⟨⟨1,-90,-60⟩,⟨-10,1,-20⟩,⟨-1,-3,29⟩⟩) else (if i<15 then ⟨⟨9,-80,-80⟩,⟨-10,-11,20⟩,⟨-1,2,-29⟩⟩ else ⟨⟨9,-80,-80⟩,⟨-10,-11,20⟩,⟨1,-2,29⟩⟩)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then ⟨⟨18,-65,-52⟩,⟨-9,-14,-36⟩,⟨1,5,-27⟩⟩ else ⟨⟨18,-65,-52⟩,⟨-9,-14,-36⟩,⟨-1,-5,27⟩⟩) else (if i<19 then ⟨⟨-9,-88,-88⟩,⟨-9,5,36⟩,⟨-1,4,-27⟩⟩ else ⟨⟨-9,-88,-88⟩,⟨-9,5,36⟩,⟨1,-4,27⟩⟩)) else (if i<22 then (if i<21 then ⟨⟨24,-47,-32⟩,⟨-5,-7,-76⟩,⟨2,9,-13⟩⟩ else ⟨⟨24,-47,-32⟩,⟨-5,-7,-76⟩,⟨-2,-9,13⟩⟩) else (if i<23 then ⟨⟨19,-54,-108⟩,⟨5,7,76⟩,⟨2,9,-13⟩⟩ else ⟨⟨19,-54,-108⟩,⟨5,7,76⟩,⟨-2,-9,13⟩⟩))) else (if i<28 then (if i<26 then (if i<25 then ⟨⟨27,-32,-40⟩,⟨-6,-17,-60⟩,⟨1,8,-21⟩⟩ else ⟨⟨27,-32,-40⟩,⟨-6,-17,-60⟩,⟨-1,-8,21⟩⟩) else (if i<27 then ⟨⟨-21,-70,-100⟩,⟨-6,11,60⟩,⟨-1,7,-21⟩⟩ else ⟨⟨-21,-70,-100⟩,⟨-6,11,60⟩,⟨1,-7,21⟩⟩)) else (if i<30 then (if i<29 then ⟨⟨30,-11,-28⟩,⟨-3,-2,-84⟩,⟨1,11,-3⟩⟩ else ⟨⟨30,-11,-28⟩,⟨-3,-2,-84⟩,⟨-1,-11,3⟩⟩) else (if i<31 then ⟨⟨-27,-40,-112⟩,⟨-3,-1,84⟩,⟨-1,10,-3⟩⟩ else ⟨⟨-27,-40,-112⟩,⟨-3,-1,84⟩,⟨1,-10,3⟩⟩)))))

def chart : M := ⟨⟨2,4,19⟩,⟨30,26,0⟩,⟨17,3,9⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem identity : coefficients 31 chart=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def S1 : Stage := (readStage 31 (readTable 31 99 (atBits 17 (fun _ => 0x4ebf02ba258a97559a1561eb32deb647f09e56e16ca62781ab60a8a67028d2b9253f4ac0211b4fd977388ae815036c6ad36d2d33c5d2d914a9b22b40346636084ff143f1bdf1d691ea94c1bfb5719e3036eab242ab9e6ddea76deb547f050ece70e10b64313ba69a46a1d20761f4039c415d8281b5359797fb1fa72cf164b63a2e10351353af8db01142a1ec6d6b732afad2395296f6513d383aac50aad39291b1237ad11fbf0b63313b457b0acf206307387a06d280da26e2a5a986d099e2a96c6615da83c8051d1bbc22e180181691aa94a))) moves3 4 (fun k => (atBits 12 (fun i => (if i<1 then 0x101111111011211011711211101511000111101121111114121000000151115000000111000000000211211000000000011000121101000181111000000303181311000211101000121011000223000111000011112000000111131440000011611000113111811111000000000000111111101000161111101101110311101311111011141000011440112112011011112000112110121000112000000171211000191000011000131121121141011101141000131110000111116161000 else (if i<2 then 0x222011000252114000131111000000223511000113121181000151000110211111112211000811111161111110101111101121000411110111151111011111112191171202111411113000311111511111121000101811211101211115000011211000131000111000000111000000000112141000111011000990022000000000111101112111411911112011220000111000033211111110000101161113311333101121000911111110011611112111110131110611211113101112131111 else 0x211111101000000000211110121000101116101000411111711000111111113121111171111711011011522311112000121000311121000990000440000611112000000121000000211011111)))) (address 83 307 59435320633463000692532181 (atBits 6 (fun _ => 0x108408100d00014001580506024644004000124004da424c008004da140c00861420c60c104d0c2280001041081000005300041100181083140001004000)) k)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r0 : Sheet := readSheet 31 movesP [0,1,3,6,10,12,14,17,21,24,30,31] (atBits 20 (fun _ => 0x28f504d3f49ad2b2cf788ce1f000007712f9d57c00000c73de5dd9253a990000013853199e500000cc7ba00000cb7f5000001c4ca1203b3b884000005b67dc78b1000009998e0000000000)) (fun k => (atBits 12 (fun _ => 0x157000000000000e7b0921eb00000014d785d8e000000000e5b2c123e034be304ecfcbe47141053040000bee6400012d0eb336cdf2d21d50c52ca0e12020c52812a50000000f414535d0a40001b72633113503792c5c72338d65e850007ac000013d6616600005e801cff000000c8d9f4000000000145731cec000c171a7c1088c0000000000000000001ba00022d000180)) (address 29 97 59435320633463000692532181 (atBits 3 (fun _ => 0x123ae5b1a2045c11080601)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class0 : classify 31 chart 0 r0=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test0 : r0.keep.all (checkAt 31 chart 0 S1 r0) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r1 : Sheet := readSheet 31 movesP [6,7,8,10,14,16,17,18,21,23,24,25,30,31] (atBits 20 (fun _ => 0x28f504d3f49ad2b2cf780000000000000009d57c00000c73de5dd92000000000000000199e500000cc7baa06e2cb7f5000001c4ca0000000000000005b67dc78b1382439998e70020e06c1)) (fun k => (atBits 12 (fun _ => 0x33600010fbe4a07e1d60500049e41f3e54ee0009f4bab000000000659000c6a69d00000000052b000e6600072fbf53cf000caa5095595dcea500000000079b6610000000000006c351800000000000010e54a0000002f90005e344e7cb0003963b7000000675c360007565c9333cdfc5e00000020600065fb2e9c34164b17b4b335a45565806da4655966df1b836ed98618dd7465ba82077694c642926e6435aa8c7e1f7d536c5d2717afc5ac5ac000b7a47f4332f7d238410006e63a66f1)) (address 37 127 59435320633463000692532181 (atBits 6 (fun _ => 0x20c14d78613910010830c00000000000004c00014080800400c00c3)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class1 : classify 31 chart 1 r1=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test1 : r1.keep.all (checkAt 31 chart 1 S1 r1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r2 : Sheet := readSheet 31 movesP [2,6,10,13,14,15,17,19,20,21,24,26,30,31] (atBits 20 (fun _ => 0x28f504d3f49ad2b000008ce1f000007712f9d57c00000000000000053a990000013853000000000000000a06e2cb7f5000001c4ca1203b3b884000005b67dc78b1382430000070020e06c1)) (fun k => (atBits 12 (fun _ => 0x56d000652000babdf5e878ae9fe90cba2b3da13372c88d2fb560000000005c20000005bbbd3b340008bfb6c104350c88000000958000000e8f36f0008545c00006e2adc000000000000b1fb87000000000000a6e000858000000000aec7d37f40009c30002f9000b9335d00082e5cbc10a350ff6dac21a1d000448cac9300000009c13c7000a5e4d0b3b9417cb1e8cffba8da9a0f5ed0006619955e48e4aa688a86bc014655467d58d1abe81c278981bdf445e1db149d32041fc2f7e23)) (address 37 127 59435320633463000692532181 (atBits 5 (fun _ => 0x111944d68068029600000012c15318e0084030040000800)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class2 : classify 31 chart 2 r2=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test2 : r2.keep.all (checkAt 31 chart 2 S1 r2) = true := by decide +kernel

theorem layer1 {d : ℕ} (b : Bad d 31) : Cover d 31 S1.T :=
  secant_cover b identity ⟨class0,test0⟩ ⟨class1,test1⟩ ⟨class2,test2⟩

end Oct.Shift.Lattice.P31
