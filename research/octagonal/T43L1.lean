import First

/-! First layer at 43 by intersecting pairs of lines. -/
namespace Oct.Shift.Lattice.P43

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def moves3 (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def movesP (i : ℕ) : M := (if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨6,65,-316⟩,⟨-3,32,72⟩,⟨-5,-4,-9⟩⟩ else ⟨⟨6,65,316⟩,⟨-3,32,-72⟩,⟨-5,-4,9⟩⟩) else (if i<3 then ⟨⟨-3,94,244⟩,⟨-3,-35,72⟩,⟨-5,-1,-9⟩⟩ else (if i<4 then ⟨⟨-3,94,-244⟩,⟨-3,-35,-72⟩,⟨-5,-1,9⟩⟩ else ⟨⟨9,-34,-340⟩,⟨-2,41,-20⟩,⟨-5,-5,-7⟩⟩))) else (if i<8 then (if i<6 then ⟨⟨9,-34,340⟩,⟨-2,41,20⟩,⟨-5,-5,7⟩⟩ else (if i<7 then ⟨⟨-7,0,360⟩,⟨-2,-43,-20⟩,⟨-5,0,-7⟩⟩ else ⟨⟨-7,0,-360⟩,⟨-2,-43,20⟩,⟨-5,0,7⟩⟩)) else (if i<9 then ⟨⟨10,-117,-84⟩,⟨-1,16,-112⟩,⟨-5,-6,-1⟩⟩ else (if i<10 then ⟨⟨10,-117,84⟩,⟨-1,16,112⟩,⟨-5,-6,1⟩⟩ else ⟨⟨-9,-110,196⟩,⟨-1,-17,-112⟩,⟨-5,1,-1⟩⟩)))) else (if i<16 then (if i<13 then (if i<12 then ⟨⟨-9,-110,-196⟩,⟨-1,-17,112⟩,⟨-5,1,1⟩⟩ else ⟨⟨9,14,-356⟩,⟨-9,29,12⟩,⟨-4,-11,-9⟩⟩) else (if i<14 then ⟨⟨9,14,356⟩,⟨-9,29,-12⟩,⟨-4,-11,9⟩⟩ else (if i<15 then ⟨⟨9,-5,-356⟩,⟨-9,-38,12⟩,⟨-4,7,-9⟩⟩ else ⟨⟨9,-5,356⟩,⟨-9,-38,-12⟩,⟨-4,7,9⟩⟩))) else (if i<19 then (if i<17 then ⟨⟨17,62,-300⟩,⟨-8,29,40⟩,⟨-4,-7,-23⟩⟩ else (if i<18 then ⟨⟨17,62,300⟩,⟨-8,29,-40⟩,⟨-4,-7,23⟩⟩ else ⟨⟨-9,82,260⟩,⟨-8,-37,40⟩,⟨-4,3,-23⟩⟩)) else (if i<20 then ⟨⟨-9,82,-260⟩,⟨-8,-37,-40⟩,⟨-4,3,23⟩⟩ else (if i<21 then ⟨⟨27,-32,-256⟩,⟨-3,37,-48⟩,⟨-4,-8,-21⟩⟩ else ⟨⟨27,-32,256⟩,⟨-3,37,48⟩,⟨-4,-8,21⟩⟩))))) else (if i<33 then (if i<27 then (if i<24 then (if i<23 then ⟨⟨27,59,-256⟩,⟨-3,-40,-48⟩,⟨-4,4,-21⟩⟩ else ⟨⟨27,59,256⟩,⟨-3,-40,48⟩,⟨-4,4,21⟩⟩) else (if i<25 then ⟨⟨-27,8,280⟩,⟨0,-43,0⟩,⟨-4,-2,-27⟩⟩ else (if i<26 then ⟨⟨-27,8,-280⟩,⟨0,-43,0⟩,⟨-4,-2,27⟩⟩ else ⟨⟨16,-9,-336⟩,⟨-13,10,-28⟩,⟨-2,-15,-1⟩⟩))) else (if i<30 then (if i<28 then ⟨⟨16,-9,336⟩,⟨-13,10,28⟩,⟨-2,-15,1⟩⟩ else (if i<29 then ⟨⟨-3,-2,364⟩,⟨-13,-23,-28⟩,⟨-2,13,-1⟩⟩ else ⟨⟨-3,-2,-364⟩,⟨-13,-23,28⟩,⟨-2,13,1⟩⟩)) else (if i<31 then ⟨⟨-39,-31,160⟩,⟨-1,40,-40⟩,⟨-2,-6,-37⟩⟩ else (if i<32 then ⟨⟨-39,-31,-160⟩,⟨-1,40,40⟩,⟨-2,-6,37⟩⟩ else ⟨⟨-39,-8,160⟩,⟨-1,-41,-40⟩,⟨-2,4,-37⟩⟩)))) else (if i<38 then (if i<35 then (if i<34 then ⟨⟨-39,-8,-160⟩,⟨-1,-41,40⟩,⟨-2,4,37⟩⟩ else ⟨⟨15,-112,56⟩,⟨-14,-13,28⟩,⟨-1,-4,-41⟩⟩) else (if i<36 then ⟨⟨15,-112,-56⟩,⟨-14,-13,-28⟩,⟨-1,-4,41⟩⟩ else (if i<37 then ⟨⟨-1,-126,-84⟩,⟨-14,-1,28⟩,⟨-1,3,-41⟩⟩ else ⟨⟨-1,-126,84⟩,⟨-14,-1,-28⟩,⟨-1,3,41⟩⟩))) else (if i<41 then (if i<39 then ⟨⟨-37,35,-120⟩,⟨-5,-22,100⟩,⟨-1,-13,-23⟩⟩ else (if i<40 then ⟨⟨-37,35,120⟩,⟨-5,-22,-100⟩,⟨-1,-13,23⟩⟩ else ⟨⟨-37,-72,-120⟩,⟨-5,17,100⟩,⟨-1,12,-23⟩⟩)) else (if i<42 then ⟨⟨-37,-72,120⟩,⟨-5,17,-100⟩,⟨-1,12,23⟩⟩ else (if i<43 then ⟨⟨-43,-18,-60⟩,⟨0,-7,120⟩,⟨0,-15,-7⟩⟩ else ⟨⟨-43,-18,60⟩,⟨0,-7,-120⟩,⟨0,-15,7⟩⟩))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def inverseP (i : ℕ) : M := (if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨0,-43,-344⟩,⟨9,38,-12⟩,⟨-4,7,-9⟩⟩ else ⟨⟨0,-43,-344⟩,⟨9,38,-12⟩,⟨4,-7,9⟩⟩) else (if i<3 then ⟨⟨-9,-14,-356⟩,⟨9,-29,12⟩,⟨4,11,-9⟩⟩ else (if i<4 then ⟨⟨-9,-14,-356⟩,⟨9,-29,12⟩,⟨-4,-11,9⟩⟩ else ⟨⟨9,-34,-340⟩,⟨-2,41,-20⟩,⟨-5,-5,-7⟩⟩))) else (if i<8 then (if i<6 then ⟨⟨9,-34,-340⟩,⟨-2,41,-20⟩,⟨5,5,7⟩⟩ else (if i<7 then ⟨⟨-7,0,-360⟩,⟨-2,-43,20⟩,⟨5,0,-7⟩⟩ else ⟨⟨-7,0,-360⟩,⟨-2,-43,20⟩,⟨-5,0,7⟩⟩)) else (if i<9 then ⟨⟨16,-9,-336⟩,⟨-13,10,-28⟩,⟨-2,-15,-1⟩⟩ else (if i<10 then ⟨⟨16,-9,-336⟩,⟨-13,10,-28⟩,⟨2,15,1⟩⟩ else ⟨⟨-3,-2,-364⟩,⟨-13,-23,28⟩,⟨2,-13,-1⟩⟩)))) else (if i<16 then (if i<13 then (if i<12 then ⟨⟨-3,-2,-364⟩,⟨-13,-23,28⟩,⟨-2,13,1⟩⟩ else ⟨⟨3,-94,-244⟩,⟨3,35,-72⟩,⟨-5,-1,-9⟩⟩) else (if i<14 then ⟨⟨3,-94,-244⟩,⟨3,35,-72⟩,⟨5,1,9⟩⟩ else (if i<15 then ⟨⟨6,-59,-316⟩,⟨-3,-35,72⟩,⟨-5,-1,-9⟩⟩ else ⟨⟨6,-59,-316⟩,⟨-3,-35,72⟩,⟨5,1,9⟩⟩))) else (if i<19 then (if i<17 then ⟨⟨9,-82,-260⟩,⟨8,37,-40⟩,⟨-4,3,-23⟩⟩ else (if i<18 then ⟨⟨9,-82,-260⟩,⟨8,37,-40⟩,⟨4,-3,23⟩⟩ else ⟨⟨-17,-62,-300⟩,⟨8,-29,40⟩,⟨4,7,-23⟩⟩)) else (if i<20 then ⟨⟨-17,-62,-300⟩,⟨8,-29,40⟩,⟨-4,-7,23⟩⟩ else (if i<21 then ⟨⟨27,-32,-256⟩,⟨-3,37,-48⟩,⟨-4,-8,-21⟩⟩ else ⟨⟨27,-32,-256⟩,⟨-3,37,-48⟩,⟨4,8,21⟩⟩))))) else (if i<33 then (if i<27 then (if i<24 then (if i<23 then ⟨⟨24,5,-304⟩,⟨3,-37,48⟩,⟨-4,-8,-21⟩⟩ else ⟨⟨24,5,-304⟩,⟨3,-37,48⟩,⟨4,8,21⟩⟩) else (if i<25 then ⟨⟨-27,8,-280⟩,⟨0,-43,0⟩,⟨4,2,-27⟩⟩ else (if i<26 then ⟨⟨-27,8,-280⟩,⟨0,-43,0⟩,⟨-4,-2,27⟩⟩ else ⟨⟨10,-117,-84⟩,⟨-1,16,-112⟩,⟨-5,-6,-1⟩⟩))) else (if i<30 then (if i<28 then ⟨⟨10,-117,-84⟩,⟨-1,16,-112⟩,⟨5,6,1⟩⟩ else (if i<29 then ⟨⟨-9,-110,-196⟩,⟨-1,-17,112⟩,⟨5,-1,-1⟩⟩ else ⟨⟨-9,-110,-196⟩,⟨-1,-17,112⟩,⟨-5,1,1⟩⟩)) else (if i<31 then ⟨⟨-40,-49,-120⟩,⟨1,41,-40⟩,⟨2,-4,-37⟩⟩ else (if i<32 then ⟨⟨-40,-49,-120⟩,⟨1,41,-40⟩,⟨-2,4,37⟩⟩ else ⟨⟨-39,-8,-160⟩,⟨-1,-41,40⟩,⟨2,-4,-37⟩⟩)))) else (if i<38 then (if i<35 then (if i<34 then ⟨⟨-39,-8,-160⟩,⟨-1,-41,40⟩,⟨-2,4,37⟩⟩ else ⟨⟨15,-112,-56⟩,⟨-14,-13,-28⟩,⟨1,4,-41⟩⟩) else (if i<36 then ⟨⟨15,-112,-56⟩,⟨-14,-13,-28⟩,⟨-1,-4,41⟩⟩ else (if i<37 then ⟨⟨-1,-126,-84⟩,⟨-14,-1,28⟩,⟨-1,3,-41⟩⟩ else ⟨⟨-1,-126,-84⟩,⟨-14,-1,28⟩,⟨1,-3,41⟩⟩))) else (if i<41 then (if i<39 then ⟨⟨-42,-55,-20⟩,⟨5,-17,-100⟩,⟨-1,12,-23⟩⟩ else (if i<40 then ⟨⟨-42,-55,-20⟩,⟨5,-17,-100⟩,⟨1,-12,23⟩⟩ else ⟨⟨-37,-72,-120⟩,⟨-5,17,100⟩,⟨-1,12,-23⟩⟩)) else (if i<42 then ⟨⟨-37,-72,-120⟩,⟨-5,17,100⟩,⟨1,-12,23⟩⟩ else (if i<43 then ⟨⟨-43,-18,60⟩,⟨0,-7,-120⟩,⟨0,15,-7⟩⟩ else ⟨⟨-43,-18,60⟩,⟨0,-7,-120⟩,⟨0,-15,7⟩⟩))))))

def chart : M := ⟨⟨2,36,38⟩,⟨15,0,0⟩,⟨6,22,15⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem identity : coefficients 43 chart=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def S1 : Stage := (readStage 43 (readTable 43 122 (atBits 18 (fun _ => 0x71a2c6bdbd2e3f60b97bd71572e402087dffa68be592e90e0d8080097435c30701fcd22603a8a407d64c95264d23a836dd3b01ed24ca3e5d0367184a89d1a153e7e94232ddc6fff90245e264963a71a345a4477531ecf5cc7268a3e696040ae5b4dc3ad9509889092c495cb9b88fb8f1515ece8a0f772df623b81e2c80831a95dd9b0b1e2270dcd24279e3290e09807f5ab5129d3bbf62017f197380ea18ab457d79cb95296a7e0df6c07aa5490f9731306e694d79d2da64ac01e523c72dbbc0916899218e9b83e6d20c1cf5c87267172f24e9847cf8f265b3a5a203c10e2a4b11572e0c48ad384c16b171c2d19b390e05807e03a82c0793e5c809158991d8e9acf5c47266a344d1cb892c415cb70000c0081))) moves3 4 (fun k => (atBits 12 (fun i => (if i<2 then (if i<1 then 0x121311311112115011000121151111101111111611211511223311151211211711111211131211311111000000000000000191101111111011181000111141121000111121121211000111411101121211011111121411446111114311011033000111411101000000000101223511121711111101181000000011211161000000111000000000000000000000211000111511000000101011111211000101011111111121101111101112211000000121033011000311181111000000000131 else 0x11011131101611000000000000121121303111000111112000101111411000112121000000211011131311011211121101131311111000aa0151101000000171611121121000131000101111000151211211000101121101211011116121111311101113131101101131112000000311011111511121131121141000000121211011000000000000000112220191121111000211111411101aa0000303011000000111011111000161101000131220101000111101101311000121211101011) else (if i<3 then 0x111211121011101111211311211211131101446011111211111111211000311111000111811111121211113111911111111111111131711111111141000111101112111033111101911121000111000101101000611000211011112000000000000121311115101211111000111114121911000131000121111000000000000131000111303111211111111000151112011111033131111191111131011000411141411111411000121211171303141211121151111211111111131211011101 else 0x11811011111111311121111000011000131000411000111141311121111161121000311121000211311111011000000131141011141011111141111811311000101101131111111111000171000000211000000000141011511000011311511000000011000000000211000000000000121000011011211116161101121111511411011000121000211011151)))) (address 127 479 59435320633463000692532181 (atBits 7 (fun _ => 0x828504b80c71a3408e2600805080008a2614002020039d020402c1610187040c002021040136042942e2420c0204102120830014241053010082261020d0808508002808118102800e8c382000040b1610d93000410200083000000301007008d1a040820a0418000140800400102)) k)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r0 : Sheet := readSheet 43 movesP [2,3,4,11,12,25,30,31,34,37] (atBits 22 (fun _ => 0xb2beaa2def2e583c50c1dcd9f50c43c00000006fe8e484e1c0000089b5fa17529000000000001440c6a13b2a8aa9d91e7c000000f3a2994fe36a53f07084663c372378a995f9ef52ce881449821476f28b03a86a9000000000000e4cd72463e8c13667658d7064708c48ac000000000000000060a9e2c0e45)) (fun k => (atBits 13 (fun _ => 0x4750d580e000006d000084c00014300007c8000ffd000346c51823200052a82ee4a8a409ff80000004ed83f09320a10002839a9c0000000002510ab48498000258000000041e18c7d9137800015c13200029fafb96b37f2e06401e80c236048839a14f0000002d087c1)) (address 17 67 159285769586948362636947883 (atBits 4 (fun _ => 0x27016351041100381)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class0 : classify 43 chart 0 r0=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test0 : r0.keep.all (checkAt 43 chart 0 S1 r0) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r1 : Sheet := readSheet 43 movesP [2,3,7,9,11,12,16,22,27,30,31,32,34,35,37,39,40,41] (atBits 22 (fun _ => 0xb2beaa2def00000000000000000c43c00000006fe8e0000000000089b5f800000000000000001440c6a13b200000191e7c77d324f3a2994fe34000007084663c372378a995f9ef52ce880000021476f28b03a86a9000000000000e4cd7000000c1366000003064708c48ad9fbcc0000000000060a9e2c0e45)) (fun k => (atBits 13 (fun i => (if i<1 then 0x169679ab040002cf0c787e474a45f80011c6b3f1364a111410ed0960ae445cf7fd82bdfddb0b247bb11d40010e23c64515a369f026380012f42ca00021000000002ea93475f6fe500013c80016aad571de66975e200023ac67077dc6fa0cab0649246b9980a1f0d63f395f54b0963cd55ffe460f7acf1362d1066197f08001f2d59f615b22800000000000000006a31cf00000000002171f24000000000152e951bfccc90001e84ed351b3fcd6b0dcae2ca70800000057519a1706a72000000226ee90000116b7c60008c926dc001280 else 0x29f2cd1567efe93a650c0003de4b0a000ad28de36906c3304d8e00006180006380000aaf268000122c0007726a6c5b4c3a30a0ef8c5671141428b4f42afc1718f493b72ef2c299bc91184f7cc48ccafc1c905ca46971c0000b8de64000000a1e0000001a432b43a080016360000000dd7ca6))) (address 53 199 59435320633463000692532181 (atBits 6 (fun _ => 0xa0d30d00b38a14008230801405a34b58f3554871244d60052030000043400451c3040000041041)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class1 : classify 43 chart 1 r1=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test1L : (r1.keep.take 9).all (checkAt 43 chart 1 S1 r1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test1R : (r1.keep.drop 9).all (checkAt 43 chart 1 S1 r1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test1 : r1.keep.all (checkAt 43 chart 1 S1 r1) = true := split_all (L:=r1.keep) 9 test1L test1R

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r2 : Sheet := readSheet 43 movesP [2,3,10,11,12,13,17,20,21,23,26,29,30,31,34,36,37,38] (atBits 22 (fun _ => 0xb2beaa2def2e583c50c1dcd9f500000000000000000484e1c0000089b5fa1752900000000000000002a13b2a8aa9c0000077d324f3a29000002a53f000000000000378a995f9ef0000001449821476f28b0300000000000000000000002463e8c13667658d7064708c48ad9fbcc0000000000060a9e2c0e45)) (fun k => (atBits 13 (fun i => (if i<1 then 0xac1563cf0f23bd7bc698000e2e6a3c8d6c896d387fb61a5e0f8e924d19a298fad0003dd80012dc000435b497a319562350000f4b79b3d61eed3977563670000a0bb26c011a6926400043b400144375e640c000000765882f3380002be8fc6c0a000e2f68bdfcd181000053e400f7d60eb72da9d40d96663c40000008322feb57c77d000000239f15d7bd000055e000000000000049b0000003862c8562315b6160edce1b1ac6619ccf966152d2a2f7e9f96125fec00076a381c000ffd70880000000009db4363603788614000159e000 else 0x209251f0180000001de0000160add941cce4ad2ba719355a98b56b0c001354a76000169e2d20003395cc9999c0680000004c49bbaf7000015f318b0c097e8da8c0c0ca958ec02c295ec3daf129a24561f15c0f65ca8c8c1bb8a31082e61d400000036200002b17c33452120000a222efc000000))) (address 53 199 59435320633463000692532181 (atBits 6 (fun _ => 0x300855410101a1801c200100006f4406c000004a08e0c11030020020032031000000401082c6141)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class2 : classify 43 chart 2 r2=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test2L : (r2.keep.take 9).all (checkAt 43 chart 2 S1 r2) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test2R : (r2.keep.drop 9).all (checkAt 43 chart 2 S1 r2) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test2 : r2.keep.all (checkAt 43 chart 2 S1 r2) = true := split_all (L:=r2.keep) 9 test2L test2R

theorem layer1 {d : ℕ} (b : Bad d 43) : Cover d 43 S1.T :=
  secant_cover b identity ⟨class0,test0⟩ ⟨class1,test1⟩ ⟨class2,test2⟩

end Oct.Shift.Lattice.P43
