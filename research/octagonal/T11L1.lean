import First

/-! First layer at 11 by intersecting pairs of lines. -/
namespace Oct.Shift.Lattice.P11

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def moves3 (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def movesP (i : ℕ) : M := (if i<6 then (if i<3 then (if i<1 then ⟨⟨5,-18,60⟩,⟨-2,5,20⟩,⟨-1,-3,-1⟩⟩ else (if i<2 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨-1,-3,1⟩⟩ else ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨-1,2,-1⟩⟩)) else (if i<4 then ⟨⟨-3,-16,80⟩,⟨-2,-7,-20⟩,⟨-1,2,1⟩⟩ else (if i<5 then ⟨⟨-6,-17,68⟩,⟨-1,10,4⟩,⟨-1,-1,-7⟩⟩ else ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨-1,-1,7⟩⟩))) else (if i<9 then (if i<7 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨-1,0,-7⟩⟩ else (if i<8 then ⟨⟨7,0,72⟩,⟨-1,-11,-4⟩,⟨-1,0,7⟩⟩ else ⟨⟨-5,27,0⟩,⟨-3,-8,0⟩,⟨0,0,-11⟩⟩)) else (if i<10 then ⟨⟨-5,-32,0⟩,⟨-3,5,0⟩,⟨0,0,-11⟩⟩ else (if i<11 then ⟨⟨-11,-2,-12⟩,⟨0,-7,24⟩,⟨0,-3,-7⟩⟩ else ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,-3,7⟩⟩))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def inverseP (i : ℕ) : M := (if i<6 then (if i<3 then (if i<1 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨1,3,-1⟩⟩ else (if i<2 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨-1,-3,1⟩⟩ else ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨-1,2,-1⟩⟩)) else (if i<4 then ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨1,-2,1⟩⟩ else (if i<5 then ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨1,1,-7⟩⟩ else ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨-1,-1,7⟩⟩))) else (if i<9 then (if i<7 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨-1,0,-7⟩⟩ else (if i<8 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨1,0,7⟩⟩ else ⟨⟨-8,-27,0⟩,⟨3,-5,0⟩,⟨0,0,-11⟩⟩)) else (if i<10 then ⟨⟨-5,-32,0⟩,⟨-3,5,0⟩,⟨0,0,-11⟩⟩ else (if i<11 then ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,3,-7⟩⟩ else ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,-3,7⟩⟩))))

def chart : M := ⟨⟨2,6,2⟩,⟨10,3,0⟩,⟨7,10,4⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem identity : coefficients 11 chart=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def S1 : Stage := (readStage 11 (readTable 11 33 (atBits 12 (fun _ => 0xc6554e0ecc2350c023c6454d0ebc2250b022e10423c6354cc4252b0eac2150aed6c0092a7bf4e9213bdf4c8a325f1003021))) moves3 3 (fun k => (atBits 9 (fun _ => 0xa200005249048240009000348009200000000048000009000309200048002240000241200000241649000240009109003249000)) (address 13 47 59435320633463000692532181 (atBits 2 (fun _ => 0x55c)) k)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r0 : Sheet := readSheet 11 movesP [0,1,2,5,6,7,11] (atBits 14 (fun _ => 0x3e2036c8470000000000031b5c03c0000000000)) (fun k => (atBits 8 (fun _ => 0x600cad3002f1f0000006c00a2c2b75281390000000d7100008c980023a9e147000062)) (address 11 37 59435320633463000692532181 (atBits 1 (fun _ => 0x225)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class0 : classify 11 chart 0 r0=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test0 : r0.keep.all (checkAt 11 chart 0 S1 r0) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r1 : Sheet := readSheet 11 movesP [0,1,2,6,9] (atBits 14 (fun _ => 0x530fe200000470836800013771b5c03c0000000000)) (fun k => (atBits 9 (fun _ => 0x3a801da007d48a3506938005c5e004400000000000000)) (address 5 23 59435320633463000692532181 (atBits 1 (fun _ => 0x0)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class1 : classify 11 chart 1 r1=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test1 : r1.keep.all (checkAt 11 chart 1 S1 r1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def r2 : Sheet := readSheet 11 movesP [0,1,2,3,6] (atBits 14 (fun _ => 0x530fe2036c8470836800013771b500000000000000)) (fun k => (atBits 9 (fun _ => 0x1f0005c184ba5f3c00592b948000000000005480000000000000)) (address 5 23 59435320633463000692532181 (atBits 1 (fun _ => 0x8)) k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem class2 : classify 11 chart 2 r2=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem test2 : r2.keep.all (checkAt 11 chart 2 S1 r2) = true := by decide +kernel

theorem layer1 {d : ℕ} (b : Bad d 11) : Cover d 11 S1.T :=
  secant_cover b identity ⟨class0,test0⟩ ⟨class1,test1⟩ ⟨class2,test2⟩

end Oct.Shift.Lattice.P11
