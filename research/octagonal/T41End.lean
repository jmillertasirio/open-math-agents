import T41L2

/-! The forced lines at 41. -/
namespace Oct.Shift.Lattice.P41

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def locks : Locks := ⟨(fun i => (if i<25 then (if i<12 then (if i<6 then (if i<3 then (if i<1 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,⟨⟨moves3 2,1121⟩,0,1⟩,⟨⟨moves3 3,1121⟩,0,1⟩,-2⟩ else (if i<2 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,⟨⟨moves3 2,911⟩,15,1⟩,⟨⟨moves3 3,911⟩,15,1⟩,-8⟩ else ⟨⟨40,-9,0⟩,⟨-2,-9,0⟩,⟨⟨moves3 2,330⟩,11,1⟩,⟨⟨moves3 3,330⟩,11,1⟩,-44⟩)) else (if i<4 then ⟨⟨301,21,6⟩,⟨1,-14,-1⟩,⟨⟨moves3 2,223⟩,6,1⟩,⟨⟨moves3 3,748⟩,47,1⟩,-686⟩ else (if i<5 then ⟨⟨301,21,-6⟩,⟨1,-14,1⟩,⟨⟨moves3 2,748⟩,47,1⟩,⟨⟨moves3 3,223⟩,6,1⟩,-686⟩ else ⟨⟨307,9,9⟩,⟨1,-34,0⟩,⟨⟨moves3 2,758⟩,4,1⟩,⟨⟨moves3 3,221⟩,9,1⟩,-650⟩))) else (if i<9 then (if i<7 then ⟨⟨307,9,-9⟩,⟨1,-34,0⟩,⟨⟨moves3 2,221⟩,9,1⟩,⟨⟨moves3 3,758⟩,4,1⟩,-650⟩ else (if i<8 then ⟨⟨263,-78,0⟩,⟨35,118,0⟩,⟨⟨moves3 2,1461⟩,40,1⟩,⟨⟨moves3 3,1461⟩,40,1⟩,-214⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,⟨⟨moves3 2,1401⟩,35,1⟩,⟨⟨moves3 3,1401⟩,35,1⟩,-16⟩)) else (if i<10 then ⟨⟨325,-27,0⟩,⟨1,12,0⟩,⟨⟨moves3 2,453⟩,5,1⟩,⟨⟨moves3 3,453⟩,5,1⟩,-542⟩ else (if i<11 then ⟨⟨34,3,-3⟩,⟨1,-11,0⟩,⟨⟨moves3 2,1205⟩,2,1⟩,⟨⟨moves3 3,1086⟩,39,1⟩,-80⟩ else ⟨⟨34,3,3⟩,⟨1,-11,0⟩,⟨⟨moves3 2,1086⟩,39,1⟩,⟨⟨moves3 3,1205⟩,2,1⟩,-80⟩)))) else (if i<18 then (if i<15 then (if i<13 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,⟨⟨moves3 2,204⟩,1,1⟩,⟨⟨moves3 3,1041⟩,45,1⟩,-44⟩ else (if i<14 then ⟨⟨160,30,3⟩,⟨1,-5,-3⟩,⟨⟨moves3 2,255⟩,46,1⟩,⟨⟨moves3 3,317⟩,18,1⟩,-440⟩ else ⟨⟨160,30,-3⟩,⟨1,-5,3⟩,⟨⟨moves3 2,317⟩,18,1⟩,⟨⟨moves3 3,255⟩,46,1⟩,-440⟩)) else (if i<16 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,⟨⟨moves3 2,1041⟩,45,1⟩,⟨⟨moves3 3,204⟩,1,1⟩,-44⟩ else (if i<17 then ⟨⟨8,-15,0⟩,⟨2,1,0⟩,⟨⟨moves3 2,559⟩,44,1⟩,⟨⟨moves3 3,559⟩,44,1⟩,44⟩ else ⟨⟨184,-18,9⟩,⟨16,164,1⟩,⟨⟨moves3 2,1037⟩,13,1⟩,⟨⟨moves3 3,1121⟩,17,1⟩,-296⟩))) else (if i<21 then (if i<19 then ⟨⟨184,-18,-9⟩,⟨16,164,-1⟩,⟨⟨moves3 2,1121⟩,17,1⟩,⟨⟨moves3 3,1037⟩,13,1⟩,-296⟩ else (if i<20 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,1121⟩,37,0⟩,⟨⟨moves3 2,1121⟩,37,1⟩,-7⟩ else ⟨⟨40,-10,-23⟩,⟨0,-7,3⟩,⟨⟨moves3 0,1121⟩,36,0⟩,⟨⟨moves3 2,1331⟩,43,1⟩,-53⟩)) else (if i<23 then (if i<22 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,1121⟩,35,0⟩,⟨⟨moves3 2,561⟩,8,1⟩,-2⟩ else ⟨⟨109,20,-35⟩,⟨9,-49,0⟩,⟨⟨moves3 0,723⟩,48,0⟩,⟨⟨moves3 2,912⟩,42,1⟩,164⟩) else (if i<24 then ⟨⟨32,7,2⟩,⟨2,-9,0⟩,⟨⟨moves3 0,559⟩,25,0⟩,⟨⟨moves3 2,264⟩,10,1⟩,37⟩ else ⟨⟨211,26,-26⟩,⟨9,-73,0⟩,⟨⟨moves3 0,1191⟩,50,0⟩,⟨⟨moves3 2,714⟩,7,1⟩,-263⟩))))) else (if i<38 then (if i<31 then (if i<28 then (if i<26 then ⟨⟨8,13,2⟩,⟨5,-3,0⟩,⟨⟨moves3 0,140⟩,23,0⟩,⟨⟨moves3 2,1361⟩,49,1⟩,19⟩ else (if i<27 then ⟨⟨169,-100,-5⟩,⟨29,49,0⟩,⟨⟨moves3 0,191⟩,31,0⟩,⟨⟨moves3 2,1553⟩,38,1⟩,-74⟩ else ⟨⟨64,-58,-11⟩,⟨-50,-55,-1⟩,⟨⟨moves3 0,102⟩,30,0⟩,⟨⟨moves3 2,785⟩,36,1⟩,-17⟩)) else (if i<29 then ⟨⟨2,-5,5⟩,⟨-2,-1,0⟩,⟨⟨moves3 0,1601⟩,49,0⟩,⟨⟨moves3 2,140⟩,16,1⟩,-8⟩ else (if i<30 then ⟨⟨14,7,2⟩,⟨0,1,-3⟩,⟨⟨moves3 0,560⟩,29,0⟩,⟨⟨moves3 2,1191⟩,12,1⟩,19⟩ else ⟨⟨176,-2,11⟩,⟨0,5,1⟩,⟨⟨moves3 0,141⟩,27,0⟩,⟨⟨moves3 2,1065⟩,14,1⟩,-163⟩))) else (if i<34 then (if i<32 then ⟨⟨323,-23,5⟩,⟨1,14,0⟩,⟨⟨moves3 0,929⟩,26,0⟩,⟨⟨moves3 2,1471⟩,3,1⟩,-295⟩ else (if i<33 then ⟨⟨17,43,35⟩,⟨-5,2,0⟩,⟨⟨moves3 0,550⟩,38,0⟩,⟨⟨moves3 2,1115⟩,50,1⟩,-25⟩ else ⟨⟨14,1,5⟩,⟨0,1,0⟩,⟨⟨moves3 0,1123⟩,44,0⟩,⟨⟨moves3 2,701⟩,41,1⟩,-10⟩)) else (if i<36 then (if i<35 then ⟨⟨1,-79,-26⟩,⟨1,0,0⟩,⟨⟨moves3 0,1041⟩,40,0⟩,⟨⟨moves3 2,824⟩,48,1⟩,-52⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,1121⟩,21,0⟩,⟨⟨moves3 3,561⟩,8,1⟩,-2⟩) else (if i<37 then ⟨⟨40,-10,23⟩,⟨0,-7,-3⟩,⟨⟨moves3 0,1121⟩,20,0⟩,⟨⟨moves3 3,1331⟩,43,1⟩,-53⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,1121⟩,19,0⟩,⟨⟨moves3 3,1121⟩,37,1⟩,-7⟩)))) else (if i<44 then (if i<41 then (if i<39 then ⟨⟨109,20,35⟩,⟨9,-49,0⟩,⟨⟨moves3 0,723⟩,32,0⟩,⟨⟨moves3 3,912⟩,42,1⟩,164⟩ else (if i<40 then ⟨⟨32,7,-2⟩,⟨-2,9,-1⟩,⟨⟨moves3 0,559⟩,41,0⟩,⟨⟨moves3 3,264⟩,10,1⟩,37⟩ else ⟨⟨211,26,26⟩,⟨9,-73,0⟩,⟨⟨moves3 0,1191⟩,34,0⟩,⟨⟨moves3 3,714⟩,7,1⟩,-263⟩)) else (if i<42 then ⟨⟨8,13,-2⟩,⟨-5,3,-1⟩,⟨⟨moves3 0,140⟩,39,0⟩,⟨⟨moves3 3,1361⟩,49,1⟩,19⟩ else (if i<43 then ⟨⟨169,-100,5⟩,⟨29,49,0⟩,⟨⟨moves3 0,191⟩,47,0⟩,⟨⟨moves3 3,1553⟩,38,1⟩,-74⟩ else ⟨⟨64,-58,11⟩,⟨-50,-55,1⟩,⟨⟨moves3 0,102⟩,46,0⟩,⟨⟨moves3 3,785⟩,36,1⟩,-17⟩))) else (if i<47 then (if i<45 then ⟨⟨2,-5,-5⟩,⟨-2,-1,0⟩,⟨⟨moves3 0,1601⟩,33,0⟩,⟨⟨moves3 3,140⟩,16,1⟩,-8⟩ else (if i<46 then ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,⟨⟨moves3 0,560⟩,45,0⟩,⟨⟨moves3 3,1191⟩,12,1⟩,19⟩ else ⟨⟨176,-2,-11⟩,⟨0,5,-1⟩,⟨⟨moves3 0,141⟩,43,0⟩,⟨⟨moves3 3,1065⟩,14,1⟩,-163⟩)) else (if i<49 then (if i<48 then ⟨⟨323,-23,-5⟩,⟨1,14,0⟩,⟨⟨moves3 0,929⟩,42,0⟩,⟨⟨moves3 3,1471⟩,3,1⟩,-295⟩ else ⟨⟨17,43,-35⟩,⟨-5,2,0⟩,⟨⟨moves3 0,550⟩,22,0⟩,⟨⟨moves3 3,1115⟩,50,1⟩,-25⟩) else (if i<50 then ⟨⟨14,1,-5⟩,⟨0,1,0⟩,⟨⟨moves3 0,1123⟩,28,0⟩,⟨⟨moves3 3,701⟩,41,1⟩,-10⟩ else ⟨⟨1,-79,26⟩,⟨1,0,0⟩,⟨⟨moves3 0,1041⟩,24,0⟩,⟨⟨moves3 3,824⟩,48,1⟩,-52⟩))))))),(fun x => (fun k => (atBits 6 (fun _ => 0xa584090005eb29a8c00137c0a800300006713403a50c8740552c94005462bee000a1c10700b78032d9e40860200006c1b0086658f)) (address 19 71 59435320633463000692532181 (atBits 5 (fun _ => 0x4000b4490802b4003510420)) k)) (number 1681 x))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem lockedL : ((List.range S2.T.n).take 25).all (pinned 41 1681 S2.T locks) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem lockedR : ((List.range S2.T.n).drop 25).all (pinned 41 1681 S2.T locks) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem locked : (List.range S2.T.n).all (pinned 41 1681 S2.T locks) = true := split_all (L:=(List.range S2.T.n)) 25 lockedL lockedR

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem resolves {d : ℕ} (a : Eligible d) (h : Root 41 d) : Equation d := by
  by_contra bad
  have pr : Nat.Prime 41 := by decide +kernel
  have b : Bad d 41 := ⟨a,bad,pr,by decide,by decide,hit_of_root pr h⟩
  have l : Level 41 1681 := ⟨Int.prime_iff_natAbs_prime.mpr pr,by decide,by decide,2,by decide⟩
  exact finish b l (layer2 b) locked

end Oct.Shift.Lattice.P41
