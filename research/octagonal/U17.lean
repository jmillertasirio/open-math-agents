import Transport

/-! Conic moves and destination table at 17. -/

namespace Oct.Shift.Lattice.Joint.U17

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def matrix (i : ℕ) : M := (if i<9 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨1,1,-144⟩,⟨-1,16,8⟩,⟨-2,-2,-1⟩⟩ else ⟨⟨1,1,144⟩,⟨-1,16,-8⟩,⟨-2,-2,1⟩⟩) else (if i<3 then ⟨⟨1,0,-144⟩,⟨-1,-17,8⟩,⟨-2,0,-1⟩⟩ else ⟨⟨1,0,144⟩,⟨-1,-17,-8⟩,⟨-2,0,1⟩⟩)) else (if i<6 then (if i<5 then ⟨⟨3,10,-140⟩,⟨0,-17,0⟩,⟨-2,-1,-3⟩⟩ else ⟨⟨3,10,140⟩,⟨0,-17,0⟩,⟨-2,-1,3⟩⟩) else (if i<7 then ⟨⟨3,43,-80⟩,⟨-5,2,20⟩,⟨-1,-3,-13⟩⟩ else (if i<8 then ⟨⟨3,43,80⟩,⟨-5,2,-20⟩,⟨-1,-3,13⟩⟩ else ⟨⟨3,-40,-80⟩,⟨-5,-7,20⟩,⟨-1,2,-13⟩⟩)))) else (if i<13 then (if i<11 then (if i<10 then ⟨⟨3,-40,80⟩,⟨-5,-7,-20⟩,⟨-1,2,13⟩⟩ else ⟨⟨15,-8,-56⟩,⟨-1,13,-28⟩,⟨-1,-4,-11⟩⟩) else (if i<12 then ⟨⟨15,-8,56⟩,⟨-1,13,28⟩,⟨-1,-4,11⟩⟩ else ⟨⟨-14,-9,84⟩,⟨-1,-14,-28⟩,⟨-1,3,-11⟩⟩)) else (if i<15 then (if i<14 then ⟨⟨-14,-9,-84⟩,⟨-1,-14,28⟩,⟨-1,3,11⟩⟩ else ⟨⟨-13,27,0⟩,⟨-3,-16,0⟩,⟨0,0,-17⟩⟩) else (if i<16 then ⟨⟨-13,-40,0⟩,⟨-3,13,0⟩,⟨0,0,-17⟩⟩ else (if i<17 then ⟨⟨-17,-8,-24⟩,⟨0,-1,48⟩,⟨0,-6,-1⟩⟩ else ⟨⟨-17,-8,24⟩,⟨0,-1,-48⟩,⟨0,-6,1⟩⟩)))))

def inverse (i : ℕ) : M := (if i<9 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨0,-17,-136⟩,⟨1,17,-8⟩,⟨-2,0,-1⟩⟩ else ⟨⟨0,-17,-136⟩,⟨1,17,-8⟩,⟨2,0,1⟩⟩) else (if i<3 then ⟨⟨1,0,-144⟩,⟨-1,-17,8⟩,⟨-2,0,-1⟩⟩ else ⟨⟨1,0,-144⟩,⟨-1,-17,8⟩,⟨2,0,1⟩⟩)) else (if i<6 then (if i<5 then ⟨⟨3,10,-140⟩,⟨0,-17,0⟩,⟨-2,-1,-3⟩⟩ else ⟨⟨3,10,-140⟩,⟨0,-17,0⟩,⟨2,1,3⟩⟩) else (if i<7 then ⟨⟨-2,-47,-60⟩,⟨5,7,-20⟩,⟨-1,2,-13⟩⟩ else (if i<8 then ⟨⟨-2,-47,-60⟩,⟨5,7,-20⟩,⟨1,-2,13⟩⟩ else ⟨⟨3,-40,-80⟩,⟨-5,-7,20⟩,⟨-1,2,-13⟩⟩)))) else (if i<13 then (if i<11 then (if i<10 then ⟨⟨3,-40,-80⟩,⟨-5,-7,20⟩,⟨1,-2,13⟩⟩ else ⟨⟨15,-8,-56⟩,⟨-1,13,-28⟩,⟨-1,-4,-11⟩⟩) else (if i<12 then ⟨⟨15,-8,-56⟩,⟨-1,13,-28⟩,⟨1,4,11⟩⟩ else ⟨⟨-14,-9,-84⟩,⟨-1,-14,28⟩,⟨1,-3,-11⟩⟩)) else (if i<15 then (if i<14 then ⟨⟨-14,-9,-84⟩,⟨-1,-14,28⟩,⟨-1,3,11⟩⟩ else ⟨⟨-16,-27,0⟩,⟨3,-13,0⟩,⟨0,0,-17⟩⟩) else (if i<16 then ⟨⟨-13,-40,0⟩,⟨-3,13,0⟩,⟨0,0,-17⟩⟩ else (if i<17 then ⟨⟨-17,-8,24⟩,⟨0,-1,-48⟩,⟨0,6,-1⟩⟩ else ⟨⟨-17,-8,24⟩,⟨0,-1,-48⟩,⟨0,-6,1⟩⟩)))))

def index (v : V) : ℕ := (fun k => (atBits 5 (fun _ => 0x408f8818000c2002400020ab380000344070146)) (address 11 31 59435320633463000692532181 (atBits 3 (fun _ => 0x82060000)) k)) (v.y.toNat+17*v.z.toNat)

def atLine (v : V) := matrix (index v)

def data := makeIndex 17 15 (atBits 14 (fun _ => 0x360227ee04b548d0f4d8049fa739e611a2a360027e6ba44fbc267))
  (atBits 4 (fun i => (if i<3 then (if i<1 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffff else (if i<2 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd83ffffffffffffffffffffff else 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffaf)) else (if i<5 then (if i<4 then 0xfffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) else (if i<6 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffff else 0xfffffffffffffffffffffffffffffffffffffffffffffffffffe94fffffffffffffffffffffffffffffffffffffffffffff))))) atLine (atBits 4 (fun _ => 0xe4c6a4ec6a99110))

def backAt (i : ℕ) := inverse (index (data.get i).v)

theorem blocked_here : forbidden 17 ⟨⟨1,1,-144⟩,⟨-1,16,8⟩,⟨-2,-2,-1⟩⟩=true := by decide +kernel

theorem cover : (plane 17).all (on_conic 17 atLine data.sites)=true := by decide +kernel

theorem moves : (List.range data.n).all (fun i => entry 17 data (backAt i) i)=true := by
  decide +kernel

theorem ready {d : ℕ} (h : Eligible d) (e : ¬Equation d) (u : 17∣d) :
    Sound 17 d data := by
  have b : Ram d 17 := ⟨h,e,by decide +kernel,by decide,by decide,u⟩
  exact sound (B:=backAt) b (conic_cover b blocked_here cover) moves

end Oct.Shift.Lattice.Joint.U17
