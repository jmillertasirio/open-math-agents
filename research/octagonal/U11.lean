import Transport

/-! Conic moves and destination table at 11. -/

namespace Oct.Shift.Lattice.Joint.U11

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def matrix (i : ℕ) : M := (if i<6 then (if i<3 then (if i<1 then ⟨⟨5,-18,60⟩,⟨-2,5,20⟩,⟨-1,-3,-1⟩⟩ else (if i<2 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨-1,-3,1⟩⟩ else ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨-1,2,-1⟩⟩)) else (if i<4 then ⟨⟨-3,-16,80⟩,⟨-2,-7,-20⟩,⟨-1,2,1⟩⟩ else (if i<5 then ⟨⟨-6,-17,68⟩,⟨-1,10,4⟩,⟨-1,-1,-7⟩⟩ else ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨-1,-1,7⟩⟩))) else (if i<9 then (if i<7 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨-1,0,-7⟩⟩ else (if i<8 then ⟨⟨7,0,72⟩,⟨-1,-11,-4⟩,⟨-1,0,7⟩⟩ else ⟨⟨-5,27,0⟩,⟨-3,-8,0⟩,⟨0,0,-11⟩⟩)) else (if i<10 then ⟨⟨-5,-32,0⟩,⟨-3,5,0⟩,⟨0,0,-11⟩⟩ else (if i<11 then ⟨⟨-11,-2,-12⟩,⟨0,-7,24⟩,⟨0,-3,-7⟩⟩ else ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,-3,7⟩⟩))))

def inverse (i : ℕ) : M := (if i<6 then (if i<3 then (if i<1 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨1,3,-1⟩⟩ else (if i<2 then ⟨⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨-1,-3,1⟩⟩ else ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨-1,2,-1⟩⟩)) else (if i<4 then ⟨⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨1,-2,1⟩⟩ else (if i<5 then ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨1,1,-7⟩⟩ else ⟨⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨-1,-1,7⟩⟩))) else (if i<9 then (if i<7 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨-1,0,-7⟩⟩ else (if i<8 then ⟨⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨1,0,7⟩⟩ else ⟨⟨-8,-27,0⟩,⟨3,-5,0⟩,⟨0,0,-11⟩⟩)) else (if i<10 then ⟨⟨-5,-32,0⟩,⟨-3,5,0⟩,⟨0,0,-11⟩⟩ else (if i<11 then ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,3,-7⟩⟩ else ⟨⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,-3,7⟩⟩))))

def index (v : V) : ℕ := (fun k => (atBits 4 (fun _ => 0x53080ab7140000600000902)) (address 7 23 557264524903683187620667115 (atBits 2 (fun _ => 0xc40)) k)) (v.y.toNat+11*v.z.toNat)

def atLine (v : V) := matrix (index v)

def data := makeIndex 11 17 (atBits 12 (fun _ => 0xafad4c35fbc04a96b8d4b35ebbf4a8b196d80a8d4a35dbbe4a7))
  (atBits 5 (fun i => (if i<1 then 0x8c6318c6318c6318c6318b0e08c6318c6318c6318c6318c6318c6318c62e48a318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631246318c6318c6318c631 else (if i<2 then 0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6312c5718c6318c6318c6318c6318c6318c6318c631 else 0x46318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6317a8718c6318c6318c6318c6318c6318c6318c6318c6316a0318c6318c6318c63189a11)))) atLine (atBits 4 (fun _ => 0xb2e70be20766499cc))

def backAt (i : ℕ) := inverse (index (data.get i).v)

theorem blocked_here : forbidden 11 ⟨⟨-6,-17,68⟩,⟨-1,10,4⟩,⟨-1,-1,-7⟩⟩=true := by decide +kernel

theorem cover : (plane 11).all (on_conic 11 atLine data.sites)=true := by decide +kernel

theorem moves : (List.range data.n).all (fun i => entry 11 data (backAt i) i)=true := by
  decide +kernel

theorem ready {d : ℕ} (h : Eligible d) (e : ¬Equation d) (u : 11∣d) :
    Sound 11 d data := by
  have b : Ram d 11 := ⟨h,e,by decide +kernel,by decide,by decide,u⟩
  exact sound (B:=backAt) b (conic_cover b blocked_here cover) moves

end Oct.Shift.Lattice.Joint.U11
