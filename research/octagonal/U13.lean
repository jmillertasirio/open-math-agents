import Transport

/-! Conic moves and destination table at 13. -/

namespace Oct.Shift.Lattice.Joint.U13

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def matrix (i : ℕ) : M := (if i<7 then (if i<3 then (if i<1 then ⟨⟨-3,-32,64⟩,⟨-3,7,12⟩,⟨-1,-2,-9⟩⟩ else (if i<2 then ⟨⟨-3,-32,-64⟩,⟨-3,7,-12⟩,⟨-1,-2,9⟩⟩ else ⟨⟨6,-19,-76⟩,⟨-3,-10,12⟩,⟨-1,1,-9⟩⟩)) else (if i<5 then (if i<4 then ⟨⟨6,-19,76⟩,⟨-3,-10,-12⟩,⟨-1,1,9⟩⟩ else ⟨⟨9,-16,-56⟩,⟨-2,5,-28⟩,⟨-1,-4,-1⟩⟩) else (if i<6 then ⟨⟨9,-16,56⟩,⟨-2,5,28⟩,⟨-1,-4,1⟩⟩ else ⟨⟨-7,-18,84⟩,⟨-2,-7,-28⟩,⟨-1,3,-1⟩⟩))) else (if i<10 then (if i<8 then ⟨⟨-7,-18,-84⟩,⟨-2,-7,28⟩,⟨-1,3,1⟩⟩ else (if i<9 then ⟨⟨10,-9,-60⟩,⟨-1,10,-20⟩,⟨-1,-3,-7⟩⟩ else ⟨⟨10,-9,60⟩,⟨-1,10,20⟩,⟨-1,-3,7⟩⟩)) else (if i<12 then (if i<11 then ⟨⟨-9,-8,80⟩,⟨-1,-11,-20⟩,⟨-1,2,-7⟩⟩ else ⟨⟨-9,-8,-80⟩,⟨-1,-11,20⟩,⟨-1,2,7⟩⟩) else (if i<13 then ⟨⟨11,-16,0⟩,⟨-3,-11,0⟩,⟨0,0,-13⟩⟩ else ⟨⟨11,27,0⟩,⟨-3,8,0⟩,⟨0,0,-13⟩⟩))))

def inverse (i : ℕ) : M := (if i<7 then (if i<3 then (if i<1 then ⟨⟨-3,-32,-64⟩,⟨-3,7,-12⟩,⟨1,2,-9⟩⟩ else (if i<2 then ⟨⟨-3,-32,-64⟩,⟨-3,7,-12⟩,⟨-1,-2,9⟩⟩ else ⟨⟨6,-19,-76⟩,⟨-3,-10,12⟩,⟨-1,1,-9⟩⟩)) else (if i<5 then (if i<4 then ⟨⟨6,-19,-76⟩,⟨-3,-10,12⟩,⟨1,-1,9⟩⟩ else ⟨⟨9,-16,-56⟩,⟨-2,5,-28⟩,⟨-1,-4,-1⟩⟩) else (if i<6 then ⟨⟨9,-16,-56⟩,⟨-2,5,-28⟩,⟨1,4,1⟩⟩ else ⟨⟨-7,-18,-84⟩,⟨-2,-7,28⟩,⟨1,-3,-1⟩⟩))) else (if i<10 then (if i<8 then ⟨⟨-7,-18,-84⟩,⟨-2,-7,28⟩,⟨-1,3,1⟩⟩ else (if i<9 then ⟨⟨10,-9,-60⟩,⟨-1,10,-20⟩,⟨-1,-3,-7⟩⟩ else ⟨⟨10,-9,-60⟩,⟨-1,10,-20⟩,⟨1,3,7⟩⟩)) else (if i<12 then (if i<11 then ⟨⟨-9,-8,-80⟩,⟨-1,-11,20⟩,⟨1,-2,-7⟩⟩ else ⟨⟨-9,-8,-80⟩,⟨-1,-11,20⟩,⟨-1,2,7⟩⟩) else (if i<13 then ⟨⟨11,-16,0⟩,⟨-3,-11,0⟩,⟨0,0,-13⟩⟩ else ⟨⟨8,-27,0⟩,⟨3,11,0⟩,⟨0,0,-13⟩⟩))))

def index (v : V) : ℕ := (fun k => (atBits 4 (fun _ => 0x702049a0000008000015c30bd6000)) (address 7 29 59435320633463000692532181 (atBits 2 (fun _ => 0x1420)) k)) (v.y.toNat+13*v.z.toNat)

def atLine (v : V) := matrix (index v)

def data := makeIndex 13 13 (atBits 13 (fun _ => 0x707b35125ccd6818a71d9a492d4478ff04eecd0495))
  (atBits 4 (fun i => (if i<2 then (if i<1 then 0xddddddddddddddddddddddddddddddddddda50ddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd2dddddddddddddddddddddddd else 0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd8ddddddddddddddddddddcddddddddddd9) else (if i<3 then 0xdddddddddddddddddddddddddddd3ddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd else 0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddb61dddddddddddddddddddddddddddd7ddddddddddd4dddddddddddddddd)))) atLine (atBits 4 (fun _ => 0x70a937a093255))

def backAt (i : ℕ) := inverse (index (data.get i).v)

theorem blocked_here : forbidden 13 ⟨⟨6,-19,-76⟩,⟨-3,-10,12⟩,⟨-1,1,-9⟩⟩=true := by decide +kernel

theorem cover : (plane 13).all (on_conic 13 atLine data.sites)=true := by decide +kernel

theorem moves : (List.range data.n).all (fun i => entry 13 data (backAt i) i)=true := by
  decide +kernel

theorem ready {d : ℕ} (h : Eligible d) (e : ¬Equation d) (u : 13∣d) :
    Sound 13 d data := by
  have b : Ram d 13 := ⟨h,e,by decide +kernel,by decide,by decide,u⟩
  exact sound (B:=backAt) b (conic_cover b blocked_here cover) moves

end Oct.Shift.Lattice.Joint.U13
