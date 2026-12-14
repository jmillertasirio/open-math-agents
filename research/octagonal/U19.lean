import Transport

/-! Conic moves and destination table at 19. -/

namespace Oct.Shift.Lattice.Joint.U19

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def matrix (i : ℕ) : M := (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨3,-32,128⟩,⟨-3,13,24⟩,⟨-2,-4,-3⟩⟩ else ⟨⟨3,-32,-128⟩,⟨-3,13,-24⟩,⟨-2,-4,3⟩⟩) else (if i<3 then ⟨⟨3,35,128⟩,⟨-3,-16,24⟩,⟨-2,2,-3⟩⟩ else (if i<4 then ⟨⟨3,35,-128⟩,⟨-3,-16,-24⟩,⟨-2,2,3⟩⟩ else ⟨⟨9,-34,-92⟩,⟨-1,-11,44⟩,⟨-2,-3,-7⟩⟩))) else (if i<7 then (if i<6 then ⟨⟨9,-34,92⟩,⟨-1,-11,-44⟩,⟨-2,-3,7⟩⟩ else ⟨⟨9,43,-92⟩,⟨-1,10,44⟩,⟨-2,1,-7⟩⟩) else (if i<8 then ⟨⟨9,43,92⟩,⟨-1,10,-44⟩,⟨-2,1,7⟩⟩ else (if i<9 then ⟨⟨9,14,-140⟩,⟨0,-19,0⟩,⟨-2,-1,-9⟩⟩ else ⟨⟨9,14,140⟩,⟨0,-19,0⟩,⟨-2,-1,9⟩⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨11,9,-132⟩,⟨-5,8,-16⟩,⟨-1,-6,-7⟩⟩ else ⟨⟨11,9,132⟩,⟨-5,8,16⟩,⟨-1,-6,7⟩⟩) else (if i<13 then ⟨⟨11,2,-132⟩,⟨-5,-13,-16⟩,⟨-1,5,-7⟩⟩ else (if i<14 then ⟨⟨11,2,132⟩,⟨-5,-13,16⟩,⟨-1,5,7⟩⟩ else ⟨⟨-15,-34,68⟩,⟨-2,17,4⟩,⟨-1,-1,-17⟩⟩))) else (if i<17 then (if i<16 then ⟨⟨-15,-34,-68⟩,⟨-2,17,-4⟩,⟨-1,-1,17⟩⟩ else ⟨⟨17,0,-72⟩,⟨-2,-19,4⟩,⟨-1,0,-17⟩⟩) else (if i<18 then ⟨⟨17,0,72⟩,⟨-2,-19,-4⟩,⟨-1,0,17⟩⟩ else (if i<19 then ⟨⟨19,18,-12⟩,⟨0,-17,24⟩,⟨0,-3,-17⟩⟩ else ⟨⟨19,18,12⟩,⟨0,-17,-24⟩,⟨0,-3,17⟩⟩)))))

def inverse (i : ℕ) : M := (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨3,-32,-128⟩,⟨-3,13,-24⟩,⟨2,4,-3⟩⟩ else ⟨⟨3,-32,-128⟩,⟨-3,13,-24⟩,⟨-2,-4,3⟩⟩) else (if i<3 then ⟨⟨0,-19,-152⟩,⟨3,-13,24⟩,⟨2,4,-3⟩⟩ else (if i<4 then ⟨⟨0,-19,-152⟩,⟨3,-13,24⟩,⟨-2,-4,3⟩⟩ else ⟨⟨11,2,-132⟩,⟨-5,-13,-16⟩,⟨-1,5,-7⟩⟩))) else (if i<7 then (if i<6 then ⟨⟨11,2,-132⟩,⟨-5,-13,-16⟩,⟨1,-5,7⟩⟩ else ⟨⟨6,-11,-148⟩,⟨5,13,16⟩,⟨-1,5,-7⟩⟩) else (if i<8 then ⟨⟨6,-11,-148⟩,⟨5,13,16⟩,⟨1,-5,7⟩⟩ else (if i<9 then ⟨⟨9,14,-140⟩,⟨0,-19,0⟩,⟨-2,-1,-9⟩⟩ else ⟨⟨9,14,-140⟩,⟨0,-19,0⟩,⟨2,1,9⟩⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨8,-45,-48⟩,⟨1,11,-44⟩,⟨-2,-3,-7⟩⟩ else ⟨⟨8,-45,-48⟩,⟨1,11,-44⟩,⟨2,3,7⟩⟩) else (if i<13 then ⟨⟨9,-34,-92⟩,⟨-1,-11,44⟩,⟨-2,-3,-7⟩⟩ else (if i<14 then ⟨⟨9,-34,-92⟩,⟨-1,-11,44⟩,⟨2,3,7⟩⟩ else ⟨⟨-15,-34,-68⟩,⟨-2,17,-4⟩,⟨1,1,-17⟩⟩))) else (if i<17 then (if i<16 then ⟨⟨-15,-34,-68⟩,⟨-2,17,-4⟩,⟨-1,-1,17⟩⟩ else ⟨⟨17,0,-72⟩,⟨-2,-19,4⟩,⟨-1,0,-17⟩⟩) else (if i<18 then ⟨⟨17,0,-72⟩,⟨-2,-19,4⟩,⟨1,0,17⟩⟩ else (if i<19 then ⟨⟨19,18,12⟩,⟨0,-17,-24⟩,⟨0,3,-17⟩⟩ else ⟨⟨19,18,12⟩,⟨0,-17,-24⟩,⟨0,-3,17⟩⟩)))))

def index (v : V) : ℕ := (fun k => (atBits 5 (fun _ => 0x8044a001e6070400001e01800002800834806080092566)) (address 11 37 59435320633463000692532181 (atBits 1 (fun _ => 0x6a)) k)) (v.y.toNat+19*v.z.toNat)

def atLine (v : V) := matrix (index v)

def data := makeIndex 19 22 (atBits 15 (fun _ => 0x1b65c77e20fe5cb4f26aa8c4ca2fde90d1c77d20fcf4fd9b9aa8b4ca043c23be107d7fd44585545264f))
  (atBits 5 (fun i => (if i<4 then (if i<2 then (if i<1 then 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6 else 0xb5ad6b5ad6b5ad6b5ad6b5ad6b0ad6b58d6b5ad3592d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6) else (if i<3 then 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b4ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6 else 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b36d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b46d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6)) else (if i<6 then (if i<5 then 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad682036b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ce0b5ad6 else 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad5b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b26d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6) else (if i<7 then 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5876b59d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b2ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6 else (if i<8 then 0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a8c2dad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6 else 0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6)))))) atLine (atBits 5 (fun _ => 0x2b35a85009aab9a841818844a508))

def backAt (i : ℕ) := inverse (index (data.get i).v)

theorem blocked_here : forbidden 19 ⟨⟨3,35,128⟩,⟨-3,-16,24⟩,⟨-2,2,-3⟩⟩=true := by decide +kernel

theorem cover : (plane 19).all (on_conic 19 atLine data.sites)=true := by decide +kernel

theorem moves : (List.range data.n).all (fun i => entry 19 data (backAt i) i)=true := by
  decide +kernel

theorem ready {d : ℕ} (h : Eligible d) (e : ¬Equation d) (u : 19∣d) :
    Sound 19 d data := by
  have b : Ram d 19 := ⟨h,e,by decide +kernel,by decide,by decide,u⟩
  exact sound (B:=backAt) b (conic_cover b blocked_here cover) moves

end Oct.Shift.Lattice.Joint.U19
