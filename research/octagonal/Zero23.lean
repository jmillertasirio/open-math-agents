import Ramified

/-! At 23 the 24 points of the conic leave just fourteen directions
after applying the parity and local tests. The two 3-moves pin them
to fourteen small axes. -/

namespace Oct.Shift.Lattice.Zero23

def moves3 (i : ℕ) : M :=
  if i=0 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else
  if i=1 then ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩ else
  if i=2 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else
  ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩

def atLine (x : V) : M :=
  if x=⟨1,1,9⟩ then ⟨⟨-15,43,-44⟩,⟨-1,-14,-52⟩,⟨-2,-5,11⟩⟩ else
  if x=⟨1,1,14⟩ then ⟨⟨-15,43,44⟩,⟨-1,-14,52⟩,⟨-2,-5,-11⟩⟩ else
  if x=⟨1,4,9⟩ then ⟨⟨-18,-35,-100⟩,⟨-3,-2,60⟩,⟨-1,7,-3⟩⟩ else
  if x=⟨1,4,14⟩ then ⟨⟨-18,-35,100⟩,⟨-3,-2,-60⟩,⟨-1,7,3⟩⟩ else
  if x=⟨1,8,6⟩ then ⟨⟨8,-45,120⟩,⟨-5,8,40⟩,⟨-2,-6,-7⟩⟩ else
  if x=⟨1,8,17⟩ then ⟨⟨8,-45,-120⟩,⟨-5,8,-40⟩,⟨-2,-6,7⟩⟩ else
  if x=⟨1,10,3⟩ then ⟨⟨-13,9,-156⟩,⟨-5,-16,32⟩,⟨-1,6,11⟩⟩ else
  if x=⟨1,10,20⟩ then ⟨⟨-13,9,156⟩,⟨-5,-16,-32⟩,⟨-1,6,-11⟩⟩ else
  if x=⟨1,11,7⟩ then ⟨⟨-15,-58,44⟩,⟨-1,13,52⟩,⟨-2,3,-11⟩⟩ else
  if x=⟨1,11,16⟩ then ⟨⟨-15,-58,-44⟩,⟨-1,13,-52⟩,⟨-2,3,11⟩⟩ else
  if x=⟨1,12,5⟩ then ⟨⟨9,-56,-56⟩,⟨-7,-5,-28⟩,⟨-1,-4,19⟩⟩ else
  if x=⟨1,12,18⟩ then ⟨⟨9,-56,56⟩,⟨-7,-5,28⟩,⟨-1,-4,-19⟩⟩ else
  if x=⟨1,13,11⟩ then ⟨⟨21,-16,40⟩,⟨-3,-1,60⟩,⟨-1,-8,-3⟩⟩ else
  if x=⟨1,13,12⟩ then ⟨⟨21,-16,-40⟩,⟨-3,-1,-60⟩,⟨-1,-8,3⟩⟩ else
  if x=⟨1,15,11⟩ then ⟨⟨9,65,-56⟩,⟨-7,-2,-28⟩,⟨-1,3,19⟩⟩ else
  if x=⟨1,15,12⟩ then ⟨⟨9,65,56⟩,⟨-7,-2,28⟩,⟨-1,3,-19⟩⟩ else
  if x=⟨1,16,5⟩ then ⟨⟨-9,-64,64⟩,⟨-6,11,12⟩,⟨-1,-2,-21⟩⟩ else
  if x=⟨1,16,18⟩ then ⟨⟨-9,-64,-64⟩,⟨-6,11,-12⟩,⟨-1,-2,21⟩⟩ else
  if x=⟨1,17,7⟩ then ⟨⟨-3,-40,160⟩,⟨-5,-13,-40⟩,⟨-2,4,7⟩⟩ else
  if x=⟨1,17,16⟩ then ⟨⟨-3,-40,-160⟩,⟨-5,-13,40⟩,⟨-2,4,-7⟩⟩ else
  if x=⟨1,18,3⟩ then ⟨⟨15,-38,-76⟩,⟨-6,-17,12⟩,⟨-1,1,-21⟩⟩ else
  if x=⟨1,18,20⟩ then ⟨⟨15,-38,76⟩,⟨-6,-17,-12⟩,⟨-1,1,21⟩⟩ else
  if x=⟨1,20,6⟩ then ⟨⟨-13,-22,156⟩,⟨-5,11,-32⟩,⟨-1,-7,-11⟩⟩ else
  ⟨⟨-13,-22,-156⟩,⟨-5,11,32⟩,⟨-1,-7,11⟩⟩

def sites (i : ℕ) : Site :=
  if i=0 then ⟨0,⟨1,20,6⟩⟩ else
  if i=1 then ⟨0,⟨1,20,17⟩⟩ else
  if i=2 then ⟨1,⟨1,11,16⟩⟩ else
  if i=3 then ⟨1,⟨1,12,18⟩⟩ else
  if i=4 then ⟨1,⟨1,13,11⟩⟩ else
  if i=5 then ⟨1,⟨1,16,5⟩⟩ else
  if i=6 then ⟨1,⟨1,17,7⟩⟩ else
  if i=7 then ⟨1,⟨1,18,3⟩⟩ else
  if i=8 then ⟨2,⟨1,11,7⟩⟩ else
  if i=9 then ⟨2,⟨1,12,5⟩⟩ else
  if i=10 then ⟨2,⟨1,13,12⟩⟩ else
  if i=11 then ⟨2,⟨1,16,18⟩⟩ else
  if i=12 then ⟨2,⟨1,17,16⟩⟩ else
  ⟨2,⟨1,18,20⟩⟩

def cone : Table := ⟨14,sites⟩

def axes (i : ℕ) : Pin :=
  if i=0 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,⟨⟨moves3 2,17⟩,11,1⟩,⟨⟨moves3 3,11⟩,8,1⟩,-16⟩ else
  if i=1 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,⟨⟨moves3 2,11⟩,8,1⟩,⟨⟨moves3 3,17⟩,11,1⟩,-16⟩ else
  if i=2 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,14⟩,11,0⟩,⟨⟨moves3 2,10⟩,0,1⟩,-2⟩ else
  if i=3 then ⟨⟨14,7,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,15⟩,3,0⟩,⟨⟨moves3 2,1⟩,12,1⟩,22⟩ else
  if i=4 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,2⟩,7,0⟩,⟨⟨moves3 2,3⟩,13,1⟩,5⟩ else
  if i=5 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,21⟩,8,0⟩,⟨⟨moves3 2,20⟩,1,1⟩,-2⟩ else
  if i=6 then ⟨⟨20,-5,2⟩,⟨0,-1,-2⟩,⟨⟨moves3 0,8⟩,12,0⟩,⟨⟨moves3 2,18⟩,9,1⟩,-13⟩ else
  if i=7 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,9⟩,4,0⟩,⟨⟨moves3 2,6⟩,10,1⟩,5⟩ else
  if i=8 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,14⟩,5,0⟩,⟨⟨moves3 3,10⟩,0,1⟩,-2⟩ else
  if i=9 then ⟨⟨14,7,1⟩,⟨0,0,1⟩,⟨⟨moves3 0,15⟩,9,0⟩,⟨⟨moves3 3,1⟩,12,1⟩,22⟩ else
  if i=10 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,2⟩,13,0⟩,⟨⟨moves3 3,3⟩,13,1⟩,5⟩ else
  if i=11 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,21⟩,2,0⟩,⟨⟨moves3 3,20⟩,1,1⟩,-2⟩ else
  if i=12 then ⟨⟨20,-5,-2⟩,⟨0,1,-3⟩,⟨⟨moves3 0,8⟩,6,0⟩,⟨⟨moves3 3,18⟩,9,1⟩,-13⟩ else
  ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,⟨⟨moves3 0,9⟩,10,0⟩,⟨⟨moves3 3,6⟩,10,1⟩,5⟩

def locks : Locks := ⟨axes,fun x =>
  if x=⟨1,20,6⟩ then 0 else
  if x=⟨1,20,17⟩ then 1 else
  if x=⟨1,11,16⟩ then 2 else
  if x=⟨1,12,18⟩ then 3 else
  if x=⟨1,13,11⟩ then 4 else
  if x=⟨1,16,5⟩ then 5 else
  if x=⟨1,17,7⟩ then 6 else
  if x=⟨1,18,3⟩ then 7 else
  if x=⟨1,11,7⟩ then 8 else
  if x=⟨1,12,5⟩ then 9 else
  if x=⟨1,13,12⟩ then 10 else
  if x=⟨1,16,18⟩ then 11 else
  if x=⟨1,17,16⟩ then 12 else
  13⟩

theorem reject : forbidden 23 (atLine ⟨1,1,9⟩)=true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem passed : (plane 23).all (on_conic 23 atLine cone)=true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem locked : (List.range cone.n).all (pinned 23 23 cone locks)=true := by decide +kernel

theorem divides {d : ℕ} (h : Eligible d) (z : 23∣d) : Equation d := by
  by_contra e
  have b : Ram d 23 := ⟨h,e,by decide,by decide,by decide,z⟩
  exact finish b (firstLevel b.prime) (conic_cover b reject passed) locked

end Oct.Shift.Lattice.Zero23
