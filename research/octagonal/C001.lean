import Joint
import U11
import U13
import U17
import U19
import U29
import U31
import U37
import U41
import U43

namespace Oct.Shift.Lattice.Joint.K11Z13

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 11 moves (route 17 13 7 12 3 8 (atBits 15 (fun _ => 0x91096410000030400001f183c201840000421000001840f083010182000021081e10000048424081e1884212041809221000059040608000000007840308301018207c603081e100001084240842103c31204180800003c2108400001215d82bb04180b1010602bb44240818103020000068c06100000184068f161084207858b881e10842)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0x346b00a00070185c00002d090)) (address 7 29 411494728391029079236329908 (atBits 1 (fun _ => 0x40)) k)) (number 11 x+1331*number 13 y),
  fun i => (if i<7 then (if i<3 then (if i<1 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 4 11 11 1,path moves 3 7 11 8 1,-16⟩ else (if i<2 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 7 11 8 1,path moves 3 4 11 11 1,-16⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 10 9 11 0,path moves 2 7 5 0 1,-2⟩)) else (if i<5 then (if i<4 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 4 5 0,path moves 2 7 9 10 1,5⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 6 9 8 0,path moves 2 4 5 1 1,-2⟩) else (if i<6 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 4 3 0,path moves 2 7 9 9 1,5⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 11 13 0,path moves 2 4 5 13 1,-7⟩))) else (if i<10 then (if i<8 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 5 12 0,path moves 2 4 11 12 1,-7⟩ else (if i<9 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 10 9 4 0,path moves 3 7 5 0 1,-2⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 4 10 0,path moves 3 7 9 10 1,5⟩)) else (if i<12 then (if i<11 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 4 9 0,path moves 3 7 9 9 1,5⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 6 9 2 0,path moves 3 4 5 1 1,-2⟩) else (if i<13 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 11 7 0,path moves 3 4 5 13 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 5 6 0,path moves 3 4 11 12 1,-7⟩))))⟩

theorem verified : (List.range U11.data.n).all (rowOK 11 13 U11.data U13.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 11∣d) (t : 13∣d) : Equation d := by
  by_contra e
  exact close (U11.ready h e c) (U13.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K11Z13

namespace Oct.Shift.Lattice.Joint.K11Z17

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 11 moves (route 17 15 7 12 5 10 (atBits 15 (fun _ => 0x9041e082a100000a841e8c0c109c218040f082a10c020c04341013183e3030421084816b223144150818109c2090400003c10542000015081e10c020c0434103d18542030427086011882d604150818109c207c6098c0c108421204030b2e1000000019708be100c200000003521090212042d085a106c20a840f0818100c206460f082a100c206040c8cc416b02138424081e16b22314424084e103c2)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 3 (fun _ => 0x10185e03100001)) (address 5 19 59435320633463000692532181 (atBits 1 (fun _ => 0x0)) k)) (number 11 x+1331*number 17 y),
  fun i => (if i<4 then (if i<2 then (if i<1 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 4 0 1,path moves 3 3 9 3 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 9 1 1,path moves 3 3 4 2 1,-2⟩) else (if i<3 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 3 4 2 1,path moves 3 9 9 1 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 3 9 3 1,path moves 3 9 4 0 1,-2⟩)) else (if i<6 then (if i<5 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 1 7 0,path moves 2 4 3 7 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 2 6 0,path moves 2 4 12 6 1,-7⟩) else (if i<7 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 1 5 0,path moves 3 4 3 7 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 2 4 0,path moves 3 4 12 6 1,-7⟩)))⟩

theorem verified : (List.range U11.data.n).all (rowOK 11 17 U11.data U17.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 11∣d) (t : 17∣d) : Equation d := by
  by_contra e
  exact close (U11.ready h e c) (U17.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K11Z17

namespace Oct.Shift.Lattice.Joint.K13Z17

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 13 moves (route 13 15 3 8 5 10 (atBits 12 (fun _ => 0x6020c27821826c2302182000242542000302902782000242182602242c020009c20006020000c26027821826c2302000902782000182302000242542182242602242c029c2000000602000902902182182242302182c023c20001823023c2c02000)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0xa000b02708000001600030c00549d)) (address 7 29 411494728391029079236329908 (atBits 2 (fun _ => 0x1c02)) k)) (number 13 x+2197*number 17 y),
  fun i => (if i<7 then (if i<3 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 9 12 13 1,path moves 3 11 12 9 1,4⟩ else (if i<2 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 11 12 9 1,path moves 3 9 12 13 1,4⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 1 12 0,path moves 2 5 3 12 1,-7⟩)) else (if i<5 then (if i<4 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 11 5 0,path moves 2 5 3 0 1,4⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 2 11 0,path moves 2 5 12 11 1,-7⟩) else (if i<6 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 5 11 3 0,path moves 2 9 3 1 1,4⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 1 10 0,path moves 2 11 3 10 1,-7⟩))) else (if i<10 then (if i<8 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 2 8 0,path moves 2 11 12 8 1,-7⟩ else (if i<9 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 1 7 0,path moves 3 5 3 12 1,-7⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 11 13 0,path moves 3 5 3 0 1,4⟩)) else (if i<12 then (if i<11 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 2 6 0,path moves 3 5 12 11 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 1 4 0,path moves 3 11 3 10 1,-7⟩) else (if i<13 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 2 2 0,path moves 3 11 12 8 1,-7⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 5 11 9 0,path moves 3 9 3 1 1,4⟩))))⟩

theorem verified : (List.range U13.data.n).all (rowOK 13 17 U13.data U17.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 13∣d) (t : 17∣d) : Equation d := by
  by_contra e
  exact close (U13.ready h e c) (U17.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K13Z17

namespace Oct.Shift.Lattice.Joint.K13Z19

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 13 moves (route 13 22 3 8 6 14 (atBits 16 (fun _ => 0xc020a8206030542078251420000060203020a8203c3000000000cc20d82a9c25bc203020d8204820cc206c20dc2acc20d820b4302420a8206c203c208420d8207820c020182000000000cc2084200000a820c0206030542514207820000a9c203025bc20d82048206c20cc20dc206020a82030203c300000cc200000d82acc20b430d8202420a8203c206c208420d820c020782018200000cc2000008420302030206c206c20b420b4203020a820000000006c274020a82030200000000742206c2)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0xc3db6a0407001580e000000f920)) (address 7 29 59435320633463000692532181 (atBits 3 (fun _ => 0x5040)) k)) (number 13 x+2197*number 19 y),
  fun i => (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 9 2 13 1,path moves 3 11 5 10 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 9 5 12 1,path moves 3 11 2 11 1,4⟩) else (if i<3 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 11 2 11 1,path moves 3 9 5 12 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 11 5 10 1,path moves 3 9 2 13 1,4⟩)) else (if i<6 then (if i<5 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 8 7 0,path moves 2 5 11 0 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 14 6 0,path moves 2 5 18 1 1,4⟩) else (if i<7 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 5 8 5 0,path moves 2 9 11 2 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 5 14 4 0,path moves 2 9 18 3 1,4⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 1 9 0,path moves 2 9 16 15 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 17 8 0,path moves 2 9 7 14 1,5⟩) else (if i<11 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 8 13 0,path moves 3 5 11 0 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 14 12 0,path moves 3 5 18 1 1,4⟩)) else (if i<14 then (if i<13 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 5 8 11 0,path moves 3 9 11 2 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 5 14 10 0,path moves 3 9 18 3 1,4⟩) else (if i<15 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 1 15 0,path moves 3 9 16 15 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 17 14 0,path moves 3 9 7 14 1,5⟩))))⟩

theorem verified : (List.range U13.data.n).all (rowOK 13 19 U13.data U19.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 13∣d) (t : 19∣d) : Equation d := by
  by_contra e
  exact close (U13.ready h e c) (U19.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K13Z19

namespace Oct.Shift.Lattice.Joint.K17Z19

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 17 moves (route 15 22 5 10 6 14 (atBits 16 (fun _ => 0xda820a820c0309c203c267c204830e820a820c020a820d8207828e6267c20b425c220cc30a82a8a2000000000482cee20a820b420c0203020c0209c20d820c0201a303c20a8206e309c20782084206020a820a820c020d82078267c28e420b42da820c030a8209c203c2048367c20e825c020a820cc3a882000004820000cec20a820c020b4203020c020d8209c20c0201a30a8203c206e309c20842078206020a820c0208420b4295e28e420c020a820b4208428e6295c2000000000c0203c200c20c020000000003c20c020c0200c2018201820000000003c203c2)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0x2130000000860790004500)) (address 5 23 59435320633463000692532181 (atBits 2 (fun _ => 0x24)) k)) (number 17 x+4913*number 19 y),
  fun i => (if i<5 then (if i<2 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 2 9 1,path moves 3 12 5 8 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 5 8 1,path moves 3 12 2 9 1,4⟩) else (if i<3 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 4 16 2 1,path moves 3 9 7 5 1,-2⟩ else (if i<4 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 4 7 3 1,path moves 3 9 16 4 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 16 4 1,path moves 3 4 7 3 1,-2⟩))) else (if i<7 then (if i<6 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 7 5 1,path moves 3 4 16 2 1,-2⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 8 7 0,path moves 2 3 11 0 1,4⟩) else (if i<8 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 14 6 0,path moves 2 3 18 1 1,4⟩ else (if i<9 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 8 9 0,path moves 3 3 11 0 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 14 8 0,path moves 3 3 18 1 1,4⟩))))⟩

theorem verified : (List.range U17.data.n).all (rowOK 17 19 U17.data U19.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 17∣d) (t : 19∣d) : Equation d := by
  by_contra e
  exact close (U17.ready h e c) (U19.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K17Z19

namespace Oct.Shift.Lattice.Joint.K11Z29

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 11 moves (route 17 21 7 12 7 14 (atBits 16 (fun _ => 0x12c212c2a0020c0208425e0205420f02150200000fc200001204000000000902090200001204502303c20000000001a3000006c200e300000fc20cc30000084200c206c20e4212c212c2a0020c025e020842054200000902090200005003120403c20f02150200000fc21204000000000fc20cc30000084206c200c20e420000000001a3000000e306c20000078215020e4205421502138209c207820e4215021502054209c213820f0212021202018201820000000001825003000000000b4200000b420182000050230b4200000b420000000006c200c2c5c20f02084203c2000000c206c20f02c5e203c20842)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x4004ba5b645679700a088000003005034002f8001c6f106400001d36e8c)) (address 13 47 59435320633463000692532181 (atBits 4 (fun _ => 0x40d0002200010)) k)) (number 11 x+1331*number 29 y),
  fun i => (if i<15 then (if i<7 then (if i<3 then (if i<1 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 7 21 2 1,path moves 3 10 21 8 1,-8⟩ else (if i<2 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 10 21 8 1,path moves 3 7 21 2 1,-8⟩ else ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 4 28 29 1,path moves 3 7 2 1 1,-44⟩)) else (if i<5 then (if i<4 then ⟨⟨4,-6,-3⟩,⟨1,1,-1⟩,path moves 2 4 24 7 1,path moves 3 7 23 23 1,-16⟩ else ⟨⟨4,-6,-3⟩,⟨1,1,-1⟩,path moves 2 4 9 6 1,path moves 3 7 22 21 1,-16⟩) else (if i<6 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 7 2 1 1,path moves 3 4 28 29 1,-44⟩ else ⟨⟨4,-6,3⟩,⟨1,1,1⟩,path moves 2 7 23 23 1,path moves 3 4 24 7 1,-16⟩))) else (if i<11 then (if i<9 then (if i<8 then ⟨⟨4,-6,3⟩,⟨1,1,1⟩,path moves 2 7 22 21 1,path moves 3 4 9 6 1,-16⟩ else ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 6 28 20 1,path moves 3 6 2 0 1,-44⟩) else (if i<10 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 6 2 0 1,path moves 3 6 28 20 1,-44⟩ else ⟨⟨4,-10,1⟩,⟨0,0,1⟩,path moves 0 10 10 27 0,path moves 2 7 23 4 1,-7⟩)) else (if i<13 then (if i<12 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 6 19 0,path moves 2 7 3 26 1,5⟩ else ⟨⟨4,-10,1⟩,⟨0,0,1⟩,path moves 0 10 17 28 0,path moves 2 7 22 3 1,-7⟩) else (if i<14 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 7 18 0,path moves 2 7 14 25 1,5⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 10 19 17 0,path moves 2 10 16 9 1,19⟩)))) else (if i<22 then (if i<18 then (if i<16 then ⟨⟨28,2,1⟩,⟨0,0,1⟩,path moves 0 6 10 21 0,path moves 2 4 23 28 1,-29⟩ else (if i<17 then ⟨⟨28,2,1⟩,⟨0,0,1⟩,path moves 0 6 11 23 0,path moves 2 4 22 27 1,-29⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 6 19 14 0,path moves 2 4 16 5 1,19⟩)) else (if i<20 then (if i<19 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 6 13 0,path moves 2 7 3 24 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 7 11 0,path moves 2 7 14 22 1,5⟩) else (if i<21 then ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 10 19 29 0,path moves 3 10 16 9 1,19⟩ else ⟨⟨4,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 10 15 0,path moves 3 7 23 4 1,-7⟩))) else (if i<26 then (if i<24 then (if i<23 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 6 26 0,path moves 3 7 3 26 1,5⟩ else ⟨⟨4,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 17 16 0,path moves 3 7 22 3 1,-7⟩) else (if i<25 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 7 25 0,path moves 3 7 14 25 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 6 24 0,path moves 3 7 3 24 1,5⟩)) else (if i<28 then (if i<27 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 7 22 0,path moves 3 7 14 22 1,5⟩ else ⟨⟨28,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 10 10 0,path moves 3 4 23 28 1,-29⟩) else (if i<29 then ⟨⟨28,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 11 12 0,path moves 3 4 22 27 1,-29⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 6 19 20 0,path moves 3 4 16 5 1,19⟩)))))⟩

theorem verified : (List.range U11.data.n).all (rowOK 11 29 U11.data U29.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 11∣d) (t : 29∣d) : Equation d := by
  by_contra e
  exact close (U11.ready h e c) (U29.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K11Z29

namespace Oct.Shift.Lattice.Joint.K13Z29

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 13 moves (route 13 21 3 8 7 14 (atBits 16 (fun _ => 0x602030200000fc2150211420242000000c205431202000014420e420e420542084209c2120202424b421442018209c2dae211420a8203020000048205420602000000c2000006020302000015020fc211420e420e4205420842120209c202420242000000c205430000120214424b421442018209c21142dac20a8203020000048205420000060200c212c2054205420d820d82084208420782608209c2000000000d8209c2078209c260a20000000009c20d82)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0xe05007f0901000c30a0d00b84026)) (address 7 29 411494728391029079236329908 (atBits 2 (fun _ => 0x2400)) k)) (number 13 x+2197*number 29 y),
  fun i => (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 9 24 12 1,path moves 3 11 23 11 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 9 23 13 1,path moves 3 11 24 10 1,4⟩) else (if i<3 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 11 24 10 1,path moves 3 9 23 13 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 11 23 11 1,path moves 3 9 24 12 1,4⟩)) else (if i<6 then (if i<5 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 11 7 0,path moves 2 5 9 1 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 17 6 0,path moves 2 5 22 0 1,4⟩) else (if i<7 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 5 11 5 0,path moves 2 9 9 3 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 5 17 4 0,path moves 2 9 22 2 1,4⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 6 9 0,path moves 2 9 3 15 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 7 8 0,path moves 2 9 14 14 1,5⟩) else (if i<11 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 11 13 0,path moves 3 5 9 1 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 17 12 0,path moves 3 5 22 0 1,4⟩)) else (if i<14 then (if i<13 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 5 11 11 0,path moves 3 9 9 3 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 5 17 10 0,path moves 3 9 22 2 1,4⟩) else (if i<15 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 6 15 0,path moves 3 9 3 15 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 7 14 0,path moves 3 9 14 14 1,5⟩))))⟩

theorem verified : (List.range U13.data.n).all (rowOK 13 29 U13.data U29.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 13∣d) (t : 29∣d) : Equation d := by
  by_contra e
  exact close (U13.ready h e c) (U29.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K13Z29

namespace Oct.Shift.Lattice.Joint.K17Z29

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 17 moves (route 15 21 5 10 7 14 (atBits 16 (fun _ => 0x12020602048207820fc206c2024208420c020e42150206c20fc20d8205420000138212020a82000003c20a82090206c209c203c291020842054207821502084214420fc20b4208420c020e4215020fc206c20d82120206020482078206c20fc20242054200001382120200000a8203c20a82090206c209c2910203c2084205420782150208420fc214420b4200c20fc206c213820cc21502078200c206c20fc20cc2138207821502024209020d820c021442018203c202420d82090214420c0203c2018203c2030203020000000012021202)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 3 (fun _ => 0xa00000081103)) (address 5 17 59435320633463000692532181 (atBits 1 (fun _ => 0x8)) k)) (number 17 x+4913*number 29 y),
  fun i => (if i<3 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 24 4 1,path moves 3 12 23 5 1,4⟩ else (if i<2 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 23 5 1,path moves 3 12 24 4 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 11 3 0,path moves 2 3 9 1 1,4⟩)) else (if i<4 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 17 2 0,path moves 2 3 22 0 1,4⟩ else (if i<5 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 11 5 0,path moves 3 3 9 1 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 17 4 0,path moves 3 3 22 0 1,4⟩)))⟩

theorem verified : (List.range U17.data.n).all (rowOK 17 29 U17.data U29.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 17∣d) (t : 29∣d) : Equation d := by
  by_contra e
  exact close (U17.ready h e c) (U29.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K17Z29

namespace Oct.Shift.Lattice.Joint.K19Z29

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 19 moves (route 22 21 6 14 7 14 (atBits 17 (fun i => (if i<1 then 0x721018081f840000066104b0a8f44000009c1054080000138207e101808000012c201e13e20e2a040f0209010180815040000024101508000003c205a104208000014420721000000f0400c24dc11ab08180515c20241045081c840d8206010330c138401830721045081084090209010210806040e4207e1018081f840000066104b080001478209c100f09f107150207810180824040a820a810000027040fc20000018082584000002410150800000b4201e1042080dc60aa3072102d102a059ba305a101b8c1c840aa30a8102d1016859b8396b101b08180400000000033081f852d42060101b080000000007e1033081204060209010390c10840f02cca1824082404060204210390c4a860f02 else 0x1442072100000018407824dc103008198609c200c1845081c84084235610300a2b8404820721045081b04090209010210806040fc2))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0xe5180c8cc000002023400400022824f480033ac0000200)) (address 11 37 159285769586948362636947883 (atBits 3 (fun _ => 0xe8140401)) k)) (number 19 x+6859*number 29 y),
  fun i => (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 2 24 16 1,path moves 3 5 23 15 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 2 23 17 1,path moves 3 5 24 14 1,4⟩) else (if i<3 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 5 24 14 1,path moves 3 2 23 17 1,4⟩ else (if i<4 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 5 23 15 1,path moves 3 2 24 16 1,4⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 6 11 0,path moves 2 16 3 19 1,5⟩))) else (if i<7 then (if i<6 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 7 10 0,path moves 2 16 14 18 1,5⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 8 11 9 0,path moves 2 11 9 1 1,4⟩) else (if i<8 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 8 17 8 0,path moves 2 11 22 0 1,4⟩ else (if i<9 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 14 11 7 0,path moves 2 18 9 3 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 14 17 6 0,path moves 2 18 22 2 1,4⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 6 5 0,path moves 2 7 3 13 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 7 4 0,path moves 2 7 14 12 1,5⟩) else (if i<13 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 6 19 0,path moves 3 16 3 19 1,5⟩ else (if i<14 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 7 18 0,path moves 3 16 14 18 1,5⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 8 11 17 0,path moves 3 11 9 1 1,4⟩))) else (if i<17 then (if i<16 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 8 17 16 0,path moves 3 11 22 0 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 14 11 15 0,path moves 3 18 9 3 1,4⟩) else (if i<18 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 14 17 14 0,path moves 3 18 22 2 1,4⟩ else (if i<19 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 6 13 0,path moves 3 7 3 13 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 7 12 0,path moves 3 7 14 12 1,5⟩)))))⟩

theorem verified : (List.range U19.data.n).all (rowOK 19 29 U19.data U29.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 19∣d) (t : 29∣d) : Equation d := by
  by_contra e
  exact close (U19.ready h e c) (U29.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K19Z29

namespace Oct.Shift.Lattice.Joint.K17Z31

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 17 moves (route 15 40 5 10 12 26 (atBits 17 (fun i => (if i<1 then 0x18100f0e1b04024204e105a0c00000000048102a082284084201e100c080784030204210000004840fc209c120508150409020000006080d8405420ae1000022884030208a1ad50800000602048133b080c06cec208a18000000000cc2066103909d4840d82000004208288400000481c7508108412020361000000c04000004e1033082404000006c100308000003c2018100000060403c2b7510270800000a838ab103c082d040fc2000000c080784030204e15ba08150600000781455081f84168207e10e90819840d837cc100c08168403c20ae1815080d840e421d3103f081b060cc201813e68807840b4202a10570c1c8406c2000000000288414420ae10570804840242018100c0809040482 else 0x18100f08060403c204210090800000fc209c12050812040a820000006080784030201e180c0a1b0409c2012105a0c000000000541024082284084202a101b08000015c28a210450c0604b5620000018099dc409020301b3b88000011430661000001984ea420721036080000108200000510812071d42090102108000006c203010270800000cc209010000001840d82000000f08060403c2))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 6 (fun _ => 0x1c5c82c34954401d06400000026040017864cf68d7c000000900001458e0006c016028c00085d000)) (address 13 53 411494728391029079236329908 (atBits 3 (fun _ => 0x3a18c890e9)) k)) (number 17 x+4913*number 31 y),
  fun i => (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 4 28 1,path moves 3 12 11 29 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 12 11 29 1,path moves 3 12 4 28 1,4⟩) else (if i<3 then ⟨⟨64,-30,9⟩,⟨28,60,1⟩,path moves 2 12 16 21 1,path moves 3 2 12 26 1,-8⟩ else ⟨⟨64,-30,9⟩,⟨28,60,1⟩,path moves 2 12 11 23 1,path moves 3 2 4 25 1,-8⟩)) else (if i<6 then (if i<5 then ⟨⟨64,-30,-9⟩,⟨28,60,-1⟩,path moves 2 2 12 26 1,path moves 3 12 16 21 1,-8⟩ else ⟨⟨64,-30,-9⟩,⟨28,60,-1⟩,path moves 2 2 4 25 1,path moves 3 12 11 23 1,-8⟩) else (if i<7 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 9 33 0,path moves 2 3 2 33 1,-7⟩ else ⟨⟨32,34,-7⟩,⟨3,-3,-1⟩,path moves 0 1 10 18 0,path moves 2 3 14 4 1,73⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 18 32 0,path moves 2 3 19 32 1,-7⟩ else ⟨⟨32,34,-7⟩,⟨3,-3,-1⟩,path moves 0 1 16 19 0,path moves 2 3 26 5 1,73⟩) else (if i<11 then ⟨⟨104,-26,5⟩,⟨0,-1,-5⟩,path moves 0 6 20 27 0,path moves 2 1 16 30 1,-73⟩ else ⟨⟨56,-14,-13⟩,⟨0,-1,1⟩,path moves 0 6 14 26 0,path moves 2 1 25 3 1,-55⟩)) else (if i<14 then (if i<13 then ⟨⟨56,-14,-13⟩,⟨0,-1,1⟩,path moves 0 6 16 25 0,path moves 2 1 29 2 1,-55⟩ else ⟨⟨104,-26,5⟩,⟨0,-1,-5⟩,path moves 0 6 5 24 0,path moves 2 1 4 31 1,-73⟩) else (if i<15 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 14 15 0,path moves 2 3 25 1 1,4⟩ else (if i<16 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 16 14 0,path moves 2 3 26 0 1,4⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 9 22 0,path moves 2 12 2 22 1,-7⟩))))) else (if i<25 then (if i<21 then (if i<19 then (if i<18 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 18 20 0,path moves 2 12 19 20 1,-7⟩ else ⟨⟨80,22,-7⟩,⟨9,-33,-1⟩,path moves 0 2 10 7 0,path moves 2 2 14 24 1,109⟩) else (if i<20 then ⟨⟨80,22,-7⟩,⟨9,-33,-1⟩,path moves 0 2 14 9 0,path moves 2 2 25 27 1,109⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 9 17 0,path moves 3 3 2 33 1,-7⟩)) else (if i<23 then (if i<22 then ⟨⟨32,34,7⟩,⟨3,-3,1⟩,path moves 0 1 10 30 0,path moves 3 3 14 4 1,73⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 18 16 0,path moves 3 3 19 32 1,-7⟩) else (if i<24 then ⟨⟨32,34,7⟩,⟨3,-3,1⟩,path moves 0 1 16 31 0,path moves 3 3 26 5 1,73⟩ else ⟨⟨104,-26,-5⟩,⟨0,-1,5⟩,path moves 0 6 20 13 0,path moves 3 1 16 30 1,-73⟩))) else (if i<29 then (if i<27 then (if i<26 then ⟨⟨56,-14,13⟩,⟨0,-1,-1⟩,path moves 0 6 14 12 0,path moves 3 1 25 3 1,-55⟩ else ⟨⟨56,-14,13⟩,⟨0,-1,-1⟩,path moves 0 6 16 11 0,path moves 3 1 29 2 1,-55⟩) else (if i<28 then ⟨⟨104,-26,-5⟩,⟨0,-1,5⟩,path moves 0 6 5 10 0,path moves 3 1 4 31 1,-73⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 14 29 0,path moves 3 3 25 1 1,4⟩)) else (if i<31 then (if i<30 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 16 28 0,path moves 3 3 26 0 1,4⟩ else ⟨⟨80,22,7⟩,⟨9,-33,1⟩,path moves 0 2 10 21 0,path moves 3 2 14 24 1,109⟩) else (if i<32 then ⟨⟨80,22,7⟩,⟨9,-33,1⟩,path moves 0 2 14 23 0,path moves 3 2 25 27 1,109⟩ else (if i<33 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 9 8 0,path moves 3 12 2 22 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 18 6 0,path moves 3 12 19 20 1,-7⟩))))))⟩

theorem verified : (List.range U17.data.n).all (rowOK 17 31 U17.data U31.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 17∣d) (t : 31∣d) : Equation d := by
  by_contra e
  exact close (U17.ready h e c) (U31.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K17Z31

namespace Oct.Shift.Lattice.Joint.K29Z31

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 29 moves (route 21 40 7 14 12 26 (atBits 18 (fun i => (if i<1 then 0x2d0800000570810825920800007450990020060c16820000015c200c080d820cb0d63420420815c203f0803c214908018364009234202a08e202036080302045081442057080fc20210812c2051080e4201e080f020150ce14203308084302d09e64201508054201808060204b0812c20270809c20000000000510814420570c5e4200f080fc269208018300c0c0d82030080fc2012080d821798815c303f0803c20060e720203608030303f080c020360804820000000000180805420450a72c20240804820150809020030806020000000000150806029cb8811420120809020240805420180800c20210815c2039080182021080000039080d820270800007d90803c3057080842006080e42000000842036080e420000009c200f0dde42 else (if i<2 then 0x9080b4204208120218e88168202a0d6a8202a08000004b093d220450c00c203c0809c20000168a20120c018201208018273608120202a08000002d08084203f08030202d08000005708108200f080fc21498990020060d234202a08e20200c080d820450814420420815c20000164827450801836400816820000015c20360803020cb8d636203f0815c204b080842051080782039080f020150ce1420210c0cc202d09e64202d08138203c081203739080f0201e080000021080cc2024080542048080000024080b4204508000003f0809c20150c048200000054202d08024204208120205a0863825aa080a8302a0812c2000013d020450c00c2027080f02000016882006080483006080482736080a8204808000002d08084200c080fc2 else 0x4e080b420480c0f0273908078203c080000021080cc201508090204808000002d08090200000114203f080543027080482000000542)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x6c70000005e7873160010197981248000008150006086d1cd51bd028b1)) (address 13 47 411494728391029079236329908 (atBits 3 (fun _ => 0xc492da000)) k)) (number 29 x+24389*number 31 y),
  fun i => (if i<15 then (if i<7 then (if i<3 then (if i<1 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 28 8 25 1,path moves 3 2 21 9 1,-44⟩ else (if i<2 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 28 19 24 1,path moves 3 2 28 8 1,-44⟩ else ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 2 21 9 1,path moves 3 28 8 25 1,-44⟩)) else (if i<5 then (if i<4 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 2 28 8 1,path moves 3 28 19 24 1,-44⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 24 4 20 1,path moves 3 23 11 27 1,4⟩) else (if i<6 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 24 11 21 1,path moves 3 23 4 26 1,4⟩ else ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 23 4 26 1,path moves 3 24 11 21 1,4⟩))) else (if i<11 then (if i<9 then (if i<8 then ⟨⟨4,-3,0⟩,⟨1,1,0⟩,path moves 2 23 11 27 1,path moves 3 24 4 20 1,4⟩ else ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 21 0 1,path moves 3 21 8 1 1,-8⟩) else (if i<10 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 8 1 1,path moves 3 21 21 0 1,-8⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 14 17 0,path moves 2 9 25 7 1,4⟩)) else (if i<13 then (if i<12 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 11 16 16 0,path moves 2 9 26 6 1,4⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 22 19 0,path moves 2 3 16 29 1,5⟩) else (if i<14 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 13 18 0,path moves 2 3 14 28 1,5⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 19 9 15 0,path moves 2 16 2 3 1,19⟩)))) else (if i<22 then (if i<18 then (if i<16 then ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 19 18 14 0,path moves 2 16 28 2 1,19⟩ else (if i<17 then ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 17 14 11 0,path moves 2 22 25 5 1,4⟩ else ⟨⟨2,1,-1⟩,⟨0,0,-1⟩,path moves 0 17 16 10 0,path moves 2 22 26 4 1,4⟩)) else (if i<20 then (if i<19 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 7 22 13 0,path moves 2 14 16 23 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 7 13 12 0,path moves 2 14 14 22 1,5⟩) else (if i<21 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 14 27 0,path moves 3 9 25 7 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 11 16 26 0,path moves 3 9 26 6 1,4⟩))) else (if i<26 then (if i<24 then (if i<23 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 22 29 0,path moves 3 3 16 29 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 13 28 0,path moves 3 3 14 28 1,5⟩) else (if i<25 then ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 19 9 25 0,path moves 3 16 2 3 1,19⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 19 18 24 0,path moves 3 16 28 2 1,19⟩)) else (if i<28 then (if i<27 then ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 17 14 21 0,path moves 3 22 25 5 1,4⟩ else ⟨⟨2,1,1⟩,⟨0,0,1⟩,path moves 0 17 16 20 0,path moves 3 22 26 4 1,4⟩) else (if i<29 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 7 22 23 0,path moves 3 14 16 23 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 7 13 22 0,path moves 3 14 14 22 1,5⟩)))))⟩

theorem verified : (List.range U29.data.n).all (rowOK 29 31 U29.data U31.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 29∣d) (t : 31∣d) : Equation d := by
  by_contra e
  exact close (U29.ready h e c) (U31.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K29Z31

namespace Oct.Shift.Lattice.Joint.K11Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 11 moves (route 17 26 7 12 6 16 (atBits 17 (fun i => (if i<1 then 0x3610570800000b420cc103608000007820841018082b8406c2090100000000000000a81063080000024207810030800000000000005d080000060201e181e0801840f02066104e081f8400000c01000001984000000c1c4f0809040c020d2100908000007820841018080d8415c20901000000000000007210390800000c020ae101b0800000b420cc1036080000060201e181e081e0400c2066104e081f8400000a810630800000242006103c0800000000000005d0830045542030100608318451a24de1060080304060228c10630836041b020000000000000000000000000034841742036105708000000000ba1069082b8406c2018101808000018022921000000c0403020c010000000005262 else 0x3004000006610000227c401830241030083484024207210390800000c02))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 6 (fun _ => 0x2136402628018408f04044001f2c05408d288950000078314031c8076c000000e0189c05d64c076521a650)) (address 17 59 59435320633463000692532181 (atBits 3 (fun _ => 0x304480120a022)) k)) (number 11 x+1331*number 37 y),
  fun i => (if i<20 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 7 9 35 1,path moves 3 10 33 10 1,-88⟩ else ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 7 17 32 1,path moves 3 10 1 9 1,-88⟩) else (if i<3 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 10 33 10 1,path moves 3 7 9 35 1,-88⟩ else (if i<4 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 10 1 9 1,path moves 3 7 17 32 1,-88⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 4 10 36 1,path moves 3 7 18 31 1,-16⟩))) else (if i<7 then (if i<6 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 4 18 37 1,path moves 3 7 10 30 1,-16⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 7 10 30 1,path moves 3 4 18 37 1,-16⟩) else (if i<8 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 7 18 31 1,path moves 3 4 10 36 1,-16⟩ else (if i<9 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 6 33 1 1,path moves 3 6 9 27 1,-88⟩ else ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 6 9 27 1,path moves 3 6 33 1 1,-88⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 6 17 26 1,path moves 3 6 1 0 1,-88⟩ else ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 6 1 0 1,path moves 3 6 17 26 1,-88⟩) else (if i<13 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 8 22 0,path moves 2 7 35 34 1,5⟩ else (if i<14 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 18 21 0,path moves 2 7 2 33 1,5⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 10 27 37 0,path moves 2 7 7 5 1,-2⟩))) else (if i<17 then (if i<16 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 10 30 36 0,path moves 2 7 8 4 1,-2⟩ else ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 10 1 35 0,path moves 2 10 15 11 1,-29⟩) else (if i<18 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 10 33 32 0,path moves 2 10 16 8 1,-29⟩ else (if i<19 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 6 27 31 0,path moves 2 4 7 7 1,-2⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 6 30 30 0,path moves 2 4 8 6 1,-2⟩))))) else (if i<30 then (if i<25 then (if i<22 then (if i<21 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 6 1 27 0,path moves 2 7 15 3 1,-29⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 8 13 0,path moves 2 7 35 29 1,5⟩) else (if i<23 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 18 12 0,path moves 2 7 2 28 1,5⟩ else (if i<24 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 6 33 26 0,path moves 2 7 16 2 1,-29⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 17 39 0,path moves 2 4 10 39 1,-7⟩))) else (if i<27 then (if i<26 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 15 38 0,path moves 2 4 7 38 1,-7⟩ else ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 1 23 0,path moves 3 10 15 11 1,-29⟩) else (if i<28 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 33 20 0,path moves 3 10 16 8 1,-29⟩ else (if i<29 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 8 34 0,path moves 3 7 35 34 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 18 33 0,path moves 3 7 2 33 1,5⟩)))) else (if i<35 then (if i<32 then (if i<31 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 10 27 19 0,path moves 3 7 7 5 1,-2⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 10 30 18 0,path moves 3 7 8 4 1,-2⟩) else (if i<33 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 6 1 17 0,path moves 3 7 15 3 1,-29⟩ else (if i<34 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 8 29 0,path moves 3 7 35 29 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 18 28 0,path moves 3 7 2 28 1,5⟩))) else (if i<37 then (if i<36 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 6 33 16 0,path moves 3 7 16 2 1,-29⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 6 27 15 0,path moves 3 4 7 7 1,-2⟩) else (if i<38 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 6 30 14 0,path moves 3 4 8 6 1,-2⟩ else (if i<39 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 17 25 0,path moves 3 4 10 39 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 15 24 0,path moves 3 4 7 38 1,-7⟩))))))⟩

theorem verified : (List.range U11.data.n).all (rowOK 11 37 U11.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 11∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U11.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K11Z37

namespace Oct.Shift.Lattice.Joint.K13Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 13 moves (route 13 26 3 8 6 16 (atBits 15 (fun _ => 0x6c103020c0442087e106c21984000000019820f041b08a8100c22b84630854111422404360836100001b040000c6115c22b846c08c610242108451080000482288770880000542318409083010000318400006c119820f04300854111421b040c0830110820d843f0866100000000660836100001b040000ae118c22b846c08c6102420f041b08a8100c23184570854111422404360842114420000120ae01144300001508c6102420c040000c610000330436083c10c02150445080000000318463081e103c22d0409080611b022b846308121168236040308c6115c2)))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x3a20131200100f328001800d000003ad0081420)) (address 11 31 59435320633463000692532181 (atBits 2 (fun _ => 0x8000)) k)) (number 13 x+2197*number 37 y),
  fun i => (if i<9 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 11 10 12 1,path moves 3 11 18 13 1,-16⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 11 18 13 1,path moves 3 11 10 12 1,-16⟩) else (if i<3 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 17 15 0,path moves 2 5 10 15 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 15 14 0,path moves 2 5 7 14 1,-7⟩)) else (if i<6 then (if i<5 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 9 27 13 0,path moves 2 5 7 1 1,-2⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 9 30 12 0,path moves 2 5 8 0 1,-2⟩) else (if i<7 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 17 11 0,path moves 2 11 10 11 1,-7⟩ else (if i<8 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 15 10 0,path moves 2 11 7 10 1,-7⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 8 9 0,path moves 2 9 35 17 1,5⟩)))) else (if i<13 then (if i<11 then (if i<10 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 4 18 8 0,path moves 2 9 2 16 1,5⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 17 7 0,path moves 3 5 10 15 1,-7⟩) else (if i<12 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 15 6 0,path moves 3 5 7 14 1,-7⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 9 27 5 0,path moves 3 5 7 1 1,-2⟩)) else (if i<15 then (if i<14 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 9 30 4 0,path moves 3 5 8 0 1,-2⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 17 3 0,path moves 3 11 10 11 1,-7⟩) else (if i<16 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 15 2 0,path moves 3 11 7 10 1,-7⟩ else (if i<17 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 8 17 0,path moves 3 9 35 17 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 4 18 16 0,path moves 3 9 2 16 1,5⟩)))))⟩

theorem verified : (List.range U13.data.n).all (rowOK 13 37 U13.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 13∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U13.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K13Z37

namespace Oct.Shift.Lattice.Joint.K17Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 17 moves (route 15 26 5 10 6 16 (atBits 17 (fun i => (if i<1 then 0x901000000f040f0206c103008270412c2d3410330830041082078101e082a04108208a106c081e04c7c20361033080784090207e10390b82440cc201e1030080a84084308421d08c1f84ea4203c105d081684000009c10000021041742096100c080c040c02d341033083004108203c103c082a04108208a106c08180400000901000001e04078206c103008270412c2078131f080d840cc2048100f081f840e42e0810330807840c0202a10210ce806108407e13a9080f04174205a100000270400000ba1042082584030203010300807840cc2024182a080f040f02066100f0815040483078101e0828840482066101808f4040cc20241051080c040cc206611e8882284114200c10060812040902 else 0x18040000))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 3 (fun _ => 0x686000071a0080)) (address 5 19 59435320633463000692532181 (atBits 1 (fun _ => 0x9)) k)) (number 17 x+4913*number 37 y),
  fun i => (if i<4 then (if i<2 then (if i<1 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 17 7 0,path moves 2 3 10 7 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 15 6 0,path moves 2 3 7 6 1,-7⟩) else (if i<3 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 17 5 0,path moves 2 12 10 5 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 15 4 0,path moves 2 12 7 4 1,-7⟩)) else (if i<6 then (if i<5 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 17 3 0,path moves 3 3 10 7 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 15 2 0,path moves 3 3 7 6 1,-7⟩) else (if i<7 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 17 1 0,path moves 3 12 10 5 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 15 0 0,path moves 3 12 7 4 1,-7⟩)))⟩

theorem verified : (List.range U17.data.n).all (rowOK 17 37 U17.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 17∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U17.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K17Z37

namespace Oct.Shift.Lattice.Joint.K19Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 19 moves (route 22 26 6 14 6 16 (atBits 17 (fun i => (if i<1 then 0x241000001384d6c2d64103c0bc5c40602c0e10000000000b42018100f080784078204810090806040000000003c08030403c30c0103608210609020191815080f04024204e102d083184f94204810420b0f8405630c6103c0827041a423e210360809040fc2084100c083606e002000000f0834849c8202a10060801842a82096100000000013820c6103608288415c20481018080904000004e10330804841b020ae10510b0e0409c2fdc1052081384d6c2d64103c080c05e2c2c0e10000000000b420b41012080d84030208410240809041682018101b081204108200618390c000014420961000001c8600c30a2100000000012c2066104e082104000000000570827040cc20000042082b840000 else 0x18100f080784078201210240806040000000003c0813840b420c613e50821040902c3e10158c31840f0200c100f0c30040d8204810420c0646054203c10090827041a423e31036081f840482084100c083606e022000000f0834849ca200c10150801842aa209610000013840cc2012106c08288415c2c3810270bf7441482000004e0831840d820ae10510812040602))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0xa2d500000602003369e8e001e65800005e324804c05810)) (address 11 41 411494728391029079236329908 (atBits 2 (fun _ => 0x290141)) k)) (number 19 x+6859*number 37 y),
  fun i => (if i<12 then (if i<6 then (if i<3 then (if i<1 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 11 33 5 1,path moves 3 13 9 19 1,-88⟩ else (if i<2 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 11 1 4 1,path moves 3 13 17 18 1,-88⟩ else ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 13 9 19 1,path moves 3 11 33 5 1,-88⟩)) else (if i<4 then ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 13 17 18 1,path moves 3 11 1 4 1,-88⟩ else (if i<5 then ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 2 9 21 1,path moves 3 5 33 3 1,-88⟩ else ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 2 17 20 1,path moves 3 5 1 2 1,-88⟩))) else (if i<9 then (if i<7 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 5 33 3 1,path moves 3 2 9 21 1,-88⟩ else (if i<8 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 5 1 2 1,path moves 3 2 17 20 1,-88⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 8 15 0,path moves 2 16 35 23 1,5⟩)) else (if i<10 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 18 14 0,path moves 2 16 2 22 1,5⟩ else (if i<11 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 8 1 21 0,path moves 2 13 15 1 1,-29⟩ else ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 8 33 20 0,path moves 2 13 16 0 1,-29⟩)))) else (if i<18 then (if i<15 then (if i<13 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 14 1 19 0,path moves 2 18 15 7 1,-29⟩ else (if i<14 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 14 33 18 0,path moves 2 18 16 6 1,-29⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 8 9 0,path moves 2 7 35 17 1,5⟩)) else (if i<16 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 18 8 0,path moves 2 7 2 16 1,5⟩ else (if i<17 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 8 23 0,path moves 3 16 35 23 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 18 22 0,path moves 3 16 2 22 1,5⟩))) else (if i<21 then (if i<19 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 8 1 13 0,path moves 3 13 15 1 1,-29⟩ else (if i<20 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 8 33 12 0,path moves 3 13 16 0 1,-29⟩ else ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 14 1 11 0,path moves 3 18 15 7 1,-29⟩)) else (if i<22 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 14 33 10 0,path moves 3 18 16 6 1,-29⟩ else (if i<23 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 8 17 0,path moves 3 7 35 17 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 18 16 0,path moves 3 7 2 16 1,5⟩)))))⟩

theorem verified : (List.range U19.data.n).all (rowOK 19 37 U19.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 19∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U19.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K19Z37

namespace Oct.Shift.Lattice.Joint.K29Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 29 moves (route 21 26 7 14 6 16 (atBits 18 (fun i => (if i<1 then 0x1b080f0202d081382060080302066080fc2054081b02b7e8c09c4069080d8205d08090203c081b0206908138204508114202708000000000180204508a94206c08054206c0812c202408018200c080302b710803020510980420420807820030806020090809020570805420660815c2054080c02054080000000000fc203608120206c0809c203c0806c202d08138206008030202a0c03022fc08090201b080f020090809c200c080182066080fc2054081b0202712df83069080d8205d08090205408150200608018200f0803c200308e0c205a09790203c0806c23838800c25e488168201b080f0204b08018205a0c0f0206c0812020060812c203c081683048081b0205708144205d081982060080b420510815c206608174202d081802 else 0x3c081b0206908138204508114202708000000000180204508a96206c08054204b081b0202408018200c080302b7108030205109804201e0810820030806020090809020570805420660815c2030081502054080000000000fc202a0c03022fc88090203c0806c20090809c200c08018203608120206c0809c2))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 3 (fun _ => 0xec5c0000006001)) (address 5 19 59435320633463000692532181 (atBits 1 (fun _ => 0x8)) k)) (number 29 x+24389*number 37 y),
  fun i => (if i<4 then (if i<2 then (if i<1 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 8 3 0,path moves 2 3 35 7 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 18 2 0,path moves 2 3 2 6 1,5⟩) else (if i<3 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 7 8 1 0,path moves 2 14 35 5 1,5⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 7 18 0 0,path moves 2 14 2 4 1,5⟩)) else (if i<6 then (if i<5 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 8 7 0,path moves 3 3 35 7 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 18 6 0,path moves 3 3 2 6 1,5⟩) else (if i<7 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 7 8 5 0,path moves 3 14 35 5 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 7 18 4 0,path moves 3 14 2 4 1,5⟩)))⟩

theorem verified : (List.range U29.data.n).all (rowOK 29 37 U29.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 29∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U29.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K29Z37

namespace Oct.Shift.Lattice.Joint.K31Z37

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 31 moves (route 40 26 12 26 6 16 (atBits 18 (fun i => (if i<1 then 0x248c07820360800c201b8c138206008024205709930200c0c09029ee080a8300f081f0203c8c07a30000009c203f8c02420000006c203c8c12c2c3a0c06c231a08138200908090203308138200c0809c203f0800000420800000480a4c4301b8c19823040c0323c40096d82b29081a4202a0c1a4200608000000000168200308120202a08174205a080e430480800c205d080a820390c168200000000003f0800c2042080602000000000003080fc20180810823f8880302683880b4206008138200c08fe0202d09a0c204e08180205d080d8365f8c15c20240802420360c17420570997c30090809023e388078200308180304808054201e08f8c20600c00c201508120203c09b2e20090800000000311026cb080f02000000242386080000 else (if i<2 then 0x9ee080a8300f081f02c3a0c06c231a88138202408024203308138200c0809c203c8c07a30000009c2009080fe30000006c203c8c12c203f0800000420800009310c120201b8c19823040c0323c40096d82b29081a42069080a8300608000000000168206008174200000120205a080e42000000f02057080b420120808422f60802420390b02c22990809e40690960420330809c305d080fc302190060303c0c03c20510800c200f081b02b1708138201808108206c081742015080d8200000a58202d08090235008138305a080c0232808000001b0800000600800000600b0e0203c09b042018096b8200308168205709990204e08180204508440204b080a8204e08090203c0995420510b0a429f708000000000214202a080d8202a081a42 else 0x120808422f6880242c0b880e422998809e4069096062060081742000001202039081682000000f02057080b4200f081b02b1708138204208060206c081742015080d820330809c305d080fc30180c086403c0c03c20510800c200000a5a202d08090204e0cd42205a080c0232808000000308168205709990206008138204508442204b080a8201b080000060080000c3888180203c09b042018096ba204e08090203c099542c298814429f708000000000214202a080d8202a081a4201e0809230360800c201b8c1382060080242057099302024080303)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 6 (fun _ => 0x111982da05754385f38001049674a8d924d0800000000000137141623c08000006c478720000000c)) (address 17 53 411494728391029079236329908 (atBits 3 (fun _ => 0xc013dc444008)) k)) (number 31 x+29791*number 37 y),
  fun i => (if i<18 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 21 33 3 1,path moves 3 23 9 33 1,-88⟩ else ⟨⟨32,6,3⟩,⟨-1,5,1⟩,path moves 2 21 1 2 1,path moves 3 23 17 32 1,-88⟩) else (if i<3 then ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 23 9 33 1,path moves 3 21 33 3 1,-88⟩ else ⟨⟨32,6,-3⟩,⟨-1,5,-1⟩,path moves 2 23 17 32 1,path moves 3 21 1 2 1,-88⟩)) else (if i<6 then (if i<5 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 26 10 34 1,path moves 3 29 18 27 1,-16⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 26 18 35 1,path moves 3 29 10 26 1,-16⟩) else (if i<7 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 29 10 26 1,path moves 3 26 18 35 1,-16⟩ else (if i<8 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 29 18 27 1,path moves 3 26 10 34 1,-16⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 22 8 15 0,path moves 2 16 35 29 1,5⟩)))) else (if i<13 then (if i<11 then (if i<10 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 22 18 14 0,path moves 2 16 2 28 1,5⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 9 17 31 0,path moves 2 2 10 31 1,-7⟩) else (if i<12 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 9 15 30 0,path moves 2 2 7 30 1,-7⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 20 27 35 0,path moves 2 12 7 5 1,-2⟩)) else (if i<15 then (if i<14 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 20 30 34 0,path moves 2 12 8 4 1,-2⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 13 8 9 0,path moves 2 14 35 23 1,5⟩) else (if i<16 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 13 18 8 0,path moves 2 14 2 22 1,5⟩ else (if i<17 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 18 17 25 0,path moves 2 19 10 25 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 18 15 24 0,path moves 2 19 7 24 1,-7⟩))))) else (if i<27 then (if i<22 then (if i<20 then (if i<19 then ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 21 1 33 0,path moves 2 3 15 1 1,-29⟩ else ⟨⟨40,-10,1⟩,⟨0,0,1⟩,path moves 0 21 33 32 0,path moves 2 3 16 0 1,-29⟩) else (if i<21 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 5 27 27 0,path moves 2 11 7 7 1,-2⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 5 30 26 0,path moves 2 11 8 6 1,-2⟩)) else (if i<24 then (if i<23 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 22 8 29 0,path moves 3 16 35 29 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 22 18 28 0,path moves 3 16 2 28 1,5⟩) else (if i<25 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 9 17 17 0,path moves 3 2 10 31 1,-7⟩ else (if i<26 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 9 15 16 0,path moves 3 2 7 30 1,-7⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 20 27 21 0,path moves 3 12 7 5 1,-2⟩)))) else (if i<31 then (if i<29 then (if i<28 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 20 30 20 0,path moves 3 12 8 4 1,-2⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 13 8 23 0,path moves 3 14 35 23 1,5⟩) else (if i<30 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 13 18 22 0,path moves 3 14 2 22 1,5⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 18 17 11 0,path moves 3 19 10 25 1,-7⟩)) else (if i<33 then (if i<32 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 18 15 10 0,path moves 3 19 7 24 1,-7⟩ else ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 21 1 19 0,path moves 3 3 15 1 1,-29⟩) else (if i<34 then ⟨⟨40,-10,-1⟩,⟨0,0,-1⟩,path moves 0 21 33 18 0,path moves 3 3 16 0 1,-29⟩ else (if i<35 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 5 27 13 0,path moves 3 11 7 7 1,-2⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 5 30 12 0,path moves 3 11 8 6 1,-2⟩))))))⟩

theorem verified : (List.range U31.data.n).all (rowOK 31 37 U31.data U37.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 31∣d) (t : 37∣d) : Equation d := by
  by_contra e
  exact close (U31.ready h e c) (U37.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K31Z37

namespace Oct.Shift.Lattice.Joint.K13Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 13 moves (route 13 40 3 8 16 28 (atBits 17 (fun i => (if i<1 then 0x1210030a91840000060106a08330418020661000000304092308a10270810c6114200000570831840000084103f080c0415020481c88083784bc820ae105b082584138203c1078082704120205a103c08078406020ba100000300400000ae104e0812460000078102d0824041742018105e0828841502000001b0c9684138200610090a918400000d4103008330418020661006080000092304e10450810c611420ae1000003184000007e103f08090404828cf14670815040a820de186f0d228491620000000026e0537220f0103008348411420f0104e0816840f020ba100c08168400000ea101b0c0f04056306010780822841a4209c1078081e040b42018105d0800000b420361875080ac60782 else 0x841018081f84150291110240c3784bc820b6105708258413820ae10248c2704000005a103c08240417420bc100c082884150203c104e083c041202078102d0807840602000005d0830040000000012d080d861382))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x13100005000769960000110000003880048080046c83ca9)) (address 11 37 59435320633463000692532181 (atBits 3 (fun _ => 0x6a44001)) k)) (number 13 x+2197*number 41 y),
  fun i => (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨8,6,3⟩,⟨-1,1,1⟩,path moves 2 9 14 1 1,path moves 3 11 7 14 1,-40⟩ else ⟨⟨8,6,-3⟩,⟨-1,1,-1⟩,path moves 2 11 7 14 1,path moves 3 9 14 1 1,-40⟩) else (if i<3 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 11 1 15 1,path moves 3 11 23 16 1,-16⟩ else (if i<4 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 11 23 16 1,path moves 3 11 1 15 1,-16⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 16 18 0,path moves 2 5 15 18 1,-7⟩))) else (if i<7 then (if i<6 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 11 2 17 0,path moves 2 5 24 17 1,-7⟩ else ⟨⟨16,-10,1⟩,⟨0,0,1⟩,path moves 0 11 7 9 0,path moves 2 5 28 0 1,-5⟩) else (if i<8 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 9 19 16 0,path moves 2 5 32 3 1,-2⟩ else (if i<9 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 9 6 15 0,path moves 2 5 21 2 1,-2⟩ else ⟨⟨32,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 28 6 0,path moves 2 9 14 19 1,-31⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 16 13 0,path moves 2 11 15 13 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 5 2 12 0,path moves 2 11 24 12 1,-7⟩) else (if i<13 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 16 11 0,path moves 3 5 15 18 1,-7⟩ else (if i<14 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 11 2 10 0,path moves 3 5 24 17 1,-7⟩ else ⟨⟨16,-10,-1⟩,⟨0,0,-1⟩,path moves 0 11 7 19 0,path moves 3 5 28 0 1,-5⟩))) else (if i<17 then (if i<16 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 9 19 8 0,path moves 3 5 32 3 1,-2⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 9 6 7 0,path moves 3 5 21 2 1,-2⟩) else (if i<18 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 16 5 0,path moves 3 11 15 13 1,-7⟩ else (if i<19 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 5 2 4 0,path moves 3 11 24 12 1,-7⟩ else ⟨⟨32,-2,1⟩,⟨0,0,1⟩,path moves 0 5 28 14 0,path moves 3 9 14 19 1,-31⟩)))))⟩

theorem verified : (List.range U13.data.n).all (rowOK 13 41 U13.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 13∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U13.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K13Z41

namespace Oct.Shift.Lattice.Joint.K17Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 17 moves (route 15 40 5 10 16 28 (atBits 17 (fun i => (if i<1 then 0x8aa100f0cb60415c2060104508138418c207210000025840000012101e081504b5423ac10690c2d04fac20b41088082106174207e100f0825841b020de10510f5304144308410090bb90418c204e1033082d040f02090105d080c0400c20ae1000002404000006610090892c441c2b75159c0822840c0209c103908198402420961075080a84078201210330883c44942b3915ba0818041142072104e0804840cc20ea104b080f040542000000000300419820de101208f4040d8200610630830041c839641050083784608200000000033041802024106f081b047a220c610030839061802946104108c1441bc20b4105a0818040c0209010480836041b020c61063081e040f0201e100f0819840cc2 else 0x8ab116c08078615c208a103008138418c20000039082584000004e159c88b604168206010450c120414420da104e083a8406c2012102a080f04b5620d219d6882d04fac2110105a082106174207e104b0807841b020a2186f0b5304144301210420bb90418c204e105a0819840f020ba1048080c0400c20000057082404000004e116c0ace04168208a1830081204144209c106d083a8406c2))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0x20304b00051a00069007800)) (address 7 23 91168820372061328240398403 (atBits 1 (fun _ => 0x5)) k)) (number 17 x+4913*number 41 y),
  fun i => (if i<6 then (if i<3 then (if i<1 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 4 2 0 1,path moves 3 9 16 3 1,-2⟩ else (if i<2 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 4 16 1 1,path moves 3 9 2 2 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 2 2 1,path moves 3 4 16 1 1,-2⟩)) else (if i<4 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 16 3 1,path moves 3 4 2 0 1,-2⟩ else (if i<5 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 16 11 0,path moves 2 3 15 11 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 1 2 10 0,path moves 2 3 24 10 1,-7⟩))) else (if i<9 then (if i<7 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 16 9 0,path moves 2 12 15 9 1,-7⟩ else (if i<8 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 2 2 8 0,path moves 2 12 24 8 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 16 7 0,path moves 3 3 15 11 1,-7⟩)) else (if i<10 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 1 2 6 0,path moves 3 3 24 10 1,-7⟩ else (if i<11 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 16 5 0,path moves 3 12 15 9 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 2 2 4 0,path moves 3 12 24 8 1,-7⟩))))⟩

theorem verified : (List.range U17.data.n).all (rowOK 17 41 U17.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 17∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U17.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K17Z41

namespace Oct.Shift.Lattice.Joint.K19Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 19 moves (route 22 40 6 14 16 28 (atBits 18 (fun i => (if i<1 then 0x330c18c277208084208b0812c201508120206c086a020030c1142063080cc205a0809c204b080b420420800000360818020480803c20480da9c2063090fc25510c1d828410c0f0200000000000990138203308032304e081682009900d820420807820540806c20038c1e0200000000004e08026400c8c0cc205a08138203608026401e08108201b0815020780800e30180809c200308150205408000000c081a420570c00000060817420660804820630801820270806020540800c20000015020690803020000015c305d0801820120819820060818c200c080a820270808420030c03c40330818c202d0812c2000000a8305c8805421b288198202a0803020210809c200f1000c3063080cc204b080b4202a0c0000015081702066086c82 else (if i<2 then 0x360802420090814444d6880fc200c081d4269e881a420090811420060c0782009081e0206308174200000d5a205d08018206608018201508000001208198206c0800c31a80811420330818c205a0809c202d0812c204208000005a086a021a80c0000063080cc377208084204b0822c20150812020360812020600803c26a7881203063090fc20760954638410c0f0202d0870c200c0800c206910150265308180203c08174203908db83012080cc2012081b0204e0816820330809c2009080d8200908144405d08048203308144205a0987c301b08054203608024205d0816824d608030203f081d4206909a78200908114201e080183009081e0206308000005d08d58200608174206608018200000054201208198205a086a031a8080000 else 0x2d0803021c30800c2054081a4465388180205d080f0203908dba305d080cc201208144261f0c168201b080542009080d8205d081682012080482033081b0205a0813820330809c2)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x40201000028c0e501606900903cd1000e060008)) (address 11 31 59435320633463000692532181 (atBits 2 (fun _ => 0x220000)) k)) (number 19 x+6859*number 41 y),
  fun i => (if i<9 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨58,-18,9⟩,⟨16,52,1⟩,path moves 2 11 7 3 1,path moves 3 13 14 0 1,-44⟩ else ⟨⟨58,-18,-9⟩,⟨16,52,-1⟩,path moves 2 13 14 0 1,path moves 3 11 7 3 1,-44⟩) else (if i<3 then ⟨⟨26,-24,9⟩,⟨-4,-4,1⟩,path moves 2 2 23 17 1,path moves 3 5 24 15 1,-44⟩ else ⟨⟨34,30,3⟩,⟨7,-8,1⟩,path moves 2 2 21 16 1,path moves 3 5 28 1 1,-188⟩)) else (if i<6 then (if i<5 then ⟨⟨26,-24,-9⟩,⟨-4,-4,-1⟩,path moves 2 5 24 15 1,path moves 3 2 23 17 1,-44⟩ else ⟨⟨34,30,-3⟩,⟨7,-8,-1⟩,path moves 2 5 28 1 1,path moves 3 2 21 16 1,-188⟩) else (if i<7 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 16 2 6 1,path moves 3 7 16 9 1,-2⟩ else (if i<8 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 16 16 7 1,path moves 3 7 2 8 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 7 2 8 1,path moves 3 16 16 7 1,-2⟩)))) else (if i<13 then (if i<11 then (if i<10 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 7 16 9 1,path moves 3 16 2 6 1,-2⟩ else ⟨⟨22,-16,-11⟩,⟨-15,-20,-1⟩,path moves 0 8 16 12 0,path moves 2 11 15 2 1,-17⟩) else (if i<12 then ⟨⟨86,10,5⟩,⟨-4,34,1⟩,path moves 0 8 28 17 0,path moves 2 13 14 14 1,-91⟩ else ⟨⟨50,-2,11⟩,⟨0,5,1⟩,path moves 0 14 2 10 0,path moves 2 18 23 5 1,-37⟩)) else (if i<15 then (if i<14 then ⟨⟨2,-32,5⟩,⟨-2,0,1⟩,path moves 0 14 7 14 0,path moves 2 18 21 4 1,-35⟩ else ⟨⟨86,10,-5⟩,⟨-4,34,-1⟩,path moves 0 8 28 13 0,path moves 3 13 14 14 1,-91⟩) else (if i<16 then ⟨⟨22,-16,11⟩,⟨-15,-20,1⟩,path moves 0 8 16 16 0,path moves 3 11 15 2 1,-17⟩ else (if i<17 then ⟨⟨50,-2,-11⟩,⟨0,5,-1⟩,path moves 0 14 2 15 0,path moves 3 18 23 5 1,-37⟩ else ⟨⟨2,-32,-5⟩,⟨-2,0,-1⟩,path moves 0 14 7 11 0,path moves 3 18 21 4 1,-35⟩)))))⟩

theorem verified : (List.range U19.data.n).all (rowOK 19 41 U19.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 19∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U19.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K19Z41

namespace Oct.Shift.Lattice.Joint.K29Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 29 moves (route 21 40 7 14 16 28 (atBits 18 (fun i => (if i<1 then 0xc080b42cb5080d8200c0803c2280080fc207808114200908168205a080e42054080c020630818c200000000001208048200c08030206c081b0206008180205d0817420420810820540813821f7880b4201e08150204e08030202d0803020330807820630812c205a0c174204e08150202d087dc205408078200c08138200c080b4201e080cc204b0818c205d081683036083d420330812c202108150202d080d8202d0c0cc205408018206f080c0204b0806020f5880d8204b080cc2054080842036080b42033080b43006081502030081bc20180812c21048818c22098809020060817430150800000720a0c02075081e020210817c2000009a4206308410202408824205d0c0182000000542830881c82078081d4205f880842adf080000 else (if i<2 then 0x4e080fc229b08150204b0cd0620000012c2009081803000001682072081442033081d429e6881e020780812020240806020690c048302a080782054080d8204e080302b5908048202d080302cb5080d8200f08150201e080a8200c08cb2205a08024200c080b42039080e4300c08a00200f080fc2045081e02009081682039081682054080c0206f081c820330814420270a81c206309a2c206c0c09c20480803c202d0809c2030080d82353080f0205a0c0c020720800c20540812c204e08a6c203f0815023410812c30000012c20600c0242000001682072080cc2051081d420780a79820780812020180809020690c048300f080782054080a8232c08030205a08024202d080302039080e4302a08150201e080d8200c081382b59080482 else 0x6f080cc2072081442a078809c206309a2c2027081b030480803c202d080c02027080d8203c08d4e205a0c0c02003081c820540812c2)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 4 (fun _ => 0x60198000000240050300007)) (address 5 23 411494728391029079236329908 (atBits 2 (fun _ => 0x42)) k)) (number 29 x+24389*number 41 y),
  fun i => (if i<5 then (if i<2 then (if i<1 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 28 7 9 1,path moves 3 2 31 5 1,-44⟩ else ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 28 9 8 1,path moves 3 2 29 4 1,-44⟩) else (if i<3 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 2 31 5 1,path moves 3 28 7 9 1,-44⟩ else (if i<4 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 2 29 4 1,path moves 3 28 9 8 1,-44⟩ else ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 5 0 1,path moves 3 21 11 1 1,-8⟩))) else (if i<7 then (if i<6 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 11 1 1,path moves 3 21 5 0 1,-8⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 19 37 7 0,path moves 2 16 40 3 1,19⟩) else (if i<8 then ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 19 33 6 0,path moves 2 16 28 2 1,19⟩ else (if i<9 then ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 19 37 9 0,path moves 3 16 40 3 1,19⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 19 33 8 0,path moves 3 16 28 2 1,19⟩))))⟩

theorem verified : (List.range U29.data.n).all (rowOK 29 41 U29.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 29∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U29.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K29Z41

namespace Oct.Shift.Lattice.Joint.K31Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 31 moves (route 40 40 12 26 16 28 (atBits 18 (fun i => (if i<2 then (if i<1 then 0x21083d42042080b420750803c20000010820360816820690814420b3881c820270800000f588084202d08108200f081d4204208000005a080d82051081a42072082cc20000009c200f0980a220388000004208048305a080b420180812c2000000fc200908030203f0c17426020803c20000080c20120c108202d08168204b08060203f08000000c08024205d080fc30428c350300000000001e08092300000168203c0800c404b080d8206608180205a0800000d48c10a30000000000248c078205a080000003100f020360812c20600819820000016820660802420631086020720a9cc20570ab4028f98a272355d080fc20630a2722b8a081bc30090819822188818c4a73881c823860815c289c0e3e4203f09576289c0818c206f0cb302 else 0x6c0804a30278c03c206c0804820000000000000000000750812c2069080cc2039080e42000001082012080e4205a080b4206c0800000181012c2dae0c11427d308048204208000002d0aaec2a5e081bc204b08060200000018304e0806c2063080e4204e081e02000001c8200908000000000000027108b38200c08174204208138206309ca82072083f4205a080b420c88809c200608084203c0818c2a978803e405d08150204508090205d08120302d080902027083202021080182063080f0200f92a5c20540817420240811420480c1742024080b426290c15c2048080c0403f08060200c0ab8830270800c2000001502000000000000001b02057084283030101202018080fc2ae28c03020030809c205408000000000000006c080000) else (if i<3 then 0x4e0818c201b080e42078081382000001c820000002420000000002710803022ce08174204e08108206309ca820fd081c8205a080b42000000f020000011420330a77c300000000087e0c1502d810c06020480818c2a3a081b029df0c0cc2a3a080cc20540c174201b0807a40600c0fc30180818c202d92b883c2e0816820270800c203308048201808af0203f08150301890030203f081d42003083ac201e0803c2030080e4204b0806c23500a83c30300803020510a30c202d098403066081d4200f080cc20120810820300811420360800000660800000750803c207508084204208048200001c78205a080d82000000cc3256080782a58080b4204b080cc201509c3c20480818020780c0542021080cc2024081d420368c07a30510800c2 else (if i<4 then 0x9df0c0cc20000000000540a1fa3d810c0602018080fc22bc08150300c08062403f081d420eb0800c201e0803c20600c060203f0c18c2ae28c0b64c2e0816820030809c20330804820300812c20390806c2a0f0cd4220300803028c388144202d098403075081d4200f08084201208108200001c782036081682000000cc30660803c2075080cc2042080482030081142000000d820660800002560a962201e080b420330812c201509c3c20600812020780c0542021080902033081d4201e8c0da30510800c20128c1b020278c03c206c0800000120800000000000000750812c2033081a42039080e427d3881082012080000abb880b42a5e881bc20180812c2000000183000000482042080e4202d08168206c08000004b080604dae0c1142 else 0x480a8ea2063081b020330a77c3a3a880cc205d08150301b0807a400000000003c081142))))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 6 (fun _ => 0x31afd0002f80390178fe00003303b400f00d806808b4ea80307d89c08003c00c9014c85024307dd346654d00000000294e000d6fa8a18466cba177f72d7804a96c1588)) (address 23 89 59435320633463000692532181 (atBits 5 (fun _ => 0x28600546010408188202880308003)) k)) (number 31 x+29791*number 41 y),
  fun i => (if i<32 then (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 21 31 7 1,path moves 3 8 7 59 1,-44⟩ else ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 21 29 6 1,path moves 3 8 9 58 1,-44⟩) else (if i<3 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 5 4 1,path moves 3 8 11 15 1,-8⟩ else ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 21 11 5 1,path moves 3 8 5 14 1,-8⟩)) else (if i<6 then (if i<5 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 8 7 59 1,path moves 3 21 31 7 1,-44⟩ else ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 8 9 58 1,path moves 3 21 29 6 1,-44⟩) else (if i<7 then ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 8 5 14 1,path moves 3 21 11 5 1,-8⟩ else ⟨⟨22,-9,0⟩,⟨-2,-5,0⟩,path moves 2 8 11 15 1,path moves 3 21 5 4 1,-8⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨⟨8,6,-3⟩,⟨-1,1,-1⟩,path moves 2 16 7 55 1,path moves 3 12 14 19 1,-40⟩ else ⟨⟨52,-69,-6⟩,⟨4,3,0⟩,path moves 2 16 11 53 1,path moves 3 12 5 16 1,-172⟩) else (if i<11 then ⟨⟨8,6,3⟩,⟨-1,1,1⟩,path moves 2 12 14 19 1,path moves 3 16 7 55 1,-40⟩ else ⟨⟨52,-69,6⟩,⟨4,3,0⟩,path moves 2 12 5 16 1,path moves 3 16 11 53 1,-172⟩)) else (if i<14 then (if i<13 then ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 28 31 3 1,path moves 3 19 7 47 1,-44⟩ else ⟨⟨16,3,-3⟩,⟨1,-5,0⟩,path moves 2 28 29 2 1,path moves 3 19 9 45 1,-44⟩) else (if i<15 then ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 19 7 47 1,path moves 3 28 31 3 1,-44⟩ else ⟨⟨16,3,3⟩,⟨1,-5,0⟩,path moves 2 19 9 45 1,path moves 3 28 29 2 1,-44⟩)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then ⟨⟨2,-39,-21⟩,⟨-19,-1,0⟩,path moves 2 26 7 61 1,path moves 3 29 31 9 1,-152⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 26 1 60 1,path moves 3 29 23 49 1,-16⟩) else (if i<19 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 26 23 63 1,path moves 3 29 1 48 1,-16⟩ else ⟨⟨8,6,-3⟩,⟨-1,1,-1⟩,path moves 2 26 7 62 1,path moves 3 29 14 8 1,-40⟩)) else (if i<22 then (if i<21 then ⟨⟨2,-39,21⟩,⟨-19,-1,0⟩,path moves 2 29 31 9 1,path moves 3 26 7 61 1,-152⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 29 1 48 1,path moves 3 26 23 63 1,-16⟩) else (if i<23 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 29 23 49 1,path moves 3 26 1 60 1,-16⟩ else ⟨⟨8,6,3⟩,⟨-1,1,1⟩,path moves 2 29 14 8 1,path moves 3 26 7 62 1,-40⟩))) else (if i<28 then (if i<26 then (if i<25 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 9 16 57 0,path moves 2 2 15 57 1,-7⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 9 37 37 0,path moves 2 2 40 13 1,19⟩) else (if i<27 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 9 2 56 0,path moves 2 2 24 56 1,-7⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 9 33 36 0,path moves 2 2 28 12 1,19⟩)) else (if i<30 then (if i<29 then ⟨⟨116,13,20⟩,⟨-1,9,0⟩,path moves 0 20 37 41 0,path moves 2 16 40 52 1,-109⟩ else ⟨⟨32,-2,-1⟩,⟨0,0,-1⟩,path moves 0 20 28 42 0,path moves 2 16 14 54 1,-31⟩) else (if i<31 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 20 19 63 0,path moves 2 12 32 18 1,-2⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 20 6 60 0,path moves 2 12 21 17 1,-2⟩))))) else (if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i<33 then ⟨⟨14,7,-25⟩,⟨0,-7,-2⟩,path moves 0 10 27 32 0,path moves 2 14 29 11 1,46⟩ else ⟨⟨98,49,11⟩,⟨0,-2,9⟩,path moves 0 10 27 33 0,path moves 2 14 9 50 1,136⟩) else (if i<35 then ⟨⟨32,-2,-1⟩,⟨0,0,-1⟩,path moves 0 10 28 35 0,path moves 2 14 14 51 1,-31⟩ else ⟨⟨16,-10,1⟩,⟨0,0,1⟩,path moves 0 10 7 34 0,path moves 2 14 28 10 1,-5⟩)) else (if i<38 then (if i<37 then ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 18 37 27 0,path moves 2 28 40 1 1,19⟩ else ⟨⟨14,7,2⟩,⟨0,1,-3⟩,path moves 0 18 33 25 0,path moves 2 28 28 0 1,19⟩) else (if i<39 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 18 16 46 0,path moves 2 19 15 46 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 18 2 44 0,path moves 2 19 24 44 1,-7⟩))) else (if i<44 then (if i<42 then (if i<41 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 5 19 49 0,path moves 2 11 32 22 1,-2⟩ else ⟨⟨4,-43,-20⟩,⟨11,1,0⟩,path moves 0 5 33 28 0,path moves 2 11 28 20 1,19⟩) else (if i<43 then ⟨⟨16,-10,1⟩,⟨0,0,1⟩,path moves 0 5 7 29 0,path moves 2 11 28 23 1,-5⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 5 6 48 0,path moves 2 11 21 21 1,-2⟩)) else (if i<46 then (if i<45 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 9 16 39 0,path moves 3 2 15 57 1,-7⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 9 37 59 0,path moves 3 2 40 13 1,19⟩) else (if i<47 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 9 2 38 0,path moves 3 2 24 56 1,-7⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 9 33 58 0,path moves 3 2 28 12 1,19⟩)))) else (if i<56 then (if i<52 then (if i<50 then (if i<49 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 20 19 43 0,path moves 3 12 32 18 1,-2⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 20 6 40 0,path moves 3 12 21 17 1,-2⟩) else (if i<51 then ⟨⟨116,13,-20⟩,⟨-1,9,0⟩,path moves 0 20 37 61 0,path moves 3 16 40 52 1,-109⟩ else ⟨⟨32,-2,1⟩,⟨0,0,1⟩,path moves 0 20 28 62 0,path moves 3 16 14 54 1,-31⟩)) else (if i<54 then (if i<53 then ⟨⟨98,49,-11⟩,⟨0,-2,-9⟩,path moves 0 10 27 52 0,path moves 3 14 9 50 1,136⟩ else ⟨⟨14,7,25⟩,⟨0,-7,2⟩,path moves 0 10 27 53 0,path moves 3 14 29 11 1,46⟩) else (if i<55 then ⟨⟨32,-2,1⟩,⟨0,0,1⟩,path moves 0 10 28 55 0,path moves 3 14 14 51 1,-31⟩ else ⟨⟨16,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 7 54 0,path moves 3 14 28 10 1,-5⟩))) else (if i<60 then (if i<58 then (if i<57 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 18 16 26 0,path moves 3 19 15 46 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 18 2 24 0,path moves 3 19 24 44 1,-7⟩) else (if i<59 then ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 18 37 47 0,path moves 3 28 40 1 1,19⟩ else ⟨⟨14,7,-2⟩,⟨0,-1,-4⟩,path moves 0 18 33 45 0,path moves 3 28 28 0 1,19⟩)) else (if i<62 then (if i<61 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 5 19 31 0,path moves 3 11 32 22 1,-2⟩ else ⟨⟨4,-43,20⟩,⟨11,1,0⟩,path moves 0 5 33 50 0,path moves 3 11 28 20 1,19⟩) else (if i<63 then ⟨⟨16,-10,-1⟩,⟨0,0,-1⟩,path moves 0 5 7 51 0,path moves 3 11 28 23 1,-5⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 5 6 30 0,path moves 3 11 21 21 1,-2⟩))))))⟩

theorem verified : (List.range U31.data.n).all (rowOK 31 41 U31.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 31∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U31.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K31Z41

namespace Oct.Shift.Lattice.Joint.K37Z41

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 37 moves (route 26 40 6 16 16 28 (atBits 18 (fun i => (if i<1 then 0x2a08120203f080b42027084542066080cc2066080482c8f081e02021081b0203f081742045081b0202d080b4202408060303c080fc2416080e4206f0803c20630800c2015080fc2021081c820540812020210b1702cb38812c20360818c2003080e42000000000da9080542072080842048081502c5c88084204b0b2cc2063080d820390800c20000000000150b6a6203c0818c205d0818c2006080e420180800c20360813a30330991e201b0815c206f0b69a2063080f0206308174203908018200308060204e8c0d82647080cc20570806c2da6081bc20420812020330808420330c0c020630b2c020660806020660809c30d4880302042080302048081082021080cc2030080cc344c0818c20180819820270c198200c08350200c081082 else (if i<2 then 0x3084c0201208024303f08078206c080c02048080a8203f080b421150809c2066080cc20660b23e2012081e0206c08084203f08174206c08114202d080b42024080f020180c0fc20390905a206f0803c20030818c2015080fc20180c084200f0810820570806230480803c2066080b4203f081143009081202057081a43054081b020210b7dc20570800000600800000000012c200c098b0204e0809030660800000630aa08200908060293b0809c30690806c204508090203c081d4200f08000001208000004b080cc2030080782063080a82024080c020660806230060806c2003080c02033080b4202a0818c20248c06c2018081982036081682000001bc20330807823fe080182ea10800001300800c201208024303f081b0201e080c02 else 0x180c03c20210810820188c15c20480803c202d08198203f0811430090815c2048081a4306c0815020210b7de20000015c206008000000000030204b098b220240c1382066080000a828818c200908060293b881a420270c06c202408114203c081d420000003c2012080000003080cc2030080b42063080a820248c06c206608060203608168204b080c0203308078202a0818c2024080c020188c19820060806c2000000cc206f08078200608ffa2ea1080000)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x2000900006001af50200001c0008e364cab0000090628)) (address 11 37 411494728391029079236329908 (atBits 2 (fun _ => 0x84c00)) k)) (number 37 x+50653*number 41 y),
  fun i => (if i<10 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 10 1 12 1,path moves 3 18 23 17 1,-16⟩ else ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 10 23 13 1,path moves 3 18 1 16 1,-16⟩) else (if i<3 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 18 1 16 1,path moves 3 10 23 13 1,-16⟩ else (if i<4 then ⟨⟨2,3,0⟩,⟨-1,1,0⟩,path moves 2 18 23 17 1,path moves 3 10 1 12 1,-16⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 27 19 17 0,path moves 2 7 32 3 1,-2⟩))) else (if i<7 then (if i<6 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 27 6 16 0,path moves 2 7 21 2 1,-2⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 17 16 19 0,path moves 2 10 15 19 1,-7⟩) else (if i<8 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 17 2 18 0,path moves 2 10 24 18 1,-7⟩ else (if i<9 then ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 30 19 13 0,path moves 2 8 32 1 1,-2⟩ else ⟨⟨4,-1,1⟩,⟨0,0,1⟩,path moves 0 30 6 12 0,path moves 2 8 21 0 1,-2⟩)))) else (if i<15 then (if i<12 then (if i<11 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 15 16 15 0,path moves 2 7 15 15 1,-7⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 15 2 14 0,path moves 2 7 24 14 1,-7⟩) else (if i<13 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 27 19 9 0,path moves 3 7 32 3 1,-2⟩ else (if i<14 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 27 6 8 0,path moves 3 7 21 2 1,-2⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 17 16 11 0,path moves 3 10 15 19 1,-7⟩))) else (if i<17 then (if i<16 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 17 2 10 0,path moves 3 10 24 18 1,-7⟩ else ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 30 19 5 0,path moves 3 8 32 1 1,-2⟩) else (if i<18 then ⟨⟨4,-1,-1⟩,⟨0,0,-1⟩,path moves 0 30 6 4 0,path moves 3 8 21 0 1,-2⟩ else (if i<19 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 15 16 7 0,path moves 3 7 15 15 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 15 2 6 0,path moves 3 7 24 14 1,-7⟩)))))⟩

theorem verified : (List.range U37.data.n).all (rowOK 37 41 U37.data U41.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 37∣d) (t : 41∣d) : Equation d := by
  by_contra e
  exact close (U37.ready h e c) (U41.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K37Z41

namespace Oct.Shift.Lattice.Joint.K11Z43

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 11 moves (route 17 46 7 12 10 28 (atBits 17 (fun i => (if i<1 then 0x98c6c8801a30ba104e081c8400000b41027080c461a42048103608030406020901030081e0403e3006105a0830041682036103c08108419825ec1036083c04d6422d41021081e0417420f61128086284174201f201b08034806e304e100000064610820ea10068c094609c201210000000001ec207e104014000000000de12e10804840a823b211eb8892c41a4200000000170c41bc2054100908f58476620d211250834841a4202410120818040c02018100c082a041502072104e080c4609c200c103608000018c201f183c0827040e4204e10188c1b0401820c61000001e0403e30b4101b083304bd826b2116a08120418020f61928080d8416825ed106608b544d6620c010240894441ec3 else 0x192853cc268f18120816880cc20541000001f8456230ba10000016841c8202a185d0859c60b820ba103908270400000b410188c13841a420481006081b04060209010300807c60f02006105a08c148138203718158c1e0809c2000002708018425c300c100608180401820131800006c8801a301f2006900d8406e304e100c8c000010820ea10128c034609c20121000003d84000007e104014300406c20b4103c081084bda20cc1036083c045aa26b31021081e041742251107b0862c4174264a13470e7984048205a202a081984000007e105d08ac06000005a1072082e840543166182e08c10806e309c10158c1e08000004e1027080184018212e18060818040182))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0x135680048940f02813000c03b00005001048000016e44062)) (address 13 41 337912880829889265855560405 (atBits 2 (fun _ => 0x508318)) k)) (number 11 x+1331*number 43 y),
  fun i => (if i<11 then (if i<5 then (if i<2 then (if i<1 then ⟨⟨4,-6,-3⟩,⟨1,1,-1⟩,path moves 2 4 29 1 1,path moves 3 7 14 15 1,-16⟩ else ⟨⟨4,-6,3⟩,⟨1,1,1⟩,path moves 2 7 14 15 1,path moves 3 4 29 1 1,-16⟩) else (if i<3 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 13 2 1,path moves 3 3 25 5 1,-2⟩ else (if i<4 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 9 25 3 1,path moves 3 3 13 4 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 3 13 4 1,path moves 3 9 25 3 1,-2⟩))) else (if i<8 then (if i<6 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 3 25 5 1,path moves 3 9 13 2 1,-2⟩ else (if i<7 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 12 11 0,path moves 2 7 16 18 1,5⟩ else ⟨⟨4,-10,1⟩,⟨0,0,1⟩,path moves 0 10 41 19 0,path moves 2 7 14 0 1,-7⟩)) else (if i<9 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 10 2 10 0,path moves 2 7 23 17 1,5⟩ else (if i<10 then ⟨⟨28,2,1⟩,⟨0,0,1⟩,path moves 0 6 31 15 0,path moves 2 4 29 19 1,-29⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 12 8 0,path moves 2 7 16 16 1,5⟩)))) else (if i<16 then (if i<13 then (if i<12 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 6 2 6 0,path moves 2 7 23 14 1,5⟩ else ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 9 21 0,path moves 2 4 1 21 1,-7⟩) else (if i<14 then ⟨⟨8,-2,-1⟩,⟨0,0,-1⟩,path moves 0 4 17 20 0,path moves 2 4 24 20 1,-7⟩ else (if i<15 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 12 18 0,path moves 3 7 16 18 1,5⟩ else ⟨⟨4,-10,-1⟩,⟨0,0,-1⟩,path moves 0 10 41 9 0,path moves 3 7 14 0 1,-7⟩))) else (if i<19 then (if i<17 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 10 2 17 0,path moves 3 7 23 17 1,5⟩ else (if i<18 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 12 16 0,path moves 3 7 16 16 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 2 14 0,path moves 3 7 23 14 1,5⟩)) else (if i<20 then ⟨⟨28,2,-1⟩,⟨0,0,-1⟩,path moves 0 6 31 7 0,path moves 3 4 29 19 1,-29⟩ else (if i<21 then ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 9 13 0,path moves 3 4 1 21 1,-7⟩ else ⟨⟨8,-2,1⟩,⟨0,0,1⟩,path moves 0 4 17 12 0,path moves 3 4 24 20 1,-7⟩)))))⟩

theorem verified : (List.range U11.data.n).all (rowOK 11 43 U11.data U43.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 11∣d) (t : 43∣d) : Equation d := by
  by_contra e
  exact close (U11.ready h e c) (U43.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K11Z43

namespace Oct.Shift.Lattice.Joint.K19Z43

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := (if i<2 then (if i<1 then ⟨⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩ else ⟨⟨1,9,0⟩,⟨-1,0,0⟩,⟨0,0,-3⟩⟩) else (if i<3 then ⟨⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩ else ⟨⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩))

def program := decode 19 moves (route 22 46 6 14 10 28 (atBits 18 (fun i => (if i<1 then 0x2408018501b0800c20188c0182033081ec202d900f0203608090203c08024203c080e4205d081803054081382009080d83027083f420180c1503060081f820570812c2051081f8206c0817420390c0cc20780c024204e08f88268e096d020fd088682021964e8201e9415c200f0942420780803c20060813820330800000300c138267908060207e08814200c0a4942000000182018081c82000000000042081b02042080e4200f0800c205d0800c200000000006c0810820390810820030803c200308174200f0812c200f901a4224290092307b080cc2012081f8404b0803c20690803e40248c9084033081ec207e10048203908174250988024225d896d2206c08d0621eb8812c205d080e420090942425b4089742341081b0204b087ac2 else (if i<2 then 0x5d080cc20780c138200908f88268e083f425b4888682021964e820570807a500f09426203c08174203908180305408024204e080d830270806030fd081503060081f8204b0815c2051081f8207808018200f081382033080c03000001382679081f8201808814200c0a4942006080000018081c8205d0a2a8206908048207208000001508ff4205a080782063088d42027080242000000603063080c020270804838920803c20150810824fd0c15c307e084002000001ec2057081e0205d0800c40000015420000224820120c16820120c1b02042081982691080e42042081f823170e4f4200308174214f0c0000000000cc205d081c8201208108506008048206c0c3c4400000180232b10d1c22b9101c820000000005830c1802009080e42 else 0x5d081a428aa08048207208054200000ff4205a0818c201e088d420270802420180c0000063080c020000004838920816820120c108206c081982691081082039081f823178e4f4205d0800c214f8c00000270a24820120c03c2015093f630420815c307e080000100081ec2057081e02003101742000001542000001742033081c8201208180204214048206c0c00000f110180232b10d1e207208ae440000000005830c0242060080e420240806c20061400c20188c0cc2006081ec202d900f02024080d8203c08024206c080e43)))))

def hints : Hints := ⟨fun x y => (fun k => (atBits 5 (fun _ => 0xe00000d55f734662c2ec00020048480c9400050126346742b60)) (address 11 43 59435320633463000692532181 (atBits 4 (fun _ => 0x40812011004)) k)) (number 19 x+6859*number 43 y),
  fun i => (if i<14 then (if i<7 then (if i<3 then (if i<1 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 16 13 0 1,path moves 3 7 25 3 1,-2⟩ else (if i<2 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 16 25 1 1,path moves 3 7 13 2 1,-2⟩ else ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 7 13 2 1,path moves 3 16 25 1 1,-2⟩)) else (if i<5 then (if i<4 then ⟨⟨1,0,0⟩,⟨1,0,0⟩,path moves 2 7 25 3 1,path moves 3 16 13 0 1,-2⟩ else ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 12 15 0,path moves 2 16 16 27 1,5⟩) else (if i<6 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 1 2 14 0,path moves 2 16 23 26 1,5⟩ else ⟨⟨14,7,-1⟩,⟨0,0,-1⟩,path moves 0 4 1 11 0,path moves 2 13 22 19 1,22⟩))) else (if i<10 then (if i<8 then ⟨⟨20,-5,2⟩,⟨0,-1,-2⟩,path moves 0 4 6 23 0,path moves 2 13 5 18 1,-13⟩ else (if i<9 then ⟨⟨20,-5,2⟩,⟨0,-1,-2⟩,path moves 0 4 4 22 0,path moves 2 13 10 21 1,-13⟩ else ⟨⟨14,7,-1⟩,⟨0,0,-1⟩,path moves 0 4 24 10 0,path moves 2 13 11 20 1,22⟩)) else (if i<12 then (if i<11 then ⟨⟨14,7,-1⟩,⟨0,0,-1⟩,path moves 0 9 1 9 0,path moves 2 16 22 22 1,22⟩ else ⟨⟨14,7,-1⟩,⟨0,0,-1⟩,path moves 0 9 24 6 0,path moves 2 16 11 23 1,22⟩) else (if i<13 then ⟨⟨20,-5,2⟩,⟨0,-1,-2⟩,path moves 0 9 6 20 0,path moves 2 7 5 24 1,-13⟩ else ⟨⟨20,-5,2⟩,⟨0,-1,-2⟩,path moves 0 9 4 19 0,path moves 2 7 10 25 1,-13⟩)))) else (if i<21 then (if i<17 then (if i<15 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 12 5 0,path moves 2 7 16 17 1,5⟩ else (if i<16 then ⟨⟨4,2,1⟩,⟨0,0,1⟩,path moves 0 17 2 4 0,path moves 2 7 23 16 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 12 27 0,path moves 3 16 16 27 1,5⟩)) else (if i<19 then (if i<18 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 1 2 26 0,path moves 3 16 23 26 1,5⟩ else ⟨⟨14,7,1⟩,⟨0,0,1⟩,path moves 0 4 1 25 0,path moves 3 13 22 19 1,22⟩) else (if i<20 then ⟨⟨20,-5,-2⟩,⟨0,1,-3⟩,path moves 0 4 6 13 0,path moves 3 13 5 18 1,-13⟩ else ⟨⟨20,-5,-2⟩,⟨0,1,-3⟩,path moves 0 4 4 12 0,path moves 3 13 10 21 1,-13⟩))) else (if i<24 then (if i<22 then ⟨⟨14,7,1⟩,⟨0,0,1⟩,path moves 0 4 24 24 0,path moves 3 13 11 20 1,22⟩ else (if i<23 then ⟨⟨20,-5,-2⟩,⟨0,1,-3⟩,path moves 0 9 6 8 0,path moves 3 7 5 24 1,-13⟩ else ⟨⟨20,-5,-2⟩,⟨0,1,-3⟩,path moves 0 9 4 7 0,path moves 3 7 10 25 1,-13⟩)) else (if i<26 then (if i<25 then ⟨⟨14,7,1⟩,⟨0,0,1⟩,path moves 0 9 1 21 0,path moves 3 16 22 22 1,22⟩ else ⟨⟨14,7,1⟩,⟨0,0,1⟩,path moves 0 9 24 18 0,path moves 3 16 11 23 1,22⟩) else (if i<27 then ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 12 17 0,path moves 3 7 16 17 1,5⟩ else ⟨⟨4,2,-1⟩,⟨0,0,-1⟩,path moves 0 17 2 16 0,path moves 3 7 23 16 1,5⟩)))))⟩

theorem verified : (List.range U19.data.n).all (rowOK 19 43 U19.data U43.data program hints)=true := by decide +kernel

theorem resolves {d : ℕ} (h : Eligible d) (c : 19∣d) (t : 43∣d) : Equation d := by
  by_contra e
  exact close (U19.ready h e c) (U43.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K19Z43
