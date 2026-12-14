import Terminus

/-!
# Decoding the hints

All decoding and indexing operations are ordinary total functions.
The proof never assumes that a table is a perfect hash or that the
transcribed matrices or indices are correct.
-/

namespace Oct.Shift.Lattice

def atBits (width : ℕ) (src : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((src (i/128)) >>> (width*(i%128)))%(2^width)

def address (a b s : ℕ) (offsets : ℕ → ℕ) (key : ℕ) : ℕ :=
  ((key*s%(2^89-1)) + offsets (key%a))%b

def number (q : ℕ) (v : V) : ℕ := v.x.toNat+q*(v.y.toNat+q*v.z.toNat)

def unpack (q k : ℕ) : Site :=
  let t := k/3
  ⟨k%3,⟨(t%q:ℕ),(t/q%q:ℕ),(t/q/q%q:ℕ)⟩⟩

def readTable (q n : ℕ) (data : ℕ → ℕ) : Table := ⟨n,fun i => unpack q (data i)⟩

def readStage (q : ℕ) (T : Table) (steps : ℕ → M) (w : ℕ) (r : ℕ → ℕ) : Stage :=
  ⟨T,fun c => ((r (number q c.v)) >>> (w*c.i))%(2^w),
   fun a => ⟨steps (a%4),(a/4:ℕ)⟩⟩

def readArm (moves inverses : ℕ → M) (h v : ℕ) : Arm :=
  ⟨moves (v%65536),inverses (v%65536),v/65536%3,(v/196608%h:ℕ),v/196608/h⟩

def readHint (q data : ℕ) : PickRow :=
  ⟨data%4,data/4%4,(data/16%q:ℕ),data/16/q⟩

def readPairs (moves inverses : ℕ → M) (h q n : ℕ)
    (arms hints : ℕ → ℕ) (i : ℕ) : Pairing :=
  ⟨readArm moves inverses h (arms (i*2)),readArm moves inverses h (arms (i*2+1)),
    fun j k => readHint q (hints ((i*n+j)*n+k))⟩

def readBins (h : ℕ) (slots entries : ℕ → ℕ) (s : Site) : List ℕ :=
  let t := slots (3*number h s.v+s.i)
  (List.range (t%65536)).map fun i => entries (t/65536+i)

end Oct.Shift.Lattice
