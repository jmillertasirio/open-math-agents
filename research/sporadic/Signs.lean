import Mathlib

/-!
# Simultaneous pentagonal and hexagonal signs

This is a variant of the sign argument from my A287616 proof (PR #284393)
and the proof in research/ordinary. The underlying norm and primitive
seed are the same as in the latter. The first and last coordinates
are interchanged. Here the free sign is the heptagonal coordinate x.

For y ≡ 1 mod 6 and z ≡ 1 mod 4 we need y ≤ 1 and z ≤ 1, giving ordinary
indices (1−y)/6 and (1−z)/4. We track the projective ratios x/y and z/y.
The proof passes through four moduli. The last stage uses forced moves,
including cycles with denominator divisible only by three.
-/

namespace HexMix.Signs

/- ## Vectors, row matrices and the legal image test -/

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

def V.zero : V := ⟨0,0,0⟩

def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩
def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

def pair (u v : V) : ℤ := 3*u.x*v.x + 5*u.y*v.y + 15*u.z*v.z

def Q (u : V) : ℤ := pair u u

def V.matches (r s : V) (m : ℤ) : Bool :=
  decide ((r.x-s.x)%m = 0) && decide ((r.y-s.y)%m = 0) && decide ((r.z-s.z)%m = 0)

def legal (A B : M) : Bool :=
  decide (Q A.c₁ = Q B.c₁) && decide (Q A.c₂ = Q B.c₂) &&
  decide (Q A.c₃ = Q B.c₃) && decide (pair A.c₁ A.c₂ = pair B.c₁ B.c₂) &&
  decide (pair A.c₁ A.c₃ = pair B.c₁ B.c₃) &&
  decide (pair A.c₂ A.c₃ = pair B.c₂ B.c₃) &&
  decide ((6^24 : ℤ) % B.det = 0) &&
  B.u.matches A.u 2 && B.v.matches A.v 6 && B.w.matches A.w 4

def frame (q i j : ℕ) : M :=
  ⟨⟨i,q,0⟩, ⟨1,0,0⟩, ⟨j,0,q⟩⟩

def digit (a : ℕ) : ℤ := (↑(a%8192) : ℤ) - 4096

def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 13), digit (a >>> 26)⟩

def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 39), readV (a >>> 78)⟩

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

def getM (book : ℕ) (A : M) (data : ℕ) : M :=
  let key := (book >>> (130*(data%4096))) % (2^130)
  let d : ℤ := ↑(key%8192 : ℕ)
  let B := (readM (key >>> 13)).mul A
  ⟨B.u.quot d,B.v.quot d,B.w.quot d⟩

/-
## The finite checker

A bit at (i/4)*(q/2)+j/2 means that the normalized pair (i,j) is
impossible in a counterexample. The coordinates satisfy i ≡ 1 mod 4,
j ≡ 1 mod 2. Each new modulus replaces the mask with a tiled copy,
whose rows are checked against the old mask.

Records start with the two residues in 19 bits. The next four bits
give the number of sign pairs, or zero for a projection. Rational
matrices are indexed by 12 bits. For sign trees, leaves give a width
followed by the multipliers of the current path in reverse order.
-/

def index (q i j : ℕ) : ℕ := i/4*(q/2)+j/2

def writer (bits q i j : ℕ) : ℕ := bits ||| (1 <<< index q i j)

def blocked (bits q i j : ℕ) : Bool := bits.testBit (index q i j)

def normal (q i : ℕ) : ℕ := if i%4 = 1 then i else q-i

def permitted (bits q r s : ℕ) (a b : ℤ) : Bool :=
  let i := (a % (q : ℤ)).toNat
  let j := (b % (q : ℤ)).toNat
  blocked bits q (normal q i) j || (decide (i = r) && decide (j = s))

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def project (bits q r s : ℕ) (B : M) (a b k : ℤ) (m n : ℕ) : Bool :=
  let H := B.u.sub (B.v.scale a)
  let K := B.w.sub (B.v.scale b)
  let c := H.z - k*H.y
  let d := K.z - k*K.y
  decide (0 < m) && decide (0 < n) &&
  decide (H.x % (q : ℤ) = 0) && decide (K.x % (q : ℤ) = 0) &&
  decide ((H.y*m) % (q : ℤ) = 0) && decide ((K.y*m) % (q : ℤ) = 0) &&
  decide ((c*n) % (q : ℤ) = 0) && decide ((d*n) % (q : ℤ) = 0) &&
  every (fun i => every (fun j =>
    permitted bits q r s (a+H.y*i+c*j) (b+K.y*i+d*j)) n) m

def jump (bits q r s : ℕ) (B : M) (data : ℕ) : Bool :=
  project bits q r s B (data%2048 : ℕ) ((data >>> 11)%2048 : ℕ)
    ((data >>> 22)%1024 : ℕ) ((data >>> 32)%1024) ((data >>> 42)%1024)

def combine (w : ℕ) : List V → ℕ → V
  | [], _ => V.zero
  | h::t, a => (h.scale (a%(2^w) : ℕ)).add (combine w t (a >>> w))

def choosePair (pairs : List M) (path : List V) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, data =>
    if data%16 = 0 then
      let w := (data >>> 4)%32+1
      let a := data >>> 9
      if path.length > 0 ∧ a%(2^w) > 0 ∧ combine w path a = V.zero then
        some (a >>> (w*path.length))
      else none
    else
      match pairs[data%16-1]? with
      | none => none
      | some B =>
        match choosePair pairs (B.v::path) f (data >>> 4) with
        | none => none
        | some next => choosePair pairs (B.w::path) f next

def gather (book : ℕ) (A : M) : ℕ → List M → ℕ → Option ℕ
  | 0, P, data => choosePair P [] 10 data
  | n+1, P, data =>
    let B := getM book A data
    if legal A B then gather book A n (B::P) (data >>> 12)
    else none

def sweep (book bits q : ℕ) (A : M) (data : ℕ) : Option ℕ :=
  let tail := data >>> 4
  if data%16 = 0 then
    let B := getM book A tail
    if legal A B && jump bits q q q B (tail >>> 12) then some (tail >>> 64)
    else none
  else gather book A (data%16) [] tail

def batch (book q : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, bits, _ => some bits
  | n+1, bits, data =>
    let i := data%512*4+1
    let j := (data >>> 9)%1024*2+1
    if i < q ∧ j < q then
      match sweep book bits q (frame q i j) (data >>> 19) with
      | some t => batch book q n (writer bits q i j) t
      | none => none
    else none

/- ## The norm, primitivity and residue classes survive legal images -/

def Primitive (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1

structure Point (n : ℕ) (x : V) : Prop where
  norm : Q x = 120*(n : ℤ)+47
  prim : Primitive x
  odd : x.x%2 = 1
  mid : x.y%6 = 1
  last : x.z%4 = 1

def Failure (n : ℕ) : Prop := ∀ x, Point n x → 1 < x.y ∨ 1 < x.z

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_sub (A B : M) (t : V) : (A.sub B).ev t = (A.ev t).sub (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.sub, V.sub, V.dot] <;> ring

theorem ev_id (t : V) : ident.ev t = t := by
  apply V.ext <;> simp [ident, M.ev, V.dot]

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t = r.dot t - s.dot t := by
  simp only [V.sub, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

theorem matches_dot {r s : V} {m : ℤ} (t : V) (h : V.matches r s m = true) :
    r.dot t % m = s.dot t % m := by
  simp only [V.matches, Bool.and_eq_true, decide_eq_true_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have e : m ∣ r.dot t - s.dot t := by
    rw [← dot_sub]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _) (dvd_mul_of_dvd_left h.1.2 _))
      (dvd_mul_of_dvd_left h.2 _)
  exact (Int.modEq_iff_dvd.mpr e).symm

theorem expand (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2 * (pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q, pair, M.ev, V.dot, M.c₁, M.c₂, M.c₃]
  ring

def M.adj (A : M) : M :=
  ⟨A.c₂.cross A.c₃, A.c₃.cross A.c₁, A.c₁.cross A.c₂⟩

theorem adjugate (A : M) (t : V) : A.adj.ev (A.ev t) = t.scale A.det := by
  apply V.ext <;> simp only [V.scale, M.det, M.adj, M.ev, V.dot, V.cross, M.c₁, M.c₂, M.c₃] <;> ring

theorem remove_sixes {m t : ℤ} {n : ℕ} (h : m ∣ 120*(n : ℤ)+47) (k : ℕ) :
    m ∣ t*6^k → m ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    apply ih
    rw [show t * 6^k = t * 6^(k+1) * (20*(n : ℤ)+8) - (120*(n : ℤ)+47) * (t*6^k) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left h _)

theorem preserve {A B : M} {t : V} {n : ℕ} (e : legal A B = true)
    (h : Point n (A.ev t)) : Point n (B.ev t) := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,d⟩,a⟩,b⟩,c⟩
  have hn := h.norm
  rw [expand, e1,e2,e3,e4,e5,e6, ← expand] at hn
  refine ⟨hn, ?_, (matches_dot t a).trans h.odd, (matches_dot t b).trans h.mid,
    (matches_dot t c).trans h.last⟩
  intro m x y z
  have hm : m ∣ 120*(n : ℤ)+47 := by
    rw [← hn]
    exact dot_of_dvd ⟨3*(B.ev t).x,5*(B.ev t).y,15*(B.ev t).z⟩ x y z
  have hd := Int.dvd_iff_emod_eq_zero.mpr d
  have ex : m ∣ (t.scale B.det).x := by
    rw [← adjugate]; exact dot_of_dvd B.adj.u x y z
  have ey : m ∣ (t.scale B.det).y := by
    rw [← adjugate]; exact dot_of_dvd B.adj.v x y z
  have ez : m ∣ (t.scale B.det).z := by
    rw [← adjugate]; exact dot_of_dvd B.adj.w x y z
  have hx := remove_sixes (t := t.x) hm 24 (dvd_trans ex (mul_dvd_mul_left t.x hd))
  have hy := remove_sixes (t := t.y) hm 24 (dvd_trans ey (mul_dvd_mul_left t.y hd))
  have hz := remove_sixes (t := t.z) hm 24 (dvd_trans ez (mul_dvd_mul_left t.z hd))
  exact h.prim m (dot_of_dvd A.u hx hy hz) (dot_of_dvd A.v hx hy hz)
    (dot_of_dvd A.w hx hy hz)

/- ## The invariant and projective coordinates -/

def Level (q : ℕ) : Prop := q = 144 ∨ q = 288 ∨ q = 864 ∨ q = 1728

def Cell (q i j : ℕ) : Prop := Level q ∧ i < q ∧ j < q ∧ i%4 = 1 ∧ j%2 = 1

def Above (q i j : ℕ) (x : V) : Prop :=
  x.x ≡ i*x.y [ZMOD (q : ℤ)] ∧ x.z ≡ j*x.y [ZMOD (q : ℤ)]

def Excluded (n q i j : ℕ) : Prop := ∀ x, Point n x → Above q i j x → False

def Valid (n q bits : ℕ) : Prop :=
  ∀ i j, Cell q i j → bits.testBit (index q i j) = true → Excluded n q i j

theorem empty (n q : ℕ) : Valid n q 0 := by
  intro i j _ e
  simp at e

theorem index_inj {q i j a b : ℕ} (c : Cell q i j) (d : Cell q a b)
    (e : index q i j = index q a b) : i = a ∧ j = b := by
  rcases c with ⟨h,l,t,u,v⟩
  rcases d with ⟨_,f,m,w,z⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [index] at e <;> omega

theorem record {n bits q i j : ℕ} (h : Valid n q bits) (c : Cell q i j)
    (k : Excluded n q i j) : Valid n q (writer bits q i j) := by
  intro a b d t
  simp only [writer, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with t|t
  · exact h a b d t
  · obtain ⟨rfl,rfl⟩ := index_inj c d t
    exact k

theorem asFrame {q i j : ℕ} {x : V} (e : Above q i j x) :
    ∃ t, x = (frame q i j).ev t ∧ t.x = x.y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp e.2.symm
  refine ⟨⟨x.y,a,b⟩, ?_, rfl⟩
  apply V.ext <;> simp [frame,M.ev,V.dot] <;> omega

theorem odd_ratios {n q i j : ℕ} {x : V} (g : Level q) (p : Point n x) (a : Above q i j x) :
    i%2 = 1 ∧ j%2 = 1 := by
  have k : (2 : ℤ) ∣ q := by rcases g with t|t|t|t <;> rw [t] <;> decide
  have m : x.y ≡ 1 [ZMOD 2] := by
    have h := p.mid
    change x.y % 2 = 1 % 2
    omega
  have r := (a.1.of_dvd k).trans (m.mul_left _)
  have s := (a.2.of_dvd k).trans (m.mul_left _)
  rw [mul_one] at r s
  have f := p.odd
  have u := p.last
  unfold Int.ModEq at r s
  omega

theorem flip {n : ℕ} {x : V} (h : Point n x) : Point n ⟨-x.x,x.y,x.z⟩ := by
  refine ⟨?_,?_,?_,h.mid,h.last⟩
  · simpa [Q,pair] using h.norm
  · intro m ex ey ez
    exact h.prim m (by simpa using ex) ey ez
  · have := h.odd; dsimp; omega

theorem notBlocked {n bits q i j : ℕ} {x : V}
    (h : Valid n q bits) (g : Level q) (i0 : i < q) (j0 : j < q)
    (p : Point n x) (a : Above q i j x) :
    Cell q (normal q i) j ∧ blocked bits q (normal q i) j ≠ true := by
  obtain ⟨hi,hj⟩ := odd_ratios g p a
  have c : Cell q (normal q i) j := by
    refine ⟨g,?_,j0,?_,hj⟩ <;> unfold normal <;> split <;> rcases g with h|h|h|h <;> omega
  refine ⟨c, fun z => ?_⟩
  have no := h _ _ c z
  unfold normal at no
  split at no
  · exact no x p a
  · apply no _ (flip p)
    refine ⟨?_, a.2⟩
    rw [Int.ofNat_sub i0.le]
    apply a.1.neg.trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨x.y, by ring⟩

theorem unit_six {q : ℕ} {v : ℤ} (d : (q : ℤ) ∣ 46656) (h : v%6 = 1) :
    ∃ r : ℤ, v*r ≡ 1 [ZMOD (q : ℤ)] := by
  let a := v/6
  have e : v = 1 + 6*a := by dsimp [a]; omega
  refine ⟨1 - 6*a + (6*a)^2 - (6*a)^3 + (6*a)^4 - (6*a)^5, Int.modEq_iff_dvd.mpr ?_⟩
  apply dvd_trans d
  exact ⟨a^6, by rw [e]; ring⟩

theorem Level.pos {q : ℕ} (g : Level q) : 0 < (q : ℤ) := by
  rcases g with t|t|t|t <;> rw [t] <;> decide

theorem Level.div {q : ℕ} (g : Level q) : (q : ℤ) ∣ 46656 := by
  rcases g with t|t|t|t <;> rw [t] <;> decide

theorem reduced (z : ℤ) {q : ℕ} (h : 0 < (q : ℤ)) :
    (z % (q : ℤ)).toNat < q ∧ z ≡ ↑(z % (q : ℤ)).toNat [ZMOD (q : ℤ)] := by
  have r := Int.emod_nonneg z h.ne'
  refine ⟨by have := Int.emod_lt_of_pos z h; omega, ?_⟩
  rw [Int.toNat_of_nonneg r]
  exact (Int.mod_modEq _ _).symm

theorem residue {q : ℕ} (h : 0 < (q : ℤ)) (d : (q : ℤ) ∣ 46656)
    {v : ℤ} (m : v%6 = 1) (x : ℤ) :
    ∃ i : ℕ, i < q ∧ x ≡ i*v [ZMOD (q : ℤ)] := by
  obtain ⟨r,t⟩ := unit_six d m
  obtain ⟨l,e⟩ := reduced (r*x) h
  refine ⟨_,l,?_⟩
  apply Int.ModEq.trans _ (e.mul_right v)
  convert (t.symm.mul_right x) using 1 <;> ring

/-
## Images on a lattice

For rows U, V, W subtract a multiple of V from U and from W to make
the first entries vanish modulo q. The remaining two columns give a
pair of generators for all possible projections relative to the origin.
We may subtract k times the first generator from the second, to shorten
the enumeration. The checker verifies periods for both generators.
-/

theorem every_get {f : ℕ → Bool} {n : ℕ} (e : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at e
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact e.1
    · exact ih e.2 i h

theorem coeff {q m i : ℕ} {x y v r : ℤ}
    (e : (x*m) % (q : ℤ) = 0)
    (unit : v*r ≡ 1 [ZMOD (q : ℤ)]) (rem : r*y ≡ (i : ℤ) [ZMOD (m : ℤ)]) :
    x*y ≡ x*i*v [ZMOD (q : ℤ)] := by
  have k := Int.dvd_iff_emod_eq_zero.mpr e
  have f : x*(r*y) ≡ x*i [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd k (Int.ModEq.mul_left' rem)
  apply Int.ModEq.trans _ (f.mul_right v)
  convert unit.symm.mul_right (x*y) using 1 <;> ring

theorem project_row {q m l i j : ℕ} {k a r : ℤ} {R S t : V}
    (u : S.dot t*r ≡ 1 [ZMOD (q : ℤ)])
    (p : r*(t.y+k*t.z) ≡ i [ZMOD (m : ℤ)])
    (w : r*t.z ≡ j [ZMOD (l : ℤ)])
    (H : V) (eq : H = R.sub (S.scale a))
    (h : H.x % (q : ℤ) = 0)
    (b : (H.y*m) % (q : ℤ) = 0)
    (c : ((H.z-k*H.y)*l) % (q : ℤ) = 0) :
    R.dot t ≡ (a + H.y*i + (H.z-k*H.y)*j)*S.dot t [ZMOD (q : ℤ)] := by
  have u₁ := coeff b u p
  have u₂ := coeff c u w
  have u₀ : H.x*t.x ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr h) _)
  have z := ((u₀.add u₁).add u₂).add_left (a*S.dot t)
  convert z using 1
  · rw [eq]; simp only [V.dot,V.sub,V.scale]; ring
  · ring

theorem permitted_sound {n bits q i j : ℕ} {x : V} {a b : ℤ}
    (h : Valid n q bits) (g : Level q) (p : Point n x)
    (z : permitted bits q i j a b = true)
    (e₁ : x.x ≡ a*x.y [ZMOD (q : ℤ)]) (e₂ : x.z ≡ b*x.y [ZMOD (q : ℤ)]) :
    i < q ∧ Above q i j x := by
  obtain ⟨h₁,r₁⟩ := reduced a g.pos
  obtain ⟨h₂,r₂⟩ := reduced b g.pos
  have hx : Above q (a % (q : ℤ)).toNat (b % (q : ℤ)).toNat x :=
    ⟨e₁.trans (r₁.mul_right _), e₂.trans (r₂.mul_right _)⟩
  simp only [permitted, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with z|⟨rfl,rfl⟩
  · exact ((notBlocked h g h₁ h₂ p hx).2 z).elim
  · exact ⟨h₁,hx⟩

theorem project_sound {n bits q i j m l : ℕ} {B : M} {t : V} {a b k : ℤ}
    (h : Valid n q bits) (g : Level q) (p : Point n (B.ev t))
    (z : project bits q i j B a b k m l = true) :
    i < q ∧ Above q i j (B.ev t) := by
  simp only [project, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with ⟨⟨⟨⟨⟨⟨⟨⟨m₀,l₀⟩,x⟩,y⟩,u⟩,v⟩,w⟩,r⟩,f⟩
  obtain ⟨s,hs⟩ := unit_six g.div p.mid
  change B.v.dot t*s ≡ 1 [ZMOD (q : ℤ)] at hs
  obtain ⟨hm,em⟩ := reduced (s*(t.y+k*t.z)) (q := m) (by omega)
  obtain ⟨hl,el⟩ := reduced (s*t.z) (q := l) (by omega)
  have pass := every_get (every_get f _ hm) _ hl
  exact permitted_sound h g p pass
    (project_row (R := B.u) (a := a) hs em el _ rfl x u w)
    (project_row (R := B.w) (a := b) hs em el _ rfl y v r)

theorem jump_sound {n bits q i j data : ℕ} {B : M} {t : V}
    (h : Valid n q bits) (g : Level q) (p : Point n (B.ev t))
    (z : jump bits q i j B data = true) :
    i < q ∧ Above q i j (B.ev t) := by
  unfold jump at z
  exact project_sound h g p z

/- ## Refining the projective modulus -/

def Larger (q r : ℕ) : Prop :=
  (q=144 ∧ r=288) ∨ (q=288 ∧ r=864) ∨ (q=864 ∧ r=1728)

def tile (q r a b : ℕ) : Bool :=
  every (fun i => every (fun k =>
    decide ((b >>> (i*(r/2) + k*(q/2))) % (2^(q/2)) =
      (a >>> ((i%(q/4))*(q/2))) % (2^(q/2)))) (r/q)) (r/4)

theorem promote {n q r a b : ℕ} (h : Valid n q a) (g : Larger q r)
    (e : tile q r a b = true) : Valid n r b := by
  intro i j c z
  have l : i/4 < r/4 ∧ j/q < r/q ∧ (j%q)/2 < q/2 := by
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := c
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have cell : Cell q (i%q) (j%q) := by
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := c
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by unfold Level; omega, by omega, by omega, by omega, by omega⟩
  have d : (q : ℤ) ∣ r := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h₁ : i/4*(r/2)+j/q*(q/2)+(j%q)/2 = index r i j := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [index] <;> omega
  have h₂ : i/4%(q/4)*(q/2)+(j%q)/2 = index q (i%q) (j%q) := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [index] <;> omega
  unfold tile at e
  have eq := of_decide_eq_true (every_get (every_get e _ l.1) _ l.2.1)
  have k := congrArg (fun x : ℕ => x.testBit ((j%q)/2)) eq
  simp only [Nat.testBit_mod_two_pow,l.2.2,decide_true,Bool.true_and,
    Nat.testBit_shiftRight,h₁,h₂,z] at k
  intro x hx u
  apply h _ _ cell k.symm x hx
  constructor
  · rw [Int.natCast_mod]
    exact (u.1.of_dvd d).trans ((Int.mod_modEq _ _).symm.mul_right _)
  · rw [Int.natCast_mod]
    exact (u.2.of_dvd d).trans ((Int.mod_modEq _ _).symm.mul_right _)

/- ## Positive dependencies refute strict inequalities -/

def Negative (t : V) (P : List V) : Prop := ∀ u ∈ P, u.dot t < 0

theorem nonpos (t : V) (w : ℕ) {P : List V} (h : Negative t P) (a : ℕ) :
    (combine w P a).dot t ≤ 0 := by
  induction P generalizing a with
  | nil => simp [combine,V.zero,V.dot]
  | cons b P ih =>
    have e : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [combine, dot_add, dot_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega)
      (h b (by simp)).le) (ih e _)

theorem no_zero {t : V} {w a : ℕ} {P : List V} (h : Negative t P)
    (e : P.length > 0 ∧ a % 2^w > 0 ∧ combine w P a = V.zero) : False := by
  cases P with
  | nil => simp at e
  | cons r P =>
    have g : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have neg : (combine w (r::P) a).dot t < 0 := by
      rw [combine,dot_add,dot_scale]
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (by have := e.2.1; omega) (h r (by simp))) (nonpos t w g _)
    rw [e.2.2] at neg
    simp [V.zero,V.dot] at neg

theorem impossible_tree {P : List M} {t : V}
    (h : ∀ B ∈ P, B.v.dot t < 0 ∨ B.w.dot t < 0)
    {f : ℕ} {L : List V} {data output : ℕ}
    (e : choosePair P L f data = some output) (k : Negative t L) : False := by
  induction f generalizing L data output with
  | zero => simp [choosePair] at e
  | succ f ih =>
    rw [choosePair] at e
    split at e
    · dsimp only at e
      split at e
      · exact no_zero k (by assumption)
      · contradiction
    · split at e
      · contradiction
      · rename_i B hB
        split at e
        · contradiction
        · rename_i tail left
          rcases h B (List.mem_of_getElem? hB) with r|r
          · apply ih left
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s
          · apply ih e
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s

theorem gather_false {book data output n m : ℕ} {A : M} {t : V} {P : List M}
    (bad : Failure n) (p : Point n (A.ev t))
    (e : gather book A m P data = some output)
    (h : ∀ B ∈ P, B.v.dot (t.scale (-1)) < 0 ∨ B.w.dot (t.scale (-1)) < 0) : False := by
  induction m generalizing P data with
  | zero =>
    rw [gather] at e
    exact impossible_tree h e (by simp [Negative])
  | succ m ih =>
    rw [gather] at e
    split at e
    · rename_i z
      apply ih e
      intro B hB
      rcases List.mem_cons.mp hB with rfl|u
      · rw [dot_right,dot_right]
        have h' := bad _ (preserve z p)
        simp only [M.ev] at h'
        omega
      · exact h B u
    · contradiction

/- ## Correctness of the sequential eliminations -/

theorem sweep_sound {book bits q n data out : ℕ} {A : M}
    (bad : Failure n) (h : Valid n q bits) (g : Level q)
    (e : sweep book bits q A data = some out) {t : V} (p : Point n (A.ev t)) : False := by
  unfold sweep at e
  split at e
  · dsimp only at e
    split at e
    · rename_i u
      simp only [Bool.and_eq_true] at u
      exact (lt_irrefl q) (jump_sound h g (preserve u.1 p) u.2).1
    · contradiction
  · exact gather_false bad p e (by simp)

theorem batch_sound {book q n k bits data out : ℕ} (bad : Failure n)
    (h : Valid n q bits) (g : Level q)
    (e : batch book q k bits data = some out) : Valid n q out := by
  induction k generalizing bits data with
  | zero =>
    simp only [batch, Option.some.injEq] at e
    exact e ▸ h
  | succ k ih =>
    rw [batch] at e
    split at e
    · rename_i l
      split at e
      · rename_i t u
        apply ih _ e
        have c : Cell q (data%512*4+1) ((data >>> 9)%1024*2+1) :=
          ⟨g,l.1,l.2,by omega,by omega⟩
        apply record h c
        intro x p a
        obtain ⟨v,rfl,_⟩ := asFrame a
        exact sweep_sound bad h g u p
      · contradiction
    · contradiction

/-
## A bounded integral orbit with a nonintegral trace

The identity in oscillates implies D(a(i+3) - a(i)) = C(a(i+2) - a(i+1))
for each coordinate. Here D ≥ 2 and C is invertible modulo D. No prior bound on the
number of points of a given norm is required.
-/

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_difference (A : M) (x y : V) : A.ev (x.sub y) = (A.ev x).sub (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.sub,V.dot] <;> ring

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem divide_step (D C b : ℤ) (inv : (b*C-1)%D=0)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → D^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : D^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : D^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (dvd_refl D) f
    have r : D^(k+1) ∣ (b*C-1)*(a (i+2)-a (i+1)) := by
      rw [pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr inv) e₂
    have m := dvd_sub (dvd_mul_of_dvd_right l b) r
    rw [show b*(C*(a (i+2)-a (i+1))) - (b*C-1)*(a (i+2)-a (i+1)) =
      a (i+2)-a (i+1) by ring] at m
    exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 120*n+47 ∧ x.y.natAbs ≤ 120*n+47 ∧ x.z.natAbs ≤ 120*n+47 := by
  have bound {t : ℤ} (e : t^2 ≤ 120*(n : ℤ)+47) : t.natAbs ≤ 120*n+47 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn := h.norm
  unfold Q pair at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by linarith),bound (by linarith),bound (by linarith)⟩

def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (size : 2 ≤ D) {u : ℤ} (inv : (u*C-1)%D=0)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 120*n+47
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C u inv (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
      ((show m < 2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) m))
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

/-
## Fixed lines

For the numerator P and denominator h, check that J = P - hI + x rᵀ
is invertible and fixes x. Every fixed point t of P/h then satisfies
Jt = (rᵀt)x, hence t = (rᵀt)x. This supplies the integral multiple
needed to use primitivity.
-/

def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl

theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (p : Point n t) (e : t = x.scale k) :
    Q x = 120*(n : ℤ)+47 := by
  subst t
  have d := p.prim k (dvd_mul_left _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
  have k1 := Nat.eq_one_of_dvd_one (show k.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr d)
  have hn := p.norm
  rcases Int.natAbs_eq_iff.mp k1 with rfl|rfl <;> simpa [V.scale,Q,pair] using hn

def represents (x y b : V) : Bool :=
  decide (Q x % 120 ≠ 47) ||
    (decide (Q y = Q x) && decide (b.dot y = 1) &&
     decide (y.x % 2 = 1) && decide (y.y % 6 = 1) && decide (y.z % 4 = 1) &&
     decide (y.y ≤ 1) && decide (y.z ≤ 1))

theorem represents_false {n : ℕ} {x y b : V} (bad : Failure n) (e : represents x y b = true)
    (q : Q x = 120*(n : ℤ)+47) : False := by
  simp only [represents,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with no|⟨⟨⟨⟨⟨⟨r,z⟩,u⟩,v⟩,w⟩,j⟩,k⟩
  · exact no (by omega)
  · have prim : Primitive y := by
      intro m g h i
      rw [← z]; exact dot_of_dvd b g h i
    have f := bad y ⟨r.trans q,prim,u,v,w⟩
    omega

structure Axis where
  u : ℤ
  D : ℤ
  C : ℤ
  x : V
  r : V
  y : V
  b : V

def axisTest (P : M) (h : ℤ) (a : Axis) : Bool :=
  let J := adjust P h a.x a.r
  decide (h ≠ 0) && decide (2 ≤ a.D) && decide ((a.u*a.C-1)%a.D=0) &&
  decide (oscillates P h a.D a.C) && decide (J.det ≠ 0) &&
  decide (J.ev a.x = a.x) && represents a.x a.y a.b

theorem no_cycle {n : ℕ} {P : M} {h : ℤ} {a : Axis} {S : V → Prop}
    (bad : Failure n) (check : axisTest P h a = true)
    (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) : False := by
  simp only [axisTest,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with ⟨⟨⟨⟨⟨⟨nz,size⟩,inv⟩,osc⟩,det⟩,fix⟩,good⟩
  obtain ⟨t,pt,e⟩ := fixed_point nz osc size inv points next x start
  have eq : t = a.x.scale (a.r.dot t) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed P h a.x a.r e
  exact represents_false bad good (same_norm pt eq)

/- ## Composition of forced moves and elimination of cycles -/

structure Hop where
  i : ℕ
  j : ℕ
  R : M
  d : ℤ
  B : M
  code : ℕ
  product : M

def edgeTest (bits i j : ℕ) (e : Hop) : Bool :=
  let A := frame 1728 i j
  legal A e.B && jump bits 1728 e.i e.j e.B e.code && decide (e.R.mul A = e.B.scale e.d)

def itinerary (bits a b : ℕ) (x : Axis) : List Hop → ℕ → ℕ → M → ℤ → Bool
  | [], i, j, P, k => decide (i = a) && decide (j = b) && axisTest P k x
  | e::L, i, j, P, k =>
    edgeTest bits i j e && decide (e.R.mul P = e.product) &&
      itinerary bits a b x L e.i e.j e.product (k*e.d)

def Travel (n a b i j : ℕ) (P : M) (k : ℤ) : Prop :=
  ∀ t : V, Point n t ∧ Above 1728 a b t →
    ∃ u, (Point n u ∧ Above 1728 i j u) ∧ P.ev t = u.scale k

theorem follow {n bits a b i j : ℕ} {P : M} {k : ℤ} {e : Hop}
    (v : Valid n 1728 bits) (h : Travel n a b i j P k) (p : edgeTest bits i j e = true) :
    Travel n a b e.i e.j (e.R.mul P) (k*e.d) := by
  intro t ht
  obtain ⟨u,⟨pt,atU⟩,act⟩ := h t ht
  obtain ⟨r,rfl,_⟩ := asFrame atU
  simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq] at p
  have step := preserve p.1.1 pt
  have raw := (jump_sound v (Or.inr (Or.inr (Or.inr rfl))) step p.1.2).2
  refine ⟨_,⟨step,raw⟩,?_⟩
  rw [ev_mul,act,right_scale,← ev_mul,p.2,ev_scale]
  apply V.ext <;> simp only [V.scale] <;> ring

theorem journey {n bits a b i j : ℕ} {P : M} {k : ℤ} {L : List Hop} {x : Axis}
    (bad : Failure n) (v : Valid n 1728 bits) (h : Travel n a b i j P k)
    (p : itinerary bits a b x L i j P k = true) : Excluded n 1728 a b := by
  induction L generalizing i j P k with
  | nil =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    rcases p with ⟨⟨rfl,rfl⟩,c⟩
    intro t pt r
    exact no_cycle bad c (fun u hu => hu.1) h t ⟨pt,r⟩
  | cons e L ih =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    have step := follow (e:=e) v h p.1.1
    rw [p.1.2] at step
    exact ih step p.2

structure Route where
  i : ℕ
  j : ℕ
  x : Axis
  L : List Hop

def routes : List Route → ℕ → Option ℕ
  | [], bits => some bits
  | r::L, bits =>
    if (r.i < 1728 ∧ r.j < 1728 ∧ r.i%4=1 ∧ r.j%2=1) ∧
        itinerary bits r.i r.j r.x r.L r.i r.j ident 1 = true then
      routes L (writer bits 1728 r.i r.j)
    else none

theorem routes_sound {n bits out : ℕ} (bad : Failure n)
    {R : List Route} (v : Valid n 1728 bits) (c : routes R bits = some out) : Valid n 1728 out := by
  induction R generalizing bits with
  | nil => simp only [routes,Option.some.injEq] at c; exact c ▸ v
  | cons r R ih =>
    rw [routes] at c
    split at c
    · rename_i p
      apply ih _ c
      apply record v ⟨Or.inr (Or.inr (Or.inr rfl)),p.1⟩
      apply journey bad v _ p.2
      intro t ht
      exact ⟨t,ht,by rw [ev_id]; apply V.ext <;> simp [V.scale]⟩
    · contradiction

/- ## From a full table to the positive representation -/

def Impossible : Prop := ∀ n, Failure n → ∀ x, Point n x → False

theorem finish {bits : ℕ} (complete : bits = 2^373248-1) {n : ℕ} (h : Valid n 1728 bits) :
    ∀ x, Point n x → False := by
  intro x p
  have g : Level 1728 := Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨i,hi,hx⟩ := residue g.pos g.div p.mid x.x
  obtain ⟨j,hj,hz⟩ := residue g.pos g.div p.mid x.z
  obtain ⟨⟨_,l,r,u,v⟩,ok⟩ := notBlocked h g hi hj p ⟨hx,hz⟩
  apply ok
  rw [blocked,complete,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  simp only [index,show 1728 / 2 = 864 by rfl]
  omega

theorem primitive_abs {x : V} : Primitive x ↔ x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs) = 1 := by
  constructor
  · intro h
    let m := x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs)
    have e : m ∣ x.y.natAbs.gcd x.z.natAbs := Nat.gcd_dvd_right _ _
    have d := h m (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_right _ _)))
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp d)
  · intro h m a b c
    have t := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr b) (Int.natAbs_dvd_natAbs.mpr c))
    rw [h] at t
    exact Int.natAbs_dvd_natAbs.mp t

theorem orient {n u v w : ℕ} (e : 15*u^2+5*v^2+3*w^2=120*n+47)
    (p : u.gcd (v.gcd w) = 1) (a : u%2=1) (b : v%2=1) (c : w%2=1) :
    ∃ x : V, Point n x := by
  have l : v%3 ≠ 0 := by
    intro h
    have h' : 3 ∣ v^2 := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide)
    omega
  obtain ⟨y,hy,hv⟩ : ∃ y : ℤ, y.natAbs = v ∧ y%6 = 1 := by
    rcases (by omega : v%6=1 ∨ v%6=5) with g|g
    · exact ⟨v,by simp,by omega⟩
    · exact ⟨-(v : ℤ),by simp,by omega⟩
  obtain ⟨z,hz,hu⟩ : ∃ z : ℤ, z.natAbs = u ∧ z%4 = 1 := by
    rcases (by omega : u%4=1 ∨ u%4=3) with g|g
    · exact ⟨u,by simp,by omega⟩
    · exact ⟨-(u : ℤ),by simp,by omega⟩
  refine ⟨⟨w,y,z⟩,?_,primitive_abs.mpr ?_,by dsimp; omega,hv,hu⟩
  · have he : 15*(z.natAbs : ℤ)^2+5*(y.natAbs : ℤ)^2+3*(w : ℤ)^2=120*(n : ℤ)+47 := by
      rw [hy,hz]
      exact_mod_cast e
    simp only [Int.natCast_natAbs,sq_abs] at he
    simp only [Q,pair]
    convert he using 1
    ring
  · simp only [hy,hz,Int.natAbs_natCast]
    rw [Nat.gcd_comm v u,← Nat.gcd_assoc,Nat.gcd_comm w u,Nat.gcd_assoc,Nat.gcd_comm w v]
    exact p

end HexMix.Signs
