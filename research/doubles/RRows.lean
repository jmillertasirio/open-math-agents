import RTag

/-!
# The finite descent invariant

A set bit means that a point at the indicated pair of local
directions and parity class cannot exist. A row covers all directions
of the second book. The tag records both the parity and the
line modulo three. To pass from q to a multiple of q one can copy
whole rows by reducing just the first direction.
-/

namespace Coupled.Ram

structure Grid where
  L : Book
  R : Book

structure Cell where
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq

def width (R : Book) := 16*R.count

def index (R : Book) (c : Cell) := width R*c.i + (16*c.j+c.k)

def tag (k : ℕ) : V :=
  ⟨1+2*↑(k%2 : ℕ),1+2*↑(k/2%2 : ℕ),1⟩

def opposite (k : ℕ) := (k/2%2)+2*(k%2)+4*((k/4+2)%4)

def twin (F : Grid) (c : Cell) : Cell :=
  ⟨F.L.twin c.i,F.R.twin c.j,opposite c.k⟩

structure Inside (F : Grid) (c : Cell) : Prop where
  l : c.i < F.L.count
  r : c.j < F.R.count
  low : c.k < 16

structure Holds (F : Grid) (c : Cell) (t : V) : Prop where
  l : Ray F.L.q (F.L.vec c.i) t
  r : Ray F.R.q (F.R.vec c.j) t
  tag4 : (t.sub (tag c.k)).divides 4
  tag3 : Along 1 c.k t

def Blocked (n : ℕ) (F : Grid) (c : Cell) : Prop :=
  ∀ t, Point n t → Holds F c t → False

def Valid (n : ℕ) (F : Grid) (bits : ℕ) : Prop :=
  ∀ c, Inside F c → bits.testBit (index F.R c) = true → Blocked n F c

structure Data (n : ℕ) (F : Grid) : Prop where
  left : Level F.L.p F.L.q
  right : Level F.R.p F.R.q
  once : Once n
  a : Hit F.L.p n
  b : Hit F.R.p n
  cop : IsCoprime (F.L.q:ℤ) (F.R.q:ℤ)
  l : F.L.reflects = true
  r : F.R.reflects = true

theorem empty (n : ℕ) (F : Grid) : Valid n F 0 := by
  intro c i h
  simp at h

theorem index_inj {F : Grid} {c d : Cell} (hc : Inside F c) (hd : Inside F d)
    (h : index F.R c=index F.R d) : c=d := by
  have u := hc.r
  have v := hd.r
  have a := hc.low
  have b := hd.low
  have sz : 0 < width F.R := by unfold width; omega
  have z := congrArg (fun i => i / width F.R) h
  have lc : 16*c.j+c.k < width F.R := by unfold width; omega
  have ld : 16*d.j+d.k < width F.R := by unfold width; omega
  simp only [index,Nat.mul_add_div sz,Nat.div_eq_of_lt lc,Nat.div_eq_of_lt ld,add_zero] at z
  unfold index at h
  rw [z] at h
  have w : c.j = d.j := by omega
  have t : c.k = d.k := by omega
  cases c; cases d
  congr

theorem twinTag {k : ℕ} (l : k < 16) : opposite k < 16 ∧ swap (tag (opposite k)) = tag k ∧
    swap (key (opposite k))=key k := by
  interval_cases k <;> decide

theorem reflected {n : ℕ} {F : Grid} {c : Cell} (d : Data n F)
    (i : Inside F c) (h : Blocked n F c) : Blocked n F (twin F c) := by
  intro t pt s
  have z : ((swap t).sub (swap (tag (opposite c.k)))).divides 4 :=
    ⟨s.tag4.2.1,s.tag4.1,s.tag4.2.2⟩
  rw [(twinTag i.low).2.1] at z
  have y : Along 1 c.k (swap t) := by
    obtain ⟨a,r,e⟩ := s.tag3
    refine ⟨a,swap r,?_⟩
    rw [e,← (twinTag i.low).2.2]
    rfl
  exact h _ pt.swap ⟨Book.reflect d.l i.l s.l,Book.reflect d.r i.r s.r,z,y⟩

def mark (R : Book) (bits : ℕ) (c : Cell) : ℕ := bits ||| (1 <<< index R c)

def write (F : Grid) (bits : ℕ) (c : Cell) := mark F.R (mark F.R bits c) (twin F c)

theorem record {n bits : ℕ} {F : Grid} {c : Cell} (v : Valid n F bits)
    (i : Inside F c) (b : Blocked n F c) : Valid n F (mark F.R bits c) := by
  intro a ha e
  simp only [mark, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with e|e
  · exact v a ha e
  · exact (index_inj i ha e) ▸ b

theorem store {n bits : ℕ} {F : Grid} {c : Cell} (d : Data n F) (v : Valid n F bits)
    (i : Inside F c) (b : Blocked n F c) : Valid n F (write F bits c) :=
  record (record v i b)
    ⟨Book.twin_lt d.l i.l,Book.twin_lt d.r i.r,(twinTag i.low).1⟩ (reflected d i b)

def row (R : Book) (b i : ℕ) : ℕ :=
  (b >>> (width R*i))%(2^width R)

def tile (L L' R : Book) (b b' : ℕ) : Bool :=
  decide ((L'.q:ℤ)%L.q=0) &&
  every (fun i =>
    let j := L.locate (L'.vec i)
    j.2 && decide (row R b' i = row R b j.1)) L'.count

theorem promote {n b b' : ℕ} {L L' R : Book} (v : Valid n ⟨L,R⟩ b)
    (h : tile L L' R b b' = true) : Valid n ⟨L',R⟩ b' := by
  intro c i e t p s
  simp only [tile,Bool.and_eq_true,decide_eq_true_eq] at h
  have u := every_get h.2 c.i i.l
  simp only [Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨lt,ray⟩ := located u.1
  let a : Cell := ⟨(L.locate (L'.vec c.i)).1,c.j,c.k⟩
  apply v a ⟨lt,i.r,i.low⟩ _ t p
  · exact ⟨ray.trans (s.l.drop (Int.dvd_iff_emod_eq_zero.mpr h.1)),s.r,s.tag4,s.tag3⟩
  · have lk := i.low
    have lj : c.j < R.count := i.r
    have small : 16*c.j+c.k < width R := by unfold width; omega
    have w := congrArg (fun r => Nat.testBit r (16*c.j+c.k)) u.2
    simp only [row,Nat.testBit_mod_two_pow,small,decide_true,Bool.true_and,
      Nat.testBit_shiftRight] at w
    exact w ▸ e

theorem conclude {n : ℕ} {F : Grid} (d : Data n F) (l : F.L.complete=true)
    (r : F.R.complete=true) (v : Valid n F (2^(width F.R*F.L.count)-1)) : False := by
  obtain ⟨t,p⟩ := start n
  obtain ⟨i,a,u⟩ := Book.cover d.left d.a l p
  obtain ⟨j,b,w⟩ := Book.cover d.right d.b r p
  obtain ⟨s,b4,e⟩ : ∃ k < 4, (t.sub (tag k)).divides 4 := by
    have hx := p.first
    have hy := p.second
    have hz := p.last
    rcases (show t.x%4=1 ∨ t.x%4=3 by omega) with f|f <;>
      rcases (show t.y%4=1 ∨ t.y%4=3 by omega) with g|g
    · exact ⟨0,by decide,by norm_num [V.divides,V.sub,tag]; omega⟩
    · exact ⟨2,by decide,by norm_num [V.divides,V.sub,tag]; omega⟩
    · exact ⟨1,by decide,by norm_num [V.divides,V.sub,tag]; omega⟩
    · exact ⟨3,by decide,by norm_num [V.divides,V.sub,tag]; omega⟩
  obtain ⟨k,z,h,g⟩ := cover d.once p _ b4
  have eq : tag k=tag s := by
    rw [← h]
    interval_cases k <;> decide
  rw [← eq] at e
  refine v ⟨i,j,k⟩ ⟨a,b,z⟩ ?_ t p ⟨u,w,e,g⟩
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  have big := Nat.mul_le_mul_left (width F.R) (show i+1 ≤ F.L.count from a)
  rw [Nat.mul_succ] at big
  exact lt_of_lt_of_le (Nat.add_lt_add_left (show 16*j+k < width F.R by unfold width; omega) _) big

end Coupled.Ram
