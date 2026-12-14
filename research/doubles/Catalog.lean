import Directions

/-!
# Indexed projective directions

A catalog is an untrusted table of representatives and inverse
lookups. Each use of a lookup checks the resulting ray. The optional
interchange of x and y is checked once for each representative.
-/

namespace Coupled

structure Book where
  p : ℕ
  q : ℕ
  count : ℕ
  slots : ℕ
  inv : ℕ
  ranks : ℕ
  mirror : ℕ

def Book.vec (D : Book) (i : ℕ) : V :=
  let a := D.slots >>> (24*i)
  ⟨↑(a%256 : ℕ),↑((a >>> 8)%256 : ℕ),↑((a >>> 16)%256 : ℕ)⟩

def Book.twin (D : Book) (i : ℕ) : ℕ := (D.mirror >>> (16*i))%65536

def Book.inverse (D : Book) (x : ℤ) : ℤ :=
  ↑((D.inv >>> (8*(x % D.q).toNat))%256 : ℕ)

def Book.find (D : Book) (r : ℕ) (t : V) : ℕ × Bool :=
  let a := D.inverse t.x
  let i := (t.y*a % D.q).toNat
  let j := (t.z*a % D.q).toNat
  let k := (D.ranks >>> (16*((r*D.q+i)*D.q+j)))%65536
  (k, decide (k < D.count) && decide ((t.x*a-1)%D.q=0))

def Book.locate (D : Book) (t : V) : ℕ × Bool :=
  let a := if t.x%D.p ≠ 0 then (D.find 0 t,t.x)
    else if t.y%D.p ≠ 0 then (D.find 1 ⟨t.y,t.z,t.x⟩,t.y)
    else (D.find 2 ⟨t.z,t.x,t.y⟩,t.z)
  (a.1.1,a.1.2 && (t.sub ((D.vec a.1.1).scale a.2)).vanish D.q)

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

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


theorem find_good {D : Book} {r : ℕ} {t : V} (h : (D.find r t).2 = true) :
    (D.find r t).1 < D.count ∧ IsCoprime t.x (D.q:ℤ) := by
  simp only [Book.find,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,e⟩ := Int.dvd_iff_emod_eq_zero.mpr h.2
  exact ⟨h.1, D.inverse t.x,-b,by linear_combination e⟩

theorem located {D : Book} {t : V} (h : (D.locate t).2 = true) :
    (D.locate t).1 < D.count ∧ Ray D.q (D.vec (D.locate t).1) t := by
  unfold Book.locate at *
  split
  · next i =>
    simp only [i,ne_eq,not_false_eq_true,if_true,Bool.and_eq_true,vanish_iff] at h
    exact ⟨(find_good h.1).1,Ray.mk (find_good h.1).2 h.2⟩
  · next i =>
    split
    · next j =>
      simp only [if_neg i,if_pos j,Bool.and_eq_true,vanish_iff] at h
      exact ⟨(find_good h.1).1,Ray.mk (find_good h.1).2 h.2⟩
    · next j =>
      simp only [if_neg i,if_neg j,Bool.and_eq_true,vanish_iff] at h
      exact ⟨(find_good h.1).1,Ray.mk (find_good h.1).2 h.2⟩

def Book.complete (D : Book) : Bool :=
  (cols D.p D.q).all fun v => (D.locate v).2

theorem Book.cover {D : Book} {n : ℕ} (l : Level D.p D.q) (s : Hit D.p n)
    (ok : D.complete = true) {t : V} (h : Point n t) :
    ∃ i < D.count, Ray D.q (D.vec i) t := by
  obtain ⟨v,inList,ray⟩ := cols_hit l s h
  have a := located (List.all_eq_true.mp ok v inList)
  exact ⟨_,a.1,a.2.trans ray⟩

def Book.reflects (D : Book) : Bool :=
  every (fun i =>
    let j := D.twin i
    let k := D.locate (swap (D.vec j))
    decide (j < D.count) && k.2 && decide (k.1=i)) D.count

theorem Book.twin_lt {D : Book} (h : D.reflects = true) {i : ℕ} (lt : i < D.count) :
    D.twin i < D.count := by
  have f := every_get h i lt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at f
  exact f.1.1

theorem Book.reflect {D : Book} (h : D.reflects = true) {i : ℕ} (lt : i < D.count)
    {t : V} (p : Ray D.q (D.vec (D.twin i)) t) : Ray D.q (D.vec i) (swap t) := by
  have f := every_get h i lt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at f
  have g := (located f.1.2).2
  rw [f.2] at g
  exact g.trans p.swap

end Coupled
