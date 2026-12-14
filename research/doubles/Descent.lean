import Project

/-!
# Sign trees, projections and the finite descent

At each cell one may force a transfer to previously excluded cells or
give a tree of linear contradictions. Each legal matrix gives both
(Az > 0 or Ax > 0) and (Az > 0 or Ay > 0) in the absence of a
solution. A leaf provides a nontrivial nonnegative combination of the
chosen rows summing to zero. No numerical linear programming or
floating-point predicates occur in the checker.

Move entries occupy 229 bits, with the denominator split into two
bytes, nine signed 13-bit coefficients, and two rank-one modular
factorizations of six bytes each. A reference has 16 bits of index
and two parity bits. A clause has one additional bit choosing x or y.
-/

namespace Coupled

def digit (a : ℕ) : ℤ := (↑(a%8192) : ℤ) - 4096

def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 13), digit (a >>> 26)⟩

def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 39), readV (a >>> 78)⟩


def bytes (n : ℕ) : V :=
  ⟨↑(n%256 : ℕ),↑((n >>> 8)%256 : ℕ),↑((n >>> 16)%256 : ℕ)⟩

def retrieve (book data : ℕ) : PathStep :=
  let a := (book >>> (229*(data%65536)))%(2^229)
  ⟨⟨a%256,(a >>> 8)%256,readM (a >>> 16),(data >>> 16)%4⟩,
   ⟨bytes (a >>> 133),bytes (a >>> 157)⟩,
   ⟨bytes (a >>> 181),bytes (a >>> 205)⟩⟩

def clause (A : M) (data : ℕ) : M :=
  ⟨V.zero,if (data >>> 18)%2=0 then A.u else A.v,A.w⟩

def combine (w : ℕ) : List V → ℕ → V
  | [], _ => V.zero
  | h::t, a => (h.scale (a%(2^w) : ℕ)).add (combine w t (a >>> w))

def choosePair (pairs : List M) (path : List V) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, data =>
    if data%32 = 0 then
      let w := (data >>> 5)%64+1
      let a := data >>> 11
      if path.length > 0 ∧ a%(2^w) > 0 ∧ combine w path a = V.zero then
        some (a >>> (w*path.length))
      else none
    else
      match pairs[data%32-1]? with
      | none => none
      | some B =>
        match choosePair pairs (B.v::path) f (data >>> 5) with
        | none => none
        | some next => choosePair pairs (B.w::path) f next


def gather (book : ℕ) (F : Grid) (c : Cell) : ℕ → List M → ℕ → Option ℕ
  | 0, P, data => choosePair P [] 32 data
  | n+1, P, data =>
    let j := (retrieve book data).j
    if legal F c j then
      gather book F c n (clause j.A data::P) (data >>> 19)
    else none

def sweep (F : Grid) (book bits : ℕ) (c : Cell) (data : ℕ) : Option ℕ :=
  let tail := data >>> 5
  if data%32 = 0 then
    if check F bits c ⟨0,0,4⟩ (retrieve book tail) then some (tail >>> 18)
    else none
  else gather book F c (data%32) [] tail

def decode (R : Book) (d : ℕ) : Cell :=
  ⟨d/(width R),d%width R/4,d%4⟩

def member (F : Grid) (c : Cell) : Bool :=
  decide (c.i<F.L.count) && decide (c.j<F.R.count) && decide (c.k<4)

def batch (F : Grid) (book : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, bits, _ => some bits
  | n+1, bits, data =>
    let c := decode F.R (data%268435456)
    if member F c then
      match sweep F book bits c (data >>> 28) with
      | some t => batch F book n (write F bits c) t
      | none => none
    else none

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


theorem clause_bad {F : Grid} {c : Cell} {n : ℕ} {t : V} {j : Move}
    (h : Data n F) (bad : Failure n) (p : Point n t) (s : Holds F c t)
    (e : legal F c j=true) (data : ℕ) :
    (clause j.A data).v.dot (t.scale (-1)) < 0 ∨
    (clause j.A data).w.dot (t.scale (-1)) < 0 := by
  obtain ⟨pos,_,_,_,y,py,eq,_⟩ := transport h p s e
  rw [dot_right,dot_right]
  rcases bad _ py with l|⟨a,b⟩
  · right
    have z : j.A.w.dot t=y.z*j.d := congrArg V.z eq
    change -1 * j.A.w.dot t < 0
    rw [z]
    exact mul_neg_of_neg_of_pos (by decide) (mul_pos (by omega) pos)
  · left
    simp only [clause]
    split
    · rw [show j.A.u.dot t=y.x*j.d from congrArg V.x eq]
      exact mul_neg_of_neg_of_pos (by decide) (mul_pos (by omega) pos)
    · rw [show j.A.v.dot t=y.y*j.d from congrArg V.y eq]
      exact mul_neg_of_neg_of_pos (by decide) (mul_pos (by omega) pos)

theorem gather_false {book data output n m : ℕ} {F : Grid} {c : Cell} {t : V} {P : List M}
    (g : Data n F) (bad : Failure n) (p : Point n t) (s : Holds F c t)
    (e : gather book F c m P data = some output)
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
      · exact clause_bad g bad p s z _
      · exact h B u
    · contradiction

theorem sweep_sound {book bits n data out : ℕ} {F : Grid} {c : Cell}
    (g : Data n F) (bad : Failure n) (h : Valid n F bits)
    (e : sweep F book bits c data = some out) : Blocked n F c := by
  intro t p a
  unfold sweep at e
  split at e
  · dsimp only at e
    split at e
    · rename_i u
      obtain ⟨_,_,_,i,_⟩ := checked g h p a u
      exact (lt_irrefl 4) i.low
    · contradiction
  · exact gather_false g bad p a e (by simp)

theorem inside {F : Grid} {c : Cell} (h : member F c=true) : Inside F c := by
  simp only [member,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem batch_sound {book n k bits data out : ℕ} {F : Grid} (g : Data n F)
    (bad : Failure n) (h : Valid n F bits)
    (e : batch F book k bits data = some out) : Valid n F out := by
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
        exact ih (store g h (inside l) (sweep_sound g bad h u)) e
      · contradiction
    · contradiction

end Coupled
