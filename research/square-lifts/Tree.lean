import Mathlib

/-!
# A finite sign argument for square factors

Every tested transformation maps the ternary norm of the seed to the
desired scaled norm. In a counterexample, at least one of two indicated
rows has strictly positive dot product with the seed at each matrix.
Each leaf in the binary certificate is a nonzero nonnegative linear
combination of those rows equal to zero. All checks are over integers.

The sign-tree argument is adapted from research/sporadic/Signs.lean.
-/

namespace Lifts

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

def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

def V.zero : V := ⟨0,0,0⟩

def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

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



def PairAt (t : V) (A : M) : Prop := 0<A.v.dot t ∨ 0<A.w.dot t

theorem rejects {P : List M} {t : V} (h : ∀ B ∈ P, PairAt t B)
    {data : ℕ} (e : choosePair P [] 32 data = some 0) : False := by
  apply impossible_tree (t:=t.scale (-1)) _ e (by simp [Negative])
  intro A ha
  rw [dot_right,dot_right]
  have u := h _ ha
  unfold PairAt at u
  omega

def digit (a : ℕ) : ℤ := ↑(a%65536 : ℕ) - 32768

def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 16), digit (a >>> 32)⟩

def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 48), readV (a >>> 96)⟩

def select (book i : ℕ) := readM (book >>> (144*i))

theorem dot_dvd {d : ℤ} (u : V) {v : V} (x : d ∣ v.x) (y : d ∣ v.y) (z : d ∣ v.z) :
    d ∣ u.dot v := dvd_add
  (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _)) (dvd_mul_of_dvd_right z _)

theorem all_get {α : Type} {L : List α} {f : α → Bool} (h : L.all f=true)
    {a : α} (ha : a ∈ L) : f a=true := List.all_eq_true.mp h a ha

end Lifts
