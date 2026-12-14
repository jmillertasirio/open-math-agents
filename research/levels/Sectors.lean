import Spin

/-!
# Subdivision and exact tests on a three-generator cone

We only need nonnegative integral combinations up to positive
scaling. This makes subdivision and the rotation steps exact.
The six entries of a symmetric bilinear form give a sufficient
test of nonnegativity on the entire cone.
-/

namespace Levels.Sphere

structure Cell where
  a : V
  b : V
  c : V

def blend (a b c : V) (r s t : ℤ) : V :=
  (V.smul r a).add ((V.smul s b).add (V.smul t c))

def InCell (T : Cell) (v : V) : Prop :=
  ∃ r s t u : ℤ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 < u ∧
    blend T.a T.b T.c r s t = V.smul u v

def first : Cell := ⟨⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩⟩
def cycle (T : Cell) : Cell := ⟨T.b, T.c, T.a⟩
def left (T : Cell) : Cell := ⟨V.smul 2 T.a, T.a.add T.b, V.smul 2 T.c⟩
def right (T : Cell) : Cell := ⟨V.smul 2 T.b, T.a.add T.b, V.smul 2 T.c⟩
def image (i : Dir) (T : Cell) : Cell := ⟨flip i T.a, flip i T.b, flip i T.c⟩

variable {T : Cell} {u v w : V}

theorem ordered (h : 0 ≤ v.x) (i : v.x ≤ v.y) (j : v.y ≤ v.z) : InCell first v := by
  refine ⟨v.z - v.y, v.y - v.x, v.x, 1, by omega, by omega, h, by decide, ?_⟩
  apply V.ext <;> simp only [first, blend, V.smul, V.add] <;> ring

theorem InCell.rotate (h : InCell T v) : InCell (cycle T) v := by
  obtain ⟨r, s, t, u, hr, hs, ht, hu, e⟩ := h
  refine ⟨s, t, r, u, hs, ht, hr, hu, ?_⟩
  rw [← e]
  apply V.ext <;> simp only [cycle, blend, V.smul, V.add] <;> ring

theorem InCell.split (h : InCell T v) : InCell (left T) v ∨ InCell (right T) v := by
  obtain ⟨r, s, t, u, hr, hs, ht, hu, e⟩ := h
  have d : V.smul (2 * u) v = V.smul 2 (blend T.a T.b T.c r s t) := by
    rw [e]
    apply V.ext <;> simp only [V.smul] <;> ring
  rcases le_total s r with p|p
  · left
    refine ⟨r - s, 2 * s, t, 2 * u, by omega, by omega, ht, by omega, ?_⟩
    rw [d]
    apply V.ext <;> simp only [left, blend, V.smul, V.add] <;> ring
  right
  refine ⟨s - r, 2 * r, t, 2 * u, by omega, by omega, ht, by omega, ?_⟩
  rw [d]
  apply V.ext <;> simp only [right, blend, V.smul, V.add] <;> ring

theorem InCell.turn (h : InCell T v) {i : Dir} (e : flip i v = V.smul 3 w) :
    InCell (image i T) w := by
  obtain ⟨r, s, t, u, hr, hs, ht, hu, g⟩ := h
  refine ⟨r, s, t, 3 * u, hr, hs, ht, by omega, ?_⟩
  have l : V.smul (3 * u) w = V.smul u (flip i v) := by
    rw [e]
    apply V.ext <;> simp only [V.smul] <;> ring
  have f : flip i (V.smul u v) = V.smul u (flip i v) := by
    apply V.ext <;> simp only [flip, V.sub, V.smul, V.dot] <;> ring
  rw [l, ← f, ← g]
  apply V.ext <;> simp only [image, blend, flip, V.add, V.sub, V.smul, V.dot] <;> ring

def Lin (F : V → ℤ) : Prop :=
  ∀ a b c r s t, F (blend a b c r s t) = r * F a + s * F b + t * F c

def Sym (B : V → V → ℤ) : Prop := (∀ w, Lin (B w)) ∧ ∀ w t, B w t = B t w

def positive (B : V → V → ℤ) (C : Cell) : Bool :=
  decide (0 ≤ B C.a C.a ∧ 0 ≤ B C.b C.b ∧ 0 ≤ B C.c C.c ∧
    0 ≤ B C.a C.b ∧ 0 ≤ B C.a C.c ∧ 0 ≤ B C.b C.c)

theorem InCell.linear (h : InCell T v) {F : V → ℤ} (f : Lin F)
    (a : 0 ≤ F T.a) (b : 0 ≤ F T.b) (c : 0 ≤ F T.c) : 0 ≤ F v := by
  obtain ⟨r, s, t, u, hr, hs, ht, hu, e⟩ := h
  have m : V.smul u v = blend v v v u 0 0 := by
    apply V.ext <;> simp [blend, V.add, V.smul]
  have p := congrArg F e
  rw [m, f, f] at p
  by_contra! bad
  linarith only [mul_nonneg hr a, mul_nonneg hs b, mul_nonneg ht c, p, mul_neg_of_pos_of_neg hu bad]

theorem InCell.form (h : InCell T v) {B : V → V → ℤ} (f : Sym B) (p : positive B T) :
    0 ≤ B v v := by
  unfold positive at p
  obtain ⟨aa, bb, cc, ab, ac, bc⟩ := of_decide_eq_true p
  have X := h.linear (f.1 T.a) aa ab ac
  have Y := h.linear (f.1 T.b) (by rwa [f.2]) bb bc
  have Z := h.linear (f.1 T.c) (by rwa [f.2]) (by rwa [f.2]) cc
  exact h.linear (f.1 v) (by rwa [f.2]) (by rwa [f.2]) (by rwa [f.2])

def lower (g : Zone) (i : Slot) (u v : V) : ℤ := 1000 * gap i u v - g.lo * u.dot v
def upper (g : Zone) (i : Slot) (u v : V) : ℤ := g.hi * u.dot v - 1000 * gap i u v
def cone (g : Zone) (a u v : V) : ℤ :=
  g.size * u.dot a * v.dot a - (g.size - 1) * a.norm * u.dot v

theorem lower_sym (g : Zone) (i : Slot) : Sym (lower g i) := by
  constructor
  · intro w a b c r s t
    cases i <;> simp only [lower, blend, V.smul, V.add, V.dot, gap] <;> ring
  intro w t
  cases i <;> simp only [lower, V.dot, gap] <;> ring

theorem upper_sym (g : Zone) (i : Slot) : Sym (upper g i) := by
  constructor
  · intro w a b c r s t
    cases i <;> simp only [upper, blend, V.smul, V.add, V.dot, gap] <;> ring
  intro w t
  cases i <;> simp only [upper, V.dot, gap] <;> ring

theorem cone_sym (g : Zone) (a : V) : Sym (cone g a) := by
  constructor
  · intro w a b c r s t
    simp only [cone, blend, V.smul, V.add, V.dot]
    ring
  intro w t
  simp only [cone, V.dot]
  ring

def witness (g : Zone) (i : Slot) (C : Cell) : Bool :=
  positive (lower g i) C && positive (upper g i) C

def near (g : Zone) (a : V) (C : Cell) : Bool :=
  positive (cone g a) C && decide (0 ≤ C.a.dot a ∧ 0 ≤ C.b.dot a ∧ 0 ≤ C.c.dot a)

theorem hit_ok (h : InCell T v) {g : Zone} {i : Slot} (p : witness g i T) : Hit g v := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨i, sub_nonneg.mp (h.form (lower_sym g i) x), sub_nonneg.mp (h.form (upper_sym g i) y)⟩

theorem near_ok (h : InCell T v) {g : Zone} {a : V} (p : near g a T) : Near g v a := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨A, B, C⟩ := of_decide_eq_true y
  refine ⟨h.linear (F := fun w => w.dot a) ?_ A B C, sub_nonneg.mp (h.form (cone_sym g a) x)⟩
  intro u v w r s t
  simp only [blend, V.add, V.smul, V.dot]
  ring

end Levels.Sphere
