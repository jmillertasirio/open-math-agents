import Reduction

/-!
# Rotations and projected square differences on an odd sphere

When the norm is two modulo three exactly two of the four diagonal
axes give integral half turns. Each turn is its own inverse. The
integer matrix used here includes a factor of three.
-/

namespace Levels.Sphere

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def V.dot (u v : V) : ℤ := u.x * v.x + u.y * v.y + u.z * v.z
def V.norm (v : V) : ℤ := v.dot v
def V.smul (r : ℤ) (v : V) : V := ⟨r * v.x, r * v.y, r * v.z⟩
def V.add (u v : V) : V := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def V.sub (u v : V) : V := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def V.cross (u v : V) : V :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

theorem V.ext {u v : V} (a : u.x = v.x) (b : u.y = v.y) (c : u.z = v.z) : u = v := by
  cases u
  cases v
  simp_all

theorem norm_sq (v : V) : v.norm = v.x^2 + v.y^2 + v.z^2 := by unfold V.norm V.dot; ring

inductive Dir | x | y | z | all deriving DecidableEq, Repr

def normal : Dir → V
  | .x => ⟨-1,1,1⟩
  | .y => ⟨1,-1,1⟩
  | .z => ⟨1,1,-1⟩
  | .all => ⟨1,1,1⟩

def flip (i : Dir) (v : V) : V :=
  (V.smul (2 * ((normal i).dot v)) (normal i)).sub (V.smul 3 v)

def Valid (v : V) (i : Dir) : Prop := 3 ∣ (normal i).dot v

def Align (u v : V) : Prop := ∀ i, Valid u i → Valid v i

theorem flip_dot (i : Dir) (v a : V) :
    (flip i v).dot (flip i a) = 9 * v.dot a := by
  cases i <;> simp only [flip, V.sub, V.smul, V.dot, normal] <;> ring

theorem flip_cross (i : Dir) (v a : V) :
    (flip i v).cross (flip i a) = V.smul 3 (flip i (v.cross a)) := by
  cases i <;> apply V.ext <;> simp only [flip, V.sub, V.smul, V.dot, V.cross, normal] <;> ring

theorem step {v : V} {i : Dir} (h : Valid v i) : ∃ w, flip i v = V.smul 3 w := by
  obtain ⟨b, e⟩ := h
  refine ⟨(V.smul (2 * b) (normal i)).sub v, ?_⟩
  apply V.ext <;> simp only [flip, V.sub, V.smul, e] <;> ring

theorem keep_dot {i : Dir} {v a v' a' : V} (e : flip i v = V.smul 3 v')
    (f : flip i a = V.smul 3 a') : v'.dot a' = v.dot a := by
  have w := flip_dot i v a
  rw [e, f] at w
  simp only [V.smul, V.dot] at *
  linarith only [w]

theorem keep_cross {i : Dir} {v a v' a' : V} (e : flip i v = V.smul 3 v')
    (f : flip i a = V.smul 3 a') : flip i (v.cross a) = V.smul 3 (v'.cross a') := by
  have w := flip_cross i v a
  rw [e, f] at w
  generalize flip i (v.cross a) = u at *
  apply V.ext
  · have n := congrArg V.x w
    simp only [V.smul, V.cross] at *
    linarith only [n]
  · have n := congrArg V.y w
    simp only [V.smul, V.cross] at *
    linarith only [n]
  have n := congrArg V.z w
  simp only [V.smul, V.cross] at *
  linarith only [n]

theorem mod_three (u : ℤ) :
    (u % 3 = 0 ∧ u^2 % 3 = 0) ∨ ((u % 3 = 1 ∨ u % 3 = 2) ∧ u^2 % 3 = 1) := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg u (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 3)
  interval_cases e : u % 3 <;> decide

theorem choices {v : V} (n : v.norm % 3 = 2) (i : Dir) : ∃ j, Valid v j ∧ j ≠ i := by
  rw [norm_sq] at n
  have x := mod_three v.x
  have y := mod_three v.y
  have z := mod_three v.z
  by_contra! b
  have u := b .x
  have w := b .y
  have f := b .z
  have g := b .all
  cases i <;> simp [Valid, V.dot, normal] at u w f g <;> omega

inductive Slot | xy | xz | yx | yz | zx | zy deriving DecidableEq, Repr

def gap (i : Slot) (u v : V) : ℤ :=
  match i with
  | .xy => u.y * v.y - u.x * v.x
  | .xz => u.z * v.z - u.x * v.x
  | .yx => u.x * v.x - u.y * v.y
  | .yz => u.z * v.z - u.y * v.y
  | .zx => u.x * v.x - u.z * v.z
  | .zy => u.y * v.y - u.z * v.z

structure Zone where
  lo : ℤ
  hi : ℤ
  size : ℤ
  deriving DecidableEq, Repr

def Hit (g : Zone) (v : V) : Prop :=
  ∃ i, g.lo * v.norm ≤ 1000 * gap i v v ∧ 1000 * gap i v v ≤ g.hi * v.norm

def Fails (g : Zone) (v : V) : Prop :=
  v.norm % 3 = 2 ∧ ∀ w : V, w.norm = v.norm → ¬Hit g w

theorem Fails.move {g : Zone} {v w : V} (h : Fails g v) (e : w.norm = v.norm) : Fails g w :=
  ⟨e ▸ h.1, fun _ t => h.2 _ (t.trans e)⟩

def Axis (g : Zone) (a : V) : Prop :=
  (g.size = 100 ∧ (a.norm = 11 ∨ a.norm = 2)) ∨ (g.size = 400 ∧ (a.norm = 17 ∨ a.norm = 50))

def Near (g : Zone) (v a : V) : Prop :=
  0 ≤ v.dot a ∧ (g.size - 1) * a.norm * v.norm ≤ g.size * v.dot a * v.dot a

def Guided (g : Zone) (v : V) : Prop :=
  ∃ a, Axis g a ∧ Near g v a ∧ Align v a

end Levels.Sphere
