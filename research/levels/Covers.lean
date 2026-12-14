import Sectors

/-!
# Certificates on cones

A rejection either gives a square difference in the requested
interval or rejects three moves out of four. At least one of
the rejected moves must be integral. The outer tree splits the
domain or records one candidate axis. In the latter case the
certificate rejects every move that fails to preserve integrality
of that axis.
-/

namespace Levels.Sphere

def other : Dir → Dir × Dir × Dir
  | .x => (.y, .z, .all)
  | .y => (.x, .z, .all)
  | .z => (.x, .y, .all)
  | .all => (.x, .y, .z)

theorem omitted (i j : Dir) (n : j ≠ i) :
    j = (other i).1 ∨ j = (other i).2.1 ∨ j = (other i).2.2 := by
  cases i <;> cases j <;> simp_all [other]

inductive Wall
  | hit (q : Slot)
  | three (i : Dir) (a b c : Wall)

def Wall.ok (g : Zone) (T : Cell) : Wall → Bool
  | .hit q => witness g q T
  | .three i a b c =>
    a.ok g (image (other i).1 T) && b.ok g (image (other i).2.1 T) &&
      c.ok g (image (other i).2.2 T)

variable {T : Cell} {v : V} {g : Zone}

theorem Wall.sound (t : Wall) (ok : t.ok g T) (p : InCell T v) (h : Fails g v) : False := by
  induction t generalizing T v with
  | hit q => exact h.2 _ rfl (hit_ok p (i := q) ok)
  | three i a b c A B C =>
    simp only [Wall.ok, Bool.and_eq_true] at ok
    obtain ⟨j, u, r⟩ := choices h.1 i
    obtain ⟨w, e⟩ := step u
    have f := p.turn e
    have n := h.move (show w.norm = v.norm from keep_dot e e)
    rcases omitted i j r with rfl|rfl|rfl
    · exact A ok.1.1 f n
    · exact B ok.1.2 f n
    exact C ok.2 f n

theorem Wall.exclude (t : Wall) {i : Dir} (ok : t.ok g (image i T))
    (p : InCell T v) (h : Fails g v) : ¬Valid v i := by
  intro u
  obtain ⟨w, e⟩ := step u
  exact t.sound ok (p.turn e) (h.move (keep_dot e e))

def compatible (a : V) (i j k : Dir) : Bool := decide (k = i ∨ k = j ∨ 3 ∣ (normal k).dot a)

def validAxis (g : Zone) (a : V) (i j : Dir) : Bool :=
  decide ((g.size = 100 ∧ ((a.norm = 11 ∧ a = ⟨1,1,3⟩) ∨ a.norm = 2)) ∨
    (g.size = 400 ∧ (a.norm = 17 ∨ a.norm = 50))) &&
  compatible a i j .x && compatible a i j .y && compatible a i j .z && compatible a i j .all

def Guide (g : Zone) (v : V) : Prop :=
  ∃ a, Axis g a ∧ Near g v a ∧ Align v a ∧ (a.norm = 11 → a = ⟨1,1,3⟩)

theorem guided {a : V} {i j : Dir} (ok : validAxis g a i j) (h : Near g v a)
    (u : ¬Valid v i) (w : ¬Valid v j) : Guide g v := by
  simp only [validAxis, compatible, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ax, x⟩, y⟩, z⟩, b⟩ := ok
  have own : Axis g a := by
    rcases ax with ⟨s, ⟨m, _⟩|n⟩|f
    · exact Or.inl ⟨s, Or.inl m⟩
    · exact Or.inl ⟨s, Or.inr n⟩
    exact Or.inr f
  refine ⟨a, own, h, ?_, ?_⟩
  · intro k s
    have p : k ≠ i := by rintro rfl; contradiction
    have q : k ≠ j := by rintro rfl; contradiction
    unfold Valid
    cases k
    · exact (x.resolve_left p).resolve_left q
    · exact (y.resolve_left p).resolve_left q
    · exact (z.resolve_left p).resolve_left q
    exact (b.resolve_left p).resolve_left q
  intro e
  rcases ax with ⟨_, ⟨_, r⟩|n⟩|f
  · exact r
  · omega
  omega

inductive Edge | ab | bc | ca

def setEdge (T : Cell) : Edge → Cell
  | .ab => T
  | .bc => cycle T
  | .ca => cycle (cycle T)

inductive Tree
  | stop (wall : Wall)
  | tag (a : V) (i j : Dir) (A B : Wall)
  | split (side : Edge) (A B : Tree)

def Tree.ok (g : Zone) (T : Cell) : Tree → Bool
  | .stop wall => wall.ok g T
  | .tag a i j A B =>
    validAxis g a i j && near g a T && A.ok g (image i T) && B.ok g (image j T)
  | .split s A B => A.ok g (left (setEdge T s)) && B.ok g (right (setEdge T s))

theorem Tree.sound (t : Tree) (ok : t.ok g T) (p : InCell T v) (h : Fails g v) :
    Guide g v := by
  induction t generalizing T with
  | stop w => exact (w.sound ok p h).elim
  | tag a i j A B =>
    simp only [Tree.ok, Bool.and_eq_true] at ok
    exact guided ok.1.1.1 (near_ok p ok.1.1.2) (A.exclude ok.1.2 p h) (B.exclude ok.2 p h)
  | split s A B x y =>
    have u : InCell (setEdge T s) v := by
      cases s
      · exact p
      · exact p.rotate
      exact p.rotate.rotate
    obtain ⟨r, t⟩ := Bool.and_eq_true_iff.mp (show A.ok g (left (setEdge T s)) &&
      B.ok g (right (setEdge T s)) from ok)
    rcases u.split with f|f
    · exact x r f
    exact y t f

def Cert (g : Zone) : Prop :=
  ∀ v, 0 ≤ v.x → v.x ≤ v.y → v.y ≤ v.z → Fails g v → Guide g v

end Levels.Sphere
