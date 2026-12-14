import RDescent

/-!
# Forced cycles in the remaining cells

Every edge is checked with a single additional permitted destination.
Returning to the initial cell makes the product act indefinitely on
integral points. Its characteristic identity and fixed line finish
the argument in Orbit.
-/

namespace Coupled.Ram

structure Hop where
  next : Cell
  code : ℕ
  product : M

def itinerary (F : Grid) (book bits : ℕ) (a : Cell) (x : Axis) :
    List Hop → Cell → M → ℤ → Bool
  | [], c, P, k => decide (c=a) && axisTest P k x
  | e::L, c, P, k =>
    let s := retrieve book e.code
    check F bits c e.next s && decide (s.j.A.mul P=e.product) &&
      itinerary F book bits a x L e.next e.product (k*s.j.d)

def Travel (n : ℕ) (F : Grid) (a c : Cell) (P : M) (k : ℤ) : Prop :=
  ∀ t : V, Point n t ∧ Holds F a t →
    ∃ u, (Point n u ∧ Holds F c u) ∧ P.ev t = u.scale k

theorem follow {n bits : ℕ} {F : Grid} {a c b : Cell} {P : M} {k : ℤ} {e : PathStep}
    (g : Data n F) (v : Valid n F bits) (h : Travel n F a c P k)
    (p : check F bits c b e = true) :
    Travel n F a b (e.j.A.mul P) (k*e.j.d) := by
  intro t ht
  obtain ⟨u,⟨pt,atU⟩,act⟩ := h t ht
  obtain ⟨y,py,eq,_,hy⟩ := checked g v pt atU p
  refine ⟨_,⟨py,hy⟩,?_⟩
  rw [ev_mul,act,right_scale,eq]
  apply V.ext <;> simp only [V.scale] <;> ring

theorem journey {n book bits : ℕ} {F : Grid} {a c : Cell} {P : M} {k : ℤ}
    {L : List Hop} {x : Axis} (g : Data n F) (bad : Failure n) (v : Valid n F bits)
    (h : Travel n F a c P k) (p : itinerary F book bits a x L c P k = true) :
    Blocked n F a := by
  induction L generalizing c P k with
  | nil =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    rcases p with ⟨rfl,b⟩
    intro t pt r
    exact no_cycle bad b (fun u hu => hu.1) h t ⟨pt,r⟩
  | cons e L ih =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    have step := follow g v h p.1.1
    rw [p.1.2] at step
    exact ih step p.2

structure Route where
  c : Cell
  x : Axis
  L : List Hop

def routes (F : Grid) (book : ℕ) : List Route → ℕ → Option ℕ
  | [], bits => some bits
  | r::L, bits =>
    if member F r.c=true ∧ itinerary F book bits r.c r.x r.L r.c ident 1 = true then
      routes F book L (write F bits r.c)
    else none

theorem routes_sound {n book bits out : ℕ} {F : Grid} (g : Data n F) (bad : Failure n)
    {R : List Route} (v : Valid n F bits) (c : routes F book R bits = some out) :
    Valid n F out := by
  induction R generalizing bits with
  | nil => simp only [routes,Option.some.injEq] at c; exact c ▸ v
  | cons r R ih =>
    rw [routes] at c
    split at c
    · rename_i p
      apply ih _ c
      apply store g v (inside p.1)
      apply journey g bad v _ p.2
      intro t ht
      exact ⟨t,ht,by rw [ev_id]; apply V.ext <;> simp [V.scale]⟩
    · contradiction

end Coupled.Ram
