import Branches

/-!
# Recover the next digit from two p-moves

Let A t = p y and B t = p z. A row perpendicular to y modulo q,
pulled back by A, annihilates t modulo pq. Likewise for z. The cross
product of the two rows gives the normalized input direction once the
chart checks succeed. This replaces a search through p² lifts by the
product of the two usually much smaller lists of possible endpoints.
-/

namespace Oct.Shift.Lattice

def basis (i : ℕ) : V :=
  if i=0 then ⟨1,0,0⟩ else if i=1 then ⟨0,1,0⟩ else ⟨0,0,1⟩

def pull (A : M) (v : V) (j : ℕ) := (v.cross (basis j)).row A

theorem perpendicular {q : ℤ} {v y : V} (r : Ray q y v) (w : V) :
    q∣(v.cross w).dot y := by
  obtain ⟨k,_,x,rfl⟩ := r
  refine ⟨(x.cross w).dot y,?_⟩
  simp only [V.cross,V.dot,V.add,V.scale]
  ring

theorem pulled {p q : ℤ} {x y v : V} {A : M} (e : A.ev x=y.scale p)
    (r : Ray q y v) (j : ℕ) :
    p*q∣(pull A v j).dot x := by
  unfold pull
  rw [row_eval,e,dot_right]
  exact mul_dvd_mul_left p (perpendicular r _)

theorem two_rows {q : ℤ} {r s t : V} (h : q∣r.dot t) (k : q∣s.dot t) :
    (t.cross (r.cross s)).divides q := by
  have e : t.cross (r.cross s)=(r.scale (s.dot t)).sub (s.scale (r.dot t)) := by
    apply V.ext <;> simp only [V.cross,V.dot,V.scale,V.sub] <;> ring
  rw [e]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_right h _),
    dvd_sub (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_right h _),
    dvd_sub (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_right h _)⟩

theorem reduced {q : ℤ} {t v : V} (k : ℤ) (h : (t.cross v).divides q) :
    (t.cross ((v.scale k).red q)).divides q := by
  let u := (v.scale k).quot q
  have e : t.cross ((v.scale k).red q) =
      ((t.cross v).scale k).add ((u.cross t).scale q) := by
    apply V.ext <;> simp only [u,V.cross,V.scale,V.add,V.red,V.quot,Int.emod_def] <;> ring
  rw [e]
  exact div_add (div_mul h _) (div_scale _ _)

structure PickRow where
  f : ℕ
  g : ℕ
  u : ℤ
  data : ℕ

def hint (p q : ℤ) (T : Table) (a b : Arm) (i j : ℕ) (r : PickRow) : V :=
  let x := pull a.A (T.get i).v r.f
  let y := pull b.A (T.get j).v r.g
  (((x.cross y).scale r.u).red (p*q))

structure Pairing where
  a : Arm
  b : Arm
  pick : ℕ → ℕ → PickRow

def checkOne (p h : ℤ) (T : Table) (g : Guide) (sk : Stage)
    (c : Site) (z : Pairing) : Bool :=
  compatible p h g c z.a && compatible p h g c z.b &&
  (choices p h T g c z.a).all fun i =>
    (choices p h T g c z.b).all fun j =>
      let r := z.pick i j
      offer p (p*(p*h)) sk ⟨c.i,hint p (p*h) T z.a z.b i j r⟩ r.data

theorem checkOne_sound {d p : ℕ} {h : ℤ} {T : Table} {g : Guide} {c : Site}
    {z : Pairing} {x : V} {sk : Stage}
    (b : Bad d p) (l : h=1 ∨ Level p h)
    (cov : Cover d (p*h) T) (prep : prepared p h T g=true)
    (r : Ready d x) (a : c.atPoint (p*h) x)
    (ok : checkOne p h T g sk c z=true) :
    ∃ w : Site, w.atPoint (p*(p*h)) x ∧ ∃ data, offer p (p*(p*h)) sk w data=true := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨i,ui,y,ey,ry⟩ := hits b l cov prep r a ok.1.1
  obtain ⟨j,uj,w,ew,rw⟩ := hits b l cov prep r a ok.1.2
  have o := ok.2 i ui j uj
  refine ⟨⟨c.i,hint p (p*h) T z.a z.b i j (z.pick i j)⟩,⟨a.1,?_⟩,_,o⟩
  simp only [offer,Bool.and_eq_true] at o
  have hl : Level p (p*h) := by
    rcases l with e|k
    · rw [e,mul_one]; exact firstLevel b.prime
    · exact k.up
  exact from_cross hl.up (not_zero b r) o.1.2
    (reduced _ (two_rows (pulled ey ry _) (pulled ew rw _)))

theorem lift_cover {d p : ℕ} {h : ℤ} {T : Table} {g : Guide} {sk : Stage}
    {f : ℕ → Pairing} (b : Bad d p) (l : h=1 ∨ Level p h)
    (cov : Cover d (p*h) T) (prep : prepared p h T g=true)
    (ok : (List.range T.n).all (fun i => checkOne p h T g sk (T.get i) (f i))=true) :
    Cover d (p*(p*h)) sk.T := by
  have hl : Level p (p*h) := by
    rcases l with e|k
    · rw [e,mul_one]; exact firstLevel b.prime
    · exact k.up
  apply winners b hl.up
  intro x r
  obtain ⟨i,w,a⟩ := cov x r
  exact checkOne_sound b l cov prep r a (List.all_eq_true.mp ok i (List.mem_range.mpr w))

end Oct.Shift.Lattice
