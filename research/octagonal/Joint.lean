import Descent

/-!
# Forcing lines from a pair of high directions

On the surviving sites the ordered pair of high directions determines
an axis. As in the single-prime case we use the two moves at 3 to
improve divisibility of a cross product simultaneously at all sites.
-/

namespace Oct.Shift.Lattice.Joint

structure Path where
  edge : Edge
  dest : ℕ
  f : ℕ

structure Axis where
  dir : V
  bez : V
  a : Path
  b : Path
  k : ℤ

structure Hints where
  owner : V → V → ℕ
  get : ℕ → Axis

def Hints.axis (L : Hints) (F G : Index) (i j : ℕ) :=
  L.get (L.owner (F.get i).v (G.get j).v)

def matchesPath (p q : ℕ) (F G : Index) (L : Hints) (i j : ℕ) (a : Path) :=
  let t := a.edge
  let v := image p t.A (F.get i).v t.u
  let w := image q t.A (G.get j).v t.v
  turnAt p q F G i j t && decide (L.owner v w=a.dest)

def row (L : Hints) (a : Path) := pull a.edge.A (L.get a.dest).dir a.f

def locked (p q : ℕ) (F G : Index) (L : Hints) (i j : ℕ) : Bool :=
  let s := L.axis F G i j
  decide (s.bez.dot s.dir=1) && decide (0≤K s.dir ∧ K s.dir≤210000000000) &&
  matchesPath p q F G L i j s.a && matchesPath p q F G L i j s.b &&
  decide (s.k%3≠0) && decide ((row L s.a).cross (row L s.b)=s.dir.scale s.k)

def check (p q : ℕ) (F G : Index) (R : Program) (L : Hints) (i j : ℕ) :=
  if (F.get i).i=(G.get j).i then
    if R.rank i j=0 then locked p q F G L i j else shorten p q F G R i j
  else true

def rowOK (p q : ℕ) (F G : Index) (R : Program) (L : Hints) (i : ℕ) :=
  (List.range G.n).all (check p q F G R L i)

def Tracks (p q d : ℕ) (F G : Index) (L : Hints) (n : ℕ) :=
  ∀ x i j, Ready d x → Has p F x i → Has q G x j →
    (x.cross (L.axis F G i j).dir).divides (3^n)

variable {d p q i j n : ℕ} {F G : Index} {L : Hints} {x : V}

theorem next {t : Path} (a : Sound p d F) (b : Sound q d G)
    (ih : Tracks p q d F G L n) (s : Ready d x) (l : Has p F x i) (m : Has q G x j)
    (h : matchesPath p q F G L i j t=true) : (3:ℤ)^(n+1) ∣ (row L t).dot x := by
  simp only [matchesPath,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨y,k,o,e,u,v,g,f,z⟩ := transport a b s l m h.1
  have w := ih _ _ _ e u v
  rw [Hints.axis,f,z,h.2] at w
  unfold row pull
  rw [row_eval,g,dot_right,pow_succ']
  apply mul_dvd_mul_left
  have r := dot_of_dvd (basis t.f) w.1 w.2.1 w.2.2
  rw [show ((L.get t.dest).dir.cross (basis t.f)).dot y =
    (basis t.f).dot (y.cross (L.get t.dest).dir) by simp only [V.dot,V.cross];ring]
  exact r

theorem forced (a : Sound p d F) (b : Sound q d G)
    (ok : ∀ x i j, Ready d x → Has p F x i → Has q G x j → locked p q F G L i j=true) :
    False := by
  have all (n : ℕ) : Tracks p q d F G L n := by
    induction n with
    | zero => intro x i j _ _ _;simp [V.divides]
    | succ n ih =>
      intro x i j s l m
      have z := ok x i j s l m
      simp only [locked,Bool.and_eq_true,decide_eq_true_eq] at z
      obtain ⟨⟨⟨⟨_,u⟩,v⟩,w⟩,e⟩ := z
      have r := two_rows (next a b ih s l m u) (next a b ih s l m v)
      rw [e,show x.cross ((L.axis F G i j).dir.scale (L.axis F G i j).k)=
        (x.cross (L.axis F G i j).dir).scale (L.axis F G i j).k by
          apply V.ext <;> simp only [V.cross,V.scale] <;> ring] at r
      exact div_cancel ((Int.prime_three.coprime_iff_not_dvd.mpr
        (mt Int.dvd_iff_emod_eq_zero.mp w)).symm.pow_right) r
  obtain ⟨x,s⟩ := a.ram.start
  obtain ⟨i,l⟩ := a.covers x s
  obtain ⟨j,m⟩ := b.covers x s
  have z := ok x i j s l m
  simp only [locked,Bool.and_eq_true,decide_eq_true_eq] at z
  have e := proportional z.1.1.1.1.1 (exact_zero fun n => all n x i j s l m)
  have h := s.norm
  rw [e,scale] at h
  exact scale_out a.ram h z.1.1.1.1.2.1 z.1.1.1.1.2.2

theorem close {R : Program} (a : Sound p d F) (b : Sound q d G) (c : p.Coprime q)
    (g : (List.range F.n).all (rowOK p q F G R L)=true) : False := by
  simp only [rowOK,List.all_eq_true,List.mem_range,check] at g
  have v : Survivors p q d F G R := by
    apply survive a b c
    intro i j h f e t
    simpa only [e,if_true,if_neg t] using g i h j f
  apply forced (L:=L) a b
  intro x i j r h f
  simpa only [agree a b h f,if_true,v x i j r h f] using g i h.1 j f.1

/-- The low five bits of a word store the deletion rank. The next
entry selects a prime or one of the four moves at 3. The remaining
fields suggest normalization multipliers. -/
def decodeEdge (p a : ℕ) (moves : ℕ → M) : Edge :=
  let v := a/32/6
  let i := a/32%6
  ⟨moves (i-2),(v%p:ℕ),(if i=0 then v else v/p:ℕ)⟩

def decode (p : ℕ) (moves : ℕ → M) (data : ℕ → ℕ → ℕ) : Program :=
  ⟨fun i j => data i j%32,fun i j => data i j/32%6,
    fun i j => decodeEdge p (data i j) moves⟩

def route (n m i₁ i₂ j₁ j₂ : ℕ) (data : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i < n ∧ j < m then
    if i < i₁ then data (i*j₁+j)
    else if i < i₂ then data (i₁*j₁+(i-i₁)*(j₂-j₁)+j-j₁)
    else data (i₁*j₁+(i₂-i₁)*(j₂-j₁)+(i-i₂)*(m-j₂)+j-j₂)
  else 1

def path (moves : ℕ → M) (i u v d f : ℕ) : Path := ⟨⟨moves i,u,v⟩,d,f⟩

end Oct.Shift.Lattice.Joint
