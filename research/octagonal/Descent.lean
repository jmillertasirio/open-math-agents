import Transport

/-!
# Elimination at two primes

A realized pair of labels has one low direction and two high
directions. Each positive label has a move at 3 or at one of
the two primes such that every possible destination has smaller
rank. No positive label can occur.
-/

namespace Oct.Shift.Lattice.Joint

structure Edge where
  A : M
  u : ℤ
  v : ℤ

structure Program where
  rank : ℕ → ℕ → ℕ
  op : ℕ → ℕ → ℕ
  move : ℕ → ℕ → Edge

def down (x y : ℕ) := 0<x ∧ x<y

instance (x y : ℕ) : Decidable (down x y) := by unfold down;infer_instance

def forward (_p q : ℕ) (F G : Index) (R : ℕ → ℕ → ℕ) (i j : ℕ) (r : ℕ) (u : ℤ) :=
  let A := F.move i
  let s := G.get j
  let y := F.next i
  let z := image q A s.v u
  sends q A s.v u && decide (down (R y (G.find ⟨(F.get y).i,z⟩)) r)

def turnAt (p q : ℕ) (F G : Index) (i j : ℕ) (t : Edge) :=
  good t.A 3 && (t.A.ev (lo (F.get i).i)).vanish 3 &&
    sends p t.A (F.get i).v t.u && sends q t.A (G.get j).v t.v

def smaller (p q : ℕ) (F G : Index) (R : ℕ → ℕ → ℕ) (i j : ℕ) (r : ℕ) (t : Edge) :=
  let v := image p t.A (F.get i).v t.u
  let w := image q t.A (G.get j).v t.v
  turnAt p q F G i j t && (List.range 3).all fun k =>
    decide (down (R (F.find ⟨k,v⟩) (G.find ⟨k,w⟩)) r)

def shorten (p q : ℕ) (F G : Index) (R : Program) (i j : ℕ) :=
  let e := R.move i j
  let r := R.rank i j
  if R.op i j=0 then forward p q F G R.rank i j r e.v
  else if R.op i j=1 then forward q p G F (fun x y => R.rank y x) j i r e.u
  else smaller p q F G R.rank i j r e

variable {d p q i j : ℕ} {F G : Index} {x : V} {r : ℕ} {u : ℤ} {t : Edge}

theorem ahead {R : ℕ → ℕ → ℕ} (a : Sound p d F) (b : Sound q d G) (c : p.Coprime q)
    (s : Ready d x) (l : Has p F x i) (m : Has q G x j)
    (g : forward p q F G R i j r u=true) :
    ∃ y i' j', Ready d y ∧ Has p F y i' ∧ Has q G y j' ∧ down (R i' j') r := by
  obtain ⟨y,e,h,f⟩ := a.step x i s l
  obtain ⟨k,k₀,w⟩ := b.covers y e
  have z : Has q G y k := ⟨k₀,w⟩
  simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at g
  refine ⟨y,_,k,e,f,z,?_⟩
  have f₀ := g.2
  rw [agree a b f z,←locate b c.isCoprime m z h g.1,b.search k k₀] at f₀
  exact f₀

theorem transport (a : Sound p d F) (b : Sound q d G)
    (s : Ready d x) (l : Has p F x i) (m : Has q G x j)
    (g : turnAt p q F G i j t=true) :
    ∃ y i' j', Ready d y ∧ Has p F y i' ∧ Has q G y j' ∧ t.A.ev x=y.scale 3 ∧
    (F.get i').v=image p t.A (F.get i).v t.u ∧
    (G.get j').v=image q t.A (G.get j).v t.v := by
  simp only [turnAt,Bool.and_eq_true,vanish_iff] at g
  obtain ⟨_,y,e,f⟩ := send a.ram s (by decide) g.1.1.1 (l.2.1.div g.1.1.2)
  obtain ⟨k,k₀,z⟩ := a.covers y e
  obtain ⟨o,o₀,w⟩ := b.covers y e
  have h : Has p F y k := ⟨k₀,z⟩
  have n : Has q G y o := ⟨o₀,w⟩
  exact ⟨y,k,o,e,h,n,f,locate a (a.ram.cp3 (firstLevel a.ram.prime)) l h f g.1.2,
    locate b (b.ram.cp3 (firstLevel b.ram.prime)) m n f g.2⟩

theorem across {R : ℕ → ℕ → ℕ} (a : Sound p d F) (b : Sound q d G)
    (s : Ready d x) (l : Has p F x i) (m : Has q G x j)
    (g : smaller p q F G R i j r t=true) :
    ∃ y i' j', Ready d y ∧ Has p F y i' ∧ Has q G y j' ∧ down (R i' j') r := by
  simp only [smaller,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at g
  obtain ⟨y,k,o,e,h,n,_,f,z⟩ := transport a b s l m g.1
  have w := g.2 (F.get k).i (a.low k h.1)
  rw [←f,←z,show F.find ⟨(F.get k).i,(F.get k).v⟩=k from a.search k h.1,
    agree a b h n,show G.find ⟨(G.get o).i,(G.get o).v⟩=o from b.search o n.1] at w
  exact ⟨y,k,o,e,h,n,w⟩

theorem drop {R : Program} (a : Sound p d F) (b : Sound q d G) (c : p.Coprime q)
    (s : Ready d x) (l : Has p F x i) (m : Has q G x j)
    (g : shorten p q F G R i j=true) :
    ∃ y i' j', Ready d y ∧ Has p F y i' ∧ Has q G y j' ∧ down (R.rank i' j') (R.rank i j) := by
  simp only [shorten] at g
  split at g
  · exact ahead a b c s l m g
  split at g
  · obtain ⟨y,j',i',f,z,w,v⟩ := ahead b a c.symm s m l g
    exact ⟨y,i',j',f,w,z,v⟩
  exact across a b s l m g

def Survivors (p q d : ℕ) (F G : Index) (R : Program) :=
  ∀ x i j, Ready d x → Has p F x i → Has q G x j → R.rank i j=0

theorem survive {R : Program} (a : Sound p d F) (b : Sound q d G) (c : p.Coprime q)
    (h : ∀ i j, i<F.n → j<G.n → (F.get i).i=(G.get j).i →
      R.rank i j≠0 → shorten p q F G R i j=true) : Survivors p q d F G R := by
  intro x i j s l m
  generalize r : R.rank i j=k
  induction k using Nat.strong_induction_on generalizing x i j with
  | h k ih =>
    by_contra! f
    obtain ⟨y,v,w,e,z,u,t₀⟩ := drop a b c s l m (h _ _ l.1 m.1 (agree a b l m) (r.symm ▸ f))
    rw [r] at t₀
    exact (Nat.ne_of_gt t₀.1) (ih _ t₀.2 y v w e z u rfl)

end Oct.Shift.Lattice.Joint
