import Density

/-!
# Counting after excluding pairs of zero residues

A row consists of a prime p and a list of later primes. Once p
is known to divide the input, it is enough to forbid zero on that
list. The other half of the step counts nonzero nonsquare residues.
All operations are proved over the full product modulus.
-/

namespace Oct.Shift.Network

open Finset

abbrev Row := ℕ × List ℕ

def Size (P : ℕ → Prop) (m k : ℕ) :=
  ∃ R : Finset (ZMod m), R.card=k ∧ ∀ n : ℕ, (n:ZMod m) ∈ R ↔ P n

theorem times {P Q : ℕ → Prop} {m k a b : ℕ} (h : Nat.Coprime m k)
    (A : Size P m a) (B : Size Q k b) : Size (fun d => P d ∧ Q d) (m*k) (a*b) := by
  obtain ⟨R,rfl,r⟩ := A
  obtain ⟨S,rfl,s⟩ := B
  let e := ZMod.chineseRemainder h
  refine ⟨(R ×ˢ S).map e.symm.toEquiv.toEmbedding,by rw [card_map,card_product],?_⟩
  intro n
  have combine : (n:ZMod (m*k))∈(R ×ˢ S).map e.symm.toEquiv.toEmbedding ↔
      (n:ZMod m)∈R ∧ (n:ZMod k)∈S := by
    rw [mem_map]
    constructor
    · rintro ⟨v,hv,hv'⟩
      change e.symm v=n at hv'
      have eq : v=((n:ZMod m),(n:ZMod k)) := by rw [←e.apply_symm_apply v,hv',map_natCast];rfl
      rw [eq,mem_product] at hv
      exact hv
    intro z
    refine ⟨((n:ZMod m),(n:ZMod k)),mem_product.mpr z,?_⟩
    change e.symm (n : ZMod m × ZMod k)=n
    rw [map_natCast]
  rw [combine,r,s]

theorem plus {P Q : ℕ → Prop} {m a b : ℕ} [NeZero m] (h : ∀ n, P n → Q n → False)
    (A : Size P m a) (B : Size Q m b) : Size (fun d => P d ∨ Q d) m (a+b) := by
  obtain ⟨R,rfl,r⟩ := A
  obtain ⟨S,rfl,s⟩ := B
  refine ⟨R∪S,card_union_of_disjoint ?_,fun n => by rw [mem_union,r,s]⟩
  apply disjoint_left.mpr
  intro x a b
  apply h x.val
  · exact (r _).mp (by simpa using a)
  exact (s _).mp (by simpa using b)

theorem zero (p : ℕ) : Size (fun d => p∣d) p 1 :=
  ⟨{0},card_singleton _,fun n => by rw [mem_singleton,ZMod.natCast_eq_zero_iff]⟩

def Cold (p d : ℕ) := ¬Root p d ∧ ¬p∣d

theorem half {p : ℕ} (h : p.Prime) (g : 2<p) : Size (Cold p) p ((p-1)/2) := by
  obtain ⟨R,c,e⟩ := Count.one h g
  have j : (0:ZMod p) ∈ R := by
    have s : ¬Root p 0 := by
      let _ : Fact p.Prime := ⟨h⟩
      rintro ⟨u,k,f⟩
      exact k (by simpa using f)
    simpa [s] using e 0
  refine ⟨R.erase 0,by rw [card_erase_of_mem j,c];omega,?_⟩
  intro d
  simp only [Cold,mem_erase,e,List.mem_singleton,forall_eq,Ne,ZMod.natCast_eq_zero_iff]
  exact and_comm

def Free : List Row → List ℕ → ℕ → Prop
  | [], _, _ => True
  | (p,S)::L, B, d =>
    if p∈B then Cold p d ∧ Free L B d
    else (Cold p d ∧ Free L B d) ∨ (p∣d ∧ Free L (S++B) d)

def weight : List Row → List ℕ → ℕ
  | [], _ => 1
  | (p,S)::L, B =>
    if p∈B then (p-1)/2 * weight L B
    else (p-1)/2 * weight L B + weight L (S++B)

def legal : List Row → Bool
  | [] => true
  | (p,_)::L =>
    decide (p.Prime ∧ 2<p ∧ p.Coprime (L.map Prod.fst).prod) && legal L

theorem counted {L : List Row} (e : legal L=true) (B : List ℕ) :
    Size (Free L B) (L.map Prod.fst).prod (weight L B) := by
  induction L generalizing B with
  | nil =>
    change Size _ 1 1
    exact ⟨{0},card_singleton _,fun n => by
      simp only [Free,mem_singleton]
      exact iff_of_true (Subsingleton.elim _ _) trivial⟩
  | cons h L ih =>
    obtain ⟨p,S⟩ := h
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨a,g,c⟩,k⟩ := e
    have d := times c (half a g) (ih k B)
    have co : 0<(L.map Prod.fst).prod := by
      by_contra! z
      have eq : (L.map Prod.fst).prod=0 := by omega
      simp [eq] at c
      omega
    let _ : NeZero (p*(L.map Prod.fst).prod) := ⟨by positivity⟩
    simp only [List.map_cons,List.prod_cons,weight]
    by_cases f : p∈B
    · rw [if_pos f]
      simpa only [show Free ((p,S)::L) B=(fun d => Cold p d ∧ Free L B d) from
        funext fun _ => by rw [Free,if_pos f]] using d
    rw [if_neg f]
    have r := times c (zero p) (ih k (S++B))
    rw [one_mul] at r
    rw [show Free ((p,S)::L) B=(fun d =>
      (Cold p d ∧ Free L B d) ∨ (p∣d ∧ Free L (S++B) d)) from
        funext fun _ => by rw [Free,if_neg f]]
    exact plus (fun _ u v => u.1.2 v.1) d r

def Restricted (L : List Row) :=
  ∀ r ∈ L, ∀ q ∈ r.2, ∀ {d : ℕ}, Eligible d → r.1∣d → q∣d → Equation d

theorem miss {L : List Row} (v : Restricted L) {d : ℕ} (h : Eligible d) (e : ¬Equation d)
    (c : ∀ p ∈ L.map Prod.fst, ¬Root p d) {B : List ℕ} (z : ∀ p ∈ B, ¬p∣d) :
    Free L B d := by
  induction L generalizing B with
  | nil => trivial
  | cons x L ih =>
    obtain ⟨p,S⟩ := x
    have k : Restricted L := fun r f => v r (List.mem_cons_of_mem _ f)
    have r : ∀ p ∈ L.map Prod.fst, ¬Root p d := fun _ f => c _ (List.mem_cons_of_mem _ f)
    have g : ¬Root p d := c p (List.mem_cons_self ..)
    rw [Free]
    split
    · exact ⟨⟨g,z p (by assumption)⟩,ih k r z⟩
    by_cases a : p∣d
    · refine Or.inr ⟨a,ih k r (fun q i => ?_)⟩
      rcases List.mem_append.mp i with j|j
      · exact fun w => e (v (p,S) (List.mem_cons_self ..) q j h a w)
      exact z q j
    exact Or.inl ⟨⟨g,a⟩,ih k r z⟩

theorem shift {P : ℕ → Prop} {m k : ℕ} [NeZero m] (h : Nat.Coprime 210 m)
    (a : Size P m k) :
    ∃ S : Finset (ZMod m), S.card=m-k ∧
      ∀ n : ℕ, (n:ZMod m) ∈ S ↔ ¬P (210*n+211) := by
  obtain ⟨R,rfl,r⟩ := a
  let e := (Units.mulLeft (ZMod.unitOfCoprime 210 h)).trans (Equiv.addRight 211)
  refine ⟨(univ \ R).map e.symm.toEmbedding,?_,?_⟩
  · rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  intro n
  have eq : e n= ((210*n+211:ℕ):ZMod m) := by
    change (↑(ZMod.unitOfCoprime 210 h) : ZMod m)*n+211=_
    rw [ZMod.coe_unitOfCoprime]
    push_cast
    rfl
  have test : (n:ZMod m)∈(univ \ R).map e.symm.toEmbedding ↔ e n∉R := by
    simp only [mem_map,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,u⟩
      change e.symm x=n at u
      rwa [←u,e.apply_symm_apply]
    intro v
    exact ⟨_,v,e.symm_apply_apply n⟩
  rw [test,eq,r]

def ordered : List Row → Bool
  | [] => true
  | (_,S)::L => S.all (fun q => (L.map Prod.fst).contains q) && ordered L

def Avoid (L : List Row) (B : List ℕ) (d : ℕ) :=
  ∀ r ∈ L, ¬Root r.1 d ∧ (r.1∈B → ¬r.1∣d) ∧ (r.1∣d → ∀ q ∈ r.2, ¬q∣d)

theorem read {L : List Row} (o : ordered L=true) (k : legal L=true)
    (B : List ℕ) (d : ℕ) : Free L B d ↔ Avoid L B d := by
  induction L generalizing B with
  | nil => simp [Free,Avoid]
  | cons t L ih =>
    obtain ⟨p,S⟩ := t
    simp only [ordered,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at o
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at k
    have a := ih o.2 k.2
    have j : p∣d → ¬Root p d :=
      fun f g => (hit_of_root k.1.1 g).1 (by change (p:ℤ)∣d;exact_mod_cast f)
    rw [Free]
    constructor
    · intro f
      have h : Avoid L B d ∧ ¬Root p d ∧ (p∈B → ¬p∣d) ∧ (p∣d → ∀ q∈S, ¬q∣d) := by
        by_cases x : p∈B
        · rw [if_pos x] at f
          exact ⟨(a B).mp f.2,f.1.1,fun _ => f.1.2,fun l => (f.1.2 l).elim⟩
        rw [if_neg x] at f
        rcases f with f|⟨z,g⟩
        · exact ⟨(a B).mp f.2,f.1.1,fun _ => f.1.2,fun l => (f.1.2 l).elim⟩
        have v := (a (S++B)).mp g
        refine ⟨?_,j z,fun l => (x l).elim,?_⟩
        · intro r u
          have w := v r u
          exact ⟨w.1,fun i => w.2.1 (List.mem_append.mpr (Or.inr i)),w.2.2⟩
        intro _ q i
        obtain ⟨r,u,rfl⟩ := List.mem_map.mp (o.1 _ i)
        exact (v r u).2.1 (List.mem_append.mpr (Or.inl i))
      intro r u
      rcases List.mem_cons.mp u with rfl|g
      · exact h.2
      exact h.1 _ g
    intro f
    have w := f _ (List.mem_cons_self ..)
    have v : Avoid L B d := fun r u => f r (List.mem_cons_of_mem _ u)
    split
    · exact ⟨⟨w.1,w.2.1 (by assumption)⟩,(a _).mpr v⟩
    by_cases x : p∣d
    · refine Or.inr ⟨x,(a _).mpr ?_⟩
      intro r u
      have g := v _ u
      refine ⟨g.1,fun i => ?_,g.2.2⟩
      rcases List.mem_append.mp i with z|z
      · exact w.2.2 x _ z
      exact g.2.1 z
    exact Or.inl ⟨⟨w.1,x⟩,(a _).mpr v⟩

def Column (p : ℕ) (S : List ℕ) :=
  ∀ q ∈ S, ∀ {d : ℕ}, Eligible d → p∣d → q∣d → Equation d

theorem insert {p q : ℕ} {S : List ℕ}
    (a : ∀ {d : ℕ}, Eligible d → p∣d → q∣d → Equation d)
    (c : Column p S) : Column p (q::S) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|f
  · exact @a
  exact c _ f

theorem empty (p : ℕ) : Column p [] := by simp [Column]

theorem prepend {p : ℕ} {S : List ℕ} {L : List Row}
    (a : Column p S) (h : Restricted L) : Restricted ((p,S)::L) := by
  intro r i
  rcases List.mem_cons.mp i with rfl|f
  · exact a
  exact h _ f

theorem none : Restricted [] := by simp [Restricted]

end Oct.Shift.Network
