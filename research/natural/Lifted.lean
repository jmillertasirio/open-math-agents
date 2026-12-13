import OrbitCore

/-!
# Recovering a second projective digit

A move with numerator A and denominator p gives more information than
just the point modulo p. If A t = p y and y lies on the line r modulo p,
then every row (e × r) A annihilates t modulo p². Use one such row for
each of the two p-moves. Their cross product is a multiple of t modulo p².
Under any subsequent move both the forward and transposed congruences
must hold.
-/
namespace Projective.Lift

theorem square_inverse {a p i : ℤ} (f : a*i ≡ 1 [ZMOD p]) :
    a*(i*(2-a*i)) ≡ 1 [ZMOD p^2] := by
  rw [Int.modEq_iff_dvd] at f ⊢
  rw [show 1-a*(i*(2-a*i))=(1-a*i)^2 by ring]
  exact pow_dvd_pow_of_dvd f 2

theorem inverse_norm {B : Book} {n : ℕ} {t : V}
    (cfg : Setup B n) (pt : Pt n t) :
    ∃ i : ℤ, norm t*i ≡ 1 [ZMOD (B.p:ℤ)^2] := by
  have h := cfg.ok
  simp only [ready,projects,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : 0<(B.p:ℤ) := h.1.1.1.1
  have known : norm t%B.p∈B.residues := by rw [pt.eqn];exact cfg.hit
  let j := (norm t%B.p).toNat
  have je : (j:ℤ)=norm t%B.p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have jm : j∈List.range B.p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos (norm t) hp;omega)
  have inv := List.all_eq_true.mp h.1.2.2 _ jm
  have nz : norm t%B.p≠0 := fun e => h.1.2.1.1 (e ▸ known)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at inv
  obtain ⟨a,_⟩ := inv.resolve_left (by omega)
  have eq : norm t*invAt B j ≡ 1 [ZMOD (B.p:ℤ)] := by
    rw [je] at a
    unfold Int.ModEq
    rw [Int.mul_emod,← Int.emod_emod (norm t) (B.p:ℤ),←Int.mul_emod,a]
    have : 1<(B.p:ℤ) := by have := Int.emod_lt_of_pos (norm t) hp;have := Int.emod_nonneg (norm t) hp.ne';omega
    exact (Int.emod_eq_of_lt (by decide) this).symm
  exact ⟨_,square_inverse eq⟩

theorem normal_of {B : Book} {n : ℕ} {t f g : V}
    (cfg : Setup B n) (pt : Pt n t)
    (hf : f.dot t%((B.p:ℤ)^2)=0) (hg : g.dot t%((B.p:ℤ)^2)=0) :
    Line ((B.p:ℤ)^2) (f.cross g) t := by
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr hf
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr hg
  have id : (f.cross g).scale (norm t) =
      (t.scale ((f.cross g).dot t)).add
        ((((g.cross t).scale (f.dot t)).add ((t.cross f).scale (g.dot t))).scale (-1)) := by
    apply V.ext <;> simp only [V.dot,V.scale,V.add,V.cross,norm] <;> ring
  rw [ha,hb] at id
  obtain ⟨i,hi⟩ := inverse_norm cfg pt
  refine ⟨(f.cross g).dot t*i,?_⟩
  have l : red ((f.cross g).scale (norm t)) ((B.p:ℤ)^2)=
      red (t.scale ((f.cross g).dot t)) ((B.p:ℤ)^2) := by
    rw [id]
    generalize ((B.p:ℤ)^2)=q
    have cancel (x y z : ℤ) : (x + (y*(q*a)+z*(q*b))*(-1))%q=x%q := by
      rw [show (y*(q*a)+z*(q*b))*(-1)=(-(y*a+z*b))*q by ring]
      simp
    apply V.ext <;> simp only [red,V.add,V.scale] <;> exact cancel _ _ _
  have eq := red_right l i
  rw [scale2,scale2,red_factor _ hi] at eq
  exact eq

def testRow (p : ℤ) (A : M) (r : V) : V :=
  let a := (ident.u.cross r).row A
  let b := (ident.v.cross r).row A
  if red a p ≠ V.zero then a
  else if red b p ≠ V.zero then b
  else (ident.w.cross r).row A

theorem row_zero {p : ℤ} {A : M} {t y r : V} (eq : A.ev t=y.scale p)
    (tag : Line p y r) : (testRow p A r).dot t%(p^2)=0 := by
  have h (v : V) : ((v.cross r).row A).dot t%(p^2)=0 := by
    obtain ⟨k,e⟩ := tag
    have f : (v.cross r).dot y%p=(v.cross r).dot (r.scale k)%p := red_dot e _
    rw [right_scale,show (v.cross r).dot r=0 by simp only [V.dot,V.cross]; ring,mul_zero,Int.zero_emod] at f
    rw [dot_row,eq,right_scale,sq]
    exact Int.dvd_iff_emod_eq_zero.mp (mul_dvd_mul_left _ (Int.dvd_iff_emod_eq_zero.mpr f))
  unfold testRow
  dsimp only
  split
  · exact h _
  split <;> exact h _

theorem cross_mod {p : ℤ} {a b c d : V} (h : red a p=red b p) (k : red c p=red d p) :
    red (a.cross c) p=red (b.cross d) p := by
  have ax : a.x ≡ b.x [ZMOD p] := congrArg V.x h
  have ay : a.y ≡ b.y [ZMOD p] := congrArg V.y h
  have az : a.z ≡ b.z [ZMOD p] := congrArg V.z h
  have cx : c.x ≡ d.x [ZMOD p] := congrArg V.x k
  have cy : c.y ≡ d.y [ZMOD p] := congrArg V.y k
  have cz : c.z ≡ d.z [ZMOD p] := congrArg V.z k
  exact V.ext ((ay.mul cz).sub (az.mul cy)) ((az.mul cx).sub (ax.mul cz)) ((ax.mul cy).sub (ay.mul cx))

theorem transport {q d : ℤ} {t u v y : V} {A : M} (h : Line q u t)
    (k : Line q v y) (e : A.ev t=y.scale d) : red ((A.ev u).cross v) q=V.zero := by
  obtain ⟨a,ha⟩ := h.symm_map A
  obtain ⟨b,hb⟩ := k
  rw [cross_mod ha hb,e,scale2,cross_scale,show y.cross y=V.zero by simp [V.cross,V.zero,mul_comm]]
  simp [V.zero,V.scale,red]

end Projective.Lift
/- First level descent and the two rows used for lifting. -/
namespace Projective.Lift

def precheck (B : Book) (s : State) (c : Cell) : Bool :=
  if c.rank=0 then conflict c.rows (c.code >>> 10)
  else if c.rank=255 then true
  else verifyLane B s c.lane && contact c (reach B s c.lane) (c.code >>> 10)

def prechecked (B : Book) := B.states.all fun s => (s.cells B.b).all (precheck B s)

theorem before_ok {n : ℕ} {B : Book} {s : State} {t : V} {c : Cell}
    (ok : prechecked B) (live : Live B n s c t) : precheck B s c :=
  List.all_eq_true.mp (List.all_eq_true.mp ok _ live.loc.mem) _ live.mem

theorem remains {n : ℕ} {B : Book} (cfg : Setup B n) (ok : prechecked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) : c.rank=255 := by
  suffices aux : ∀ r : ℕ, ∀ {s t c}, Live B n s c t → c.rank=r → c.rank=255 from
    aux _ live rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s t c v e
    have h := before_ok ok v
    unfold precheck at h
    split at h
    · exact (conflict_false v.pos h).elim
    split at h
    · assumption
    obtain ⟨lane,h⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨s',f,y,A,d,w,z,p,q⟩ := go cfg v.loc c.lane lane
    rcases inspect h z (compatible v.pos w.pos p q) with l|l
    · rw [←e] at ih
      have g := ih f.rank l w rfl
      unfold Cell.rank at l g
      omega
    exact l.1

def weight (B : Book) (i : ℕ) : ℤ := if i<2 then 3 else B.p

theorem fixed_step {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) (i : ℕ) (h : verifyLane B s i) :
    ∃ s' c y, ∃ (A : M), Live B n s' c y ∧ (A,c)∈reach B s i ∧
      A.ev t=y.scale (weight B i) ∧ 0<weight B i := by
  have hp : 0<(B.p:ℤ) := by
    have r := cfg.ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1.1.1.1
  unfold reach weight
  unfold verifyLane at h
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h
    refine ⟨u,c,y,_,g,w,?_,?_⟩ <;> split_ifs <;> first | exact f | decide | omega
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h
    refine ⟨u,c,y,_,g,w,?_,?_⟩ <;> split_ifs <;> first | exact f | decide | omega
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h
    refine ⟨u,c,y,_,g,w,?_,?_⟩ <;> split_ifs <;> first | exact f | exact hp | omega
  obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h
  refine ⟨u,c,y,_,g,w,?_,?_⟩ <;> split_ifs <;> first | exact f | exact hp | omega

def arrivals (B : Book) (s : State) (A : M) (j : ℕ) : List (M × V × Cell) :=
  (links (targetsp B s A) j).flatMap fun l =>
    match l.toState B with
    | none => []
    | some e => (e.cells B.b).map fun c => (l.P.mul A,e.r,c)

theorem reach_row {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {A : M} {k : ℕ} (check : validp B s A k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P A,s'.r,c)∈arrivals B s A k ∧
      (P.mul A).ev t=y.scale B.p := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [validp,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨v,pv,eq,f,w⟩ := move_p loc.pt loc.tag r.1.1.1.2 check.1.1 check.1.2
  obtain ⟨u,hu,a,b⟩ := project r.1.2 r.1.1.1.1 cfg.hit pv
  have hg : red (A.tr.ev u) B.p=V.zero := (b.symm_map A.tr).divisible f
  obtain ⟨l,hl,s',hs,_,hy⟩ := link_sound (x:=(red ((A.ev s.w).scale B.b) 3,u)) check.2
    (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true hg⟩,rfl⟩) pv ⟨w,a⟩
  obtain ⟨c,hc⟩ := land cfg hy
  refine ⟨s',c,l.P.ev v,l.P,hc,List.mem_flatMap.mpr ⟨l,hl,?_⟩,by rw [ev_mul,eq,scale_ev]⟩
  rw [hs]
  exact List.mem_map.mpr ⟨c,hc.mem,rfl⟩

def indexed (B : Book) (c : Cell) (R : List V) : List (M × V × Cell) → ℕ → Bool
  | [], _ => true
  | (A,r,e)::L, w =>
    if e.rank=255 then
      (decide (testRow B.p A r ∈ R) || conflict (combination c.rows e.rows A) (w%16777216)) &&
        indexed B c R L (w >>> 24)
    else indexed B c R L w

theorem indexed_sound {B : Book} {c e : Cell} {R : List V} {A : M}
    {w : ℕ} {r t : V} {L : List (M × V × Cell)}
    (h : indexed B c R L w) (ha : (A,r,e)∈L) (k : e.rank=255)
    (ok : Positive t (combination c.rows e.rows A)) : testRow B.p A r∈R := by
  induction L generalizing w with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨M,u,f⟩ := a
    rw [indexed] at h
    split at h
    next p =>
      obtain ⟨z,h⟩ := (Bool.and_eq_true ..).mp h
      rcases List.mem_cons.mp ha with g|g
      · cases g
        rw [Bool.or_eq_true,decide_eq_true_eq] at z
        exact z.resolve_right (conflict_false ok)
      exact ih h g
    next p =>
      rcases List.mem_cons.mp ha with g|g
      · cases g
        contradiction
      exact ih h g

theorem identify {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {s : State} {c : Cell} {t : V} (live : Live B n s c t)
    {A : M} {k w : ℕ} {R : List V} (f : validp B s A k)
    (h : indexed B c R (arrivals B s A k) w) :
    ∃ a ∈ R, a.dot t%((B.p:ℤ)^2)=0 := by
  obtain ⟨s',e,y,P,hy,hm,eq⟩ := reach_row cfg live.loc f
  have hp : 0<(B.p:ℤ) := by
    have r := cfg.ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1.1.1.1
  exact ⟨_,indexed_sound h hm (remains cfg ok hy) (compatible live.pos hy.pos eq hp),
    row_zero eq hy.loc.tag.2⟩

end Projective.Lift
/- The second level of the certificate. -/
namespace Projective.Lift

structure Mark where
  u : V
  code : ℕ

def Mark.cell (v : Mark) : Cell := ⟨[],v.code⟩

structure Frame where
  left : List V
  right : List V
  first : ℕ
  second : ℕ
  marks : List Mark

abbrev Atlas := List (List Frame)

def entry (T : Atlas) (c : Cell) : Frame :=
  let group := T[c.code >>> 15]?.getD []
  group[(c.code >>> 10)%32]?.getD ⟨[],[],0,0,[]⟩

def complete (B : Book) (s : State) (c : Cell) (F : Frame) : Bool :=
  (F.marks.any fun v => decide (v.u=V.zero)) ||
  validp B s s.A s.l₂ && validp B s s.B s.l₃ &&
    indexed B c F.left (arrivals B s s.A s.l₂) F.first &&
    indexed B c F.right (arrivals B s s.B s.l₃) F.second &&
    F.left.all fun a => F.right.all fun b => F.marks.any fun v => decide (v.u=a.cross b)

structure Found (B : Book) (T : Atlas) (n : ℕ) (s : State) (c : Cell) (t : V) (v : Mark) : Prop where
  point : Live B n s c t
  mem : v∈(entry T c).marks
  tag : Line ((B.p:ℤ)^2) v.u t

theorem locate {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {s : State} {c : Cell} {t : V} (live : Live B n s c t)
    {T : Atlas} (h : complete B s c (entry T c)) : ∃ v, Found B T n s c t v := by
  simp only [complete,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|h
  · obtain ⟨v,hv,e⟩ := List.any_eq_true.mp h
    rw [decide_eq_true_eq] at e
    exact ⟨v,live,hv,0,by rw [e]; simp [V.scale,V.zero,red]⟩
  obtain ⟨f,hf,zf⟩ := identify cfg ok live h.1.1.1.1 h.1.1.2
  obtain ⟨g,hg,zg⟩ := identify cfg ok live h.1.1.1.2 h.1.2
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 _ hf) _ hg)
  rw [decide_eq_true_eq] at e
  exact ⟨v,live,hv,by rw [e];exact normal_of cfg live.loc.pt zf zg⟩

def adjacent (q d : ℤ) (A : M) (u v : V) : Bool :=
  decide (red ((A.ev u).cross v) q=V.zero) &&
  (!form d A || decide (red ((A.tr.ev v).cross u) q=V.zero))

theorem adjacent_of {q d : ℤ} {A : M} {t y u v : V} (h : Line q u t)
    (k : Line q v y) (e : A.ev t=y.scale d) : adjacent q d A u v := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  refine ⟨transport h k e,?_⟩
  by_cases f : form d A
  · exact Or.inr (transport k h (back f e))
  exact Or.inl (by simpa using f)

def tracked (T : Atlas) (L : List (M × Cell)) : List (M × Cell × Mark) :=
  L.flatMap fun (A,c) =>
    if c.rank=255 then (entry T c).marks.map fun v => (A,c,v) else []

theorem track {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {T : Atlas} {s : State} {c : Cell} {t : V} {v : Mark} (a : Found B T n s c t v)
    {A : M} {L : List (M × Cell)} (h : (A,c)∈L) : (A,c,v)∈tracked T L := by
  refine List.mem_flatMap.mpr ⟨_,h,?_⟩
  simp only [remains cfg ok a.point,if_true]
  exact List.mem_map.mpr ⟨_,a.mem,rfl⟩

def compareEdges (q d : ℤ) (c : Cell) (v : Mark) :
    List (M × Cell × Mark) → ℕ → Bool
  | [], _ => true
  | (A,e,b)::L, w =>
    if b.cell.rank < v.cell.rank ∨ ¬adjacent q d A v.u b.u then compareEdges q d c v L w
    else ((decide (v.cell.rank=255) && aligned A v.cell.axis b.cell.axis) ||
      conflict (combination c.rows e.rows A) (w%16777216)) &&
      compareEdges q d c v L (w >>> 24)

theorem inspectEdges {q d : ℤ} {c e : Cell} {v b : Mark} {w : ℕ} {t : V} {A : M}
    {L : List (M × Cell × Mark)}
    (h : compareEdges q d c v L w) (ha : (A,e,b)∈L)
    (adj : adjacent q d A v.u b.u) (ok : Positive t (combination c.rows e.rows A)) :
    b.cell.rank < v.cell.rank ∨
      (v.cell.rank=255 ∧ aligned A v.cell.axis b.cell.axis) := by
  induction L generalizing w with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨M,f,u⟩ := x
    rw [compareEdges] at h
    split at h
    next p =>
      rcases List.mem_cons.mp ha with g|g
      · cases g
        exact Or.inl (p.resolve_right (not_not.mpr adj))
      exact ih h g
    next p =>
      obtain ⟨z,h⟩ := (Bool.and_eq_true ..).mp h
      rcases List.mem_cons.mp ha with g|g
      · cases g
        rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
        exact Or.inr (z.resolve_right (conflict_false ok))
      exact ih h g

def checkMark (B : Book) (T : Atlas) (s : State) (c : Cell) (v : Mark) : Bool :=
  let q := (B.p:ℤ)^2
  let m := v.cell
  if m.rank=255 then
    (valid3 B s s.g s.l₀ && valid3 B s s.h s.l₁) &&
    ((decide (0<norm m.axis) && decide (norm m.axis≤12000000002)) && independent s.g s.h m.axis) &&
    compareEdges q 3 c v (tracked T (both B s)) (v.code >>> 64)
  else verifyLane B s m.lane &&
    compareEdges q (weight B m.lane) c v (tracked T (reach B s m.lane)) (v.code >>> 10)

def refineCell (B : Book) (T : Atlas) (s : State) (c : Cell) :=
  let F := entry T c
  if c.rank=255 then complete B s c F && F.marks.all (checkMark B T s c) else true

def passed (B : Book) (T : Atlas) : Bool :=
  B.states.all fun s => (s.cells B.b).all (refineCell B T s)

theorem available {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {T : Atlas} (pass : passed B T) {s : State} {c : Cell} {t : V}
    (live : Live B n s c t) :
    (∃ v, Found B T n s c t v) ∧ ∀ v ∈ (entry T c).marks, checkMark B T s c v := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pass _ live.loc.mem) _ live.mem
  simp only [refineCell,remains cfg ok live,if_true,Bool.and_eq_true] at h
  exact ⟨locate cfg ok live h.1,List.all_eq_true.mp h.2⟩

end Projective.Lift
/- Descent on the lifted cells, followed by the two-mirror argument. -/
namespace Projective.Lift

theorem persists {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {T : Atlas} (pass : passed B T) {s : State} {c : Cell} {t : V} {v : Mark}
    (live : Found B T n s c t v) : v.cell.rank=255 := by
  suffices aux : ∀ r : ℕ, ∀ {s c t v}, Found B T n s c t v → v.cell.rank=r → v.cell.rank=255 from
    aux _ live rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s c t v a e
    have h := (available cfg ok pass a.point).2 _ a.mem
    unfold checkMark at h
    dsimp only at h
    split at h
    · assumption
    obtain ⟨lane,h⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨s',f,y,A,w,z,p,q⟩ := fixed_step cfg a.point.loc v.cell.lane lane
    obtain ⟨u,hu⟩ := (available cfg ok pass w).1
    have g := inspectEdges h (track cfg ok hu z) (adjacent_of a.tag hu.tag p)
      (compatible a.point.pos w.pos p q)
    rcases g with l|l
    · rw [←e] at ih
      have g := ih u.cell.rank l hu rfl
      unfold Cell.rank at l g
      omega
    exact l.1

theorem always {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {T : Atlas} (pass : passed B T) {s : State} {c : Cell} {t : V} {v : Mark}
    (a : Found B T n s c t v) :
    (valid3 B s s.g s.l₀ ∧ valid3 B s s.h s.l₁) ∧
    ((0<norm v.cell.axis ∧ norm v.cell.axis≤12000000002) ∧ independent s.g s.h v.cell.axis) ∧
    compareEdges ((B.p:ℤ)^2) 3 c v (tracked T (both B s)) (v.code >>> 64) := by
  have h := (available cfg ok pass a.point).2 _ a.mem
  simp only [checkMark,persists cfg ok pass a,if_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem powers_lift {B : Book} {n : ℕ} (cfg : Setup B n) (ok : prechecked B)
    {T : Atlas} (pass : passed B T) (k : ℕ) {s : State} {c : Cell} {t : V} {v : Mark}
    (live : Found B T n s c t v) : ∃ u : V, t.cross v.cell.axis=u.scale (3^k) := by
  induction k generalizing s t c v with
  | zero => exact ⟨t.cross v.cell.axis,by simp [V.scale]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih live
    have ne : (3:ℤ)^k≠0 := pow_ne_zero _ (by decide)
    obtain ⟨flag,⟨_,det⟩,h⟩ := always cfg ok pass live
    have side {g : V} {j : ℕ} (f : valid3 B s g j)
        (sub : ∀ a∈reach3 B s g j, a∈both B s) : g.dot u%3=0 := by
      obtain ⟨s',b,y,P,w,m,e,hx,fp,co⟩ := go3 cfg live.point.loc f
      obtain ⟨d,hd⟩ := (available cfg ok pass w).1
      obtain ⟨z,hz⟩ := ih hd
      have a := inspectEdges h (track cfg ok hd (sub _ m)) (adjacent_of live.tag hd.tag e)
        (compatible live.point.pos w.pos e (by decide))
      have eq : d.cell.rank=v.cell.rank := (persists cfg ok pass hd).trans (persists cfg ok pass live).symm
      have f := a.resolve_left (not_lt.mpr eq.ge)
      exact mirror_zero hx fp (cross_step ne co f.2 e hu hz)
    obtain ⟨v,hv⟩ := pin det
      (side flag.1 (fun _ h => List.mem_append_left _ h))
      (side flag.2 (fun _ h => List.mem_append_right _ h)) (orth_axis ne hu)
    exact ⟨v,by rw [hu,hv,scale2,pow_succ,mul_comm]⟩

def group (B : Book) (T : Atlas) (L : List State) :=
  L.all fun s => valid B s &&
    (s.cells B.b).all (precheck B s) && (s.cells B.b).all (refineCell B T s)

theorem groups {B : Book} {T : Atlas} (g : B.blocks.all (group B T)) :
    B.states.all (valid B) ∧ prechecked B ∧ passed B T := by
  have h {s : State} (hs : s∈B.states) : (valid B s ∧ (s.cells B.b).all (precheck B s)) ∧
      (s.cells B.b).all (refineCell B T s) := by
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hs
    have f := List.all_eq_true.mp (List.all_eq_true.mp g l hl) s h
    simp only [Bool.and_eq_true] at f
    exact f
  exact ⟨List.all_eq_true.mpr (fun _ h' => (h h').1.1),
    List.all_eq_true.mpr (fun _ h' => (h h').1.2),List.all_eq_true.mpr (fun _ h' => (h h').2)⟩

theorem conclude {B : Book} {T : Atlas} (r : ready B) (g : B.blocks.all (group B T))
    {n : ℕ} (hit : Hit B n) : 0<OeisA160324.a n := by
  by_cases l : 1000000000<n
  · apply counted
    by_contra bad
    obtain ⟨p,ok,pass⟩ := groups g
    have cfg : Setup B n := ⟨r,hit,p,bad⟩
    obtain ⟨s,t,loc,pr⟩ := initial r hit
    obtain ⟨c,hc⟩ := land cfg loc
    obtain ⟨v,hv⟩ := (available cfg ok pass hc).1
    obtain ⟨lo,hi⟩ := (always cfg ok pass hv).2.1.1
    exact Nat.not_le.mpr l (short loc.pt pr (parallel (fun k => powers_lift cfg ok pass k hv)) lo hi)
  exact NaturalIndices.initial (by omega)

end Projective.Lift
