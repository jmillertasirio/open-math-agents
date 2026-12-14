import Products

/-!
# Pairing the binary representations

Assume the parity equation is false. We use two involutions on triples
with X² + 35Y² + 280Z² = 4m. The first has no fixed point. The fixed
points of the second are exactly the points with Z = 0. This argument
also applies inside any subset preserved by both involutions.
-/

namespace Oct.Shift.Pairing

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal

def norm (t : V) := t.x^2+35*t.y^2+280*t.z^2

structure Base (m : ℕ) (t : V) : Prop where
  value : norm t=4*m
  odd : t.y%2=1
  same : t.x%4=t.y%4

structure Point (m : ℕ) (t : V) : Prop extends Base m t where
  line : 3∣t.y+t.z

structure Bad (m : ℕ) : Prop where
  eligible : Eligible m
  miss : ¬Equation m

variable {m : ℕ} {t : V}

theorem Bad.unit (b : Bad m) : (m:ℤ)%3=1 ∧ ¬(5:ℤ)∣m ∧ ¬(7:ℤ)∣m := by
  have f := (residues b.eligible.2.choose_spec).1
  have z := f.units
  have co := (residues b.eligible.2.choose_spec).2.1
  have v : ¬5 ∣ m := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp
    (co.of_dvd_right (by decide : 5∣35)).symm
  have w : ¬7 ∣ m := (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mp
    (co.of_dvd_right (by decide : 7∣35)).symm
  have low := z.1
  omega

theorem Bad.avoid (b : Bad m) (p : Base m t) : t.x%3≠t.y%3 := by
  intro h
  apply b.miss
  have e := p.value
  have o := p.odd
  have a := p.same
  obtain ⟨r,f⟩ : 12 ∣ t.x-t.y := by omega
  have v : t.x=12*r+t.y := by omega
  unfold norm at e
  rw [v] at e
  exact ⟨2*r+t.y,t.z,2*r-t.y,by linear_combination e,by omega⟩

theorem Bad.residue (b : Bad m) (p : Base m t) :
    (t.z%3=0 ∧ t.y%3=0 ∧ t.x%3≠0) ∨
    (t.z%3≠0 ∧ t.y%3≠0 ∧ (t.x+t.y)%3=0) := by
  have v := p.value
  unfold norm at v
  have f := b.avoid p
  have g := b.unit.1
  have u : ∀ a : ℤ, (a%3=0 ∧ a^2%3=0) ∨ (a%3≠0 ∧ a^2%3=1) := by
    intro a
    rw [sq,Int.mul_emod]
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with w|w|w <;> rw [w] <;> decide
  have j := u t.x
  have k := u t.y
  have l := u t.z
  omega

/-- The involution of the last two coordinates. -/
def turn (t : V) : V := ⟨t.x,(-t.y+8*t.z)/3,(t.y+t.z)/3⟩

theorem turn_eq (p : Point m t) :
    (turn t).x=t.x ∧ 3*(turn t).y= -t.y+8*t.z ∧ 3*(turn t).z=t.y+t.z := by
  have l := p.line
  unfold turn
  dsimp
  omega

theorem turned (p : Point m t) : Point m (turn t) := by
  obtain ⟨a,c,d⟩ := turn_eq p
  have e := p.value
  have o := p.odd
  have t₀ := p.same
  refine ⟨⟨?_,by omega,by omega⟩,by omega⟩
  unfold norm at e ⊢
  rw [a]
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  linear_combination 9*e + 35*(3*(turn t).y-t.y+8*t.z)*c + 280*(3*(turn t).z+t.y+t.z)*d

theorem turn_twice (p : Point m t) : turn (turn t)=t := by
  obtain ⟨a,c,d⟩ := turn_eq p
  obtain ⟨e,f,g⟩ := turn_eq (turned p)
  exact V.ext (by omega) (by omega) (by omega)

theorem turn_free (p : Point m t) : turn t≠t := by
  intro h
  have c := (turn_eq p).2.2
  rw [h] at c
  have := p.odd
  omega

/-- On the other side only the sign of Z needs to be chosen. -/
def reflect (t : V) : V := ⟨(t.x-35*t.y)/6,-(t.x+t.y)/6,t.z⟩

def flip (t : V) : V := ⟨t.x,t.y,-t.z⟩

def align (t : V) : V := if 3 ∣ t.y+t.z then t else flip t

def step (t : V) : V := if 3 ∣ t.y then flip t else align (reflect t)

theorem reflect_eq (b : Bad m) (p : Point m t) (y : ¬3∣t.y) :
    6*(reflect t).x=t.x-35*t.y ∧ 6*(reflect t).y= -(t.x+t.y) ∧ (reflect t).z=t.z := by
  have s := ((b.residue p.toBase).resolve_left (fun k => y
    (Int.dvd_of_emod_eq_zero k.2.1))).2.2
  have o := p.odd
  have f := p.same
  have e : (t.x+t.y)%2=0 := by omega
  have d : 6 ∣ t.x+t.y := by clear * - e s; omega
  constructor
  · exact Int.mul_ediv_cancel' (show 6∣t.x-35*t.y by clear * - d;omega)
  exact ⟨Int.mul_ediv_cancel' (dvd_neg.mpr d),rfl⟩

theorem reflected (b : Bad m) (p : Point m t) (y : ¬3∣t.y) : Base m (reflect t) := by
  obtain ⟨a,c,d⟩ := reflect_eq b p y
  have e := p.value
  have o := p.odd
  have t₀ := p.same
  refine ⟨?_,by omega,by omega⟩
  unfold norm at e ⊢
  rw [d]
  apply mul_left_cancel₀ (by decide : (36:ℤ)≠0)
  linear_combination 36*e + (6*(reflect t).x+t.x-35*t.y)*a + 35*(6*(reflect t).y-t.x-t.y)*c

theorem flipped (p : Base m t) : Base m (flip t) :=
  ⟨by simpa [norm,flip] using p.value,p.odd,p.same⟩

theorem aligned (b : Bad m) (p : Base m t) : Point m (align t) := by
  have f := b.residue p
  unfold align
  split
  · exact ⟨p,by assumption⟩
  refine ⟨flipped p,?_⟩
  simp only [flip]
  rcases (show t.y%3=0 ∨ t.y%3=1 ∨ t.y%3=2 by omega) with hy|hy|hy <;>
    rcases (show t.z%3=0 ∨ t.z%3=1 ∨ t.z%3=2 by omega) with hz|hz|hz <;> omega

theorem stepped (b : Bad m) (p : Point m t) : Point m (step t) := by
  have w := p.line
  unfold step
  split
  · exact ⟨flipped p.toBase,by simp only [flip];omega⟩
  exact aligned b (reflected b p (by assumption))

theorem step_eq (b : Bad m) (p : Point m t) (y : ¬3∣t.y) :
    6*(step t).x=t.x-35*t.y ∧ 6*(step t).y= -(t.x+t.y) ∧
    ((step t).z=t.z ∨ (step t).z= -t.z) := by
  obtain ⟨a,c,d⟩ := reflect_eq b p y
  rw [step,if_neg y,align]
  split
  · exact ⟨a,c,Or.inl d⟩
  exact ⟨a,c,Or.inr (congrArg Neg.neg d)⟩

theorem step_twice (b : Bad m) (p : Point m t) : step (step t)=t := by
  by_cases y : 3∣t.y
  · rw [show step t = flip t by rw [step, if_pos y],step,if_pos (show 3∣(flip t).y from y)]
    simp [flip]
  obtain ⟨a,c,d⟩ := step_eq b p y
  have q := stepped b p
  have w := p.line
  have z := q.line
  have y' : ¬3∣(step t).y := by omega
  obtain ⟨e,f,g⟩ := step_eq b q y'
  have k := (stepped b q).line
  exact V.ext (by omega) (by omega) (by omega)

theorem step_fixed (b : Bad m) (p : Point m t) : step t=t ↔ t.z=0 := by
  by_cases y : 3∣t.y
  · rw [step,if_pos y]
    constructor
    · intro e
      have : -t.z=t.z := congrArg V.z e
      omega
    · exact fun k => V.ext rfl rfl (by simp [flip,k])
  have u := p.line
  refine iff_of_false ?_ (by omega)
  intro h
  have c := (step_eq b p y).2.1
  rw [h] at c
  have x : t.x= -7*t.y := by omega
  have r := p.value
  unfold norm at r
  rw [x,show (-7*t.y)^2=49*t.y^2 by ring] at r
  have j := b.unit.2.2
  omega

theorem finite (m : ℕ) : Set.Finite {t : V | Point m t} := by
  let A := Set.Icc (-(4*(m:ℤ))) (4*m)
  have bound : ∀ x : ℤ, x^2 ≤ 4*(m:ℤ) → x ∈ A := by
    intro x h
    change -(4*(m:ℤ)) ≤ x ∧ x ≤ 4*(m:ℤ)
    constructor <;> nlinarith
  have l : Set.Finite A := Set.finite_Icc _ _
  let pack (a : ℤ × ℤ × ℤ) : V := ⟨a.1,a.2.1,a.2.2⟩
  apply ((l.prod (l.prod l)).image pack).subset
  intro t p
  have h := (show Point m t from p).value
  unfold norm at h
  exact ⟨(t.x,t.y,t.z),⟨bound _ (by nlinarith [sq_nonneg t.y,sq_nonneg t.z]),
    bound _ (by nlinarith [sq_nonneg t.x,sq_nonneg t.y,sq_nonneg t.z]),
    bound _ (by nlinarith [sq_nonneg t.x,sq_nonneg t.y,sq_nonneg t.z])⟩,rfl⟩

/-- Count modulo two, first on the whole set and then after erasing one point. -/
theorem paired {α : Type} [DecidableEq α] (s : Finset α) (r : α) (u : r ∈ s)
    (a b : α → α) (ma : ∀ t ∈ s, a t ∈ s) (mb : ∀ t ∈ s, b t ∈ s)
    (ia : ∀ t ∈ s, a (a t)=t) (ib : ∀ t ∈ s, b (b t)=t) (fa : ∀ t ∈ s, a t ≠ t)
    (fb : b r=r) : ∃ t ∈ s, b t=t ∧ t≠r := by
  have zero : ∀ (w : Finset α) (g : α → α), (∀ i ∈ w, g i ∈ w) →
      (∀ i ∈ w, g (g i)=i) → (∀ i ∈ w, g i ≠ i) → (∑ _i ∈ w, (1:ZMod 2))=0 := by
    intro w g mg ig fg
    apply Finset.sum_involution (fun i _ => g i)
    · intros; decide
    · exact fun i hi _ => fg i hi
    · exact mg
    · exact ig
  by_contra! f
  have z := zero s a ma ia fa
  have k : (∑ _i ∈ s.erase r, (1:ZMod 2))=0 := by
    apply zero _ b
    · intro i hi
      obtain ⟨d,e⟩ := Finset.mem_erase.mp hi
      refine Finset.mem_erase.mpr ⟨?_,mb _ e⟩
      intro q
      exact d ((ib _ e).symm.trans ((congrArg b q).trans fb))
    · exact fun i hi => ib i (Finset.mem_of_mem_erase hi)
    · intro i hi q
      exact (Finset.mem_erase.mp hi).1 (f i (Finset.mem_of_mem_erase hi) q)
  rw [← Finset.add_sum_erase s _ u,k,add_zero] at z
  exact one_ne_zero z

theorem second {C : V → Prop} (b : Bad m) (p : Point m t) (z : t.z=0) (c : C t)
    (ct : ∀ v, Point m v → C v → C (turn v))
    (cs : ∀ v, Point m v → C v → C (step v)) :
    ∃ v, Point m v ∧ v.z=0 ∧ C v ∧ v≠t := by
  classical
  let s := ((finite m).toFinset).filter C
  have mem (v : V) : v ∈ s ↔ Point m v ∧ C v := by simp [s]
  have a : ∀ i ∈ s, turn i ∈ s := by
    intro i u
    obtain ⟨l,r⟩ := (mem i).mp u
    exact (mem _).mpr ⟨turned l,ct _ l r⟩
  have d : ∀ i ∈ s, step i ∈ s := by
    intro i u
    obtain ⟨l,r⟩ := (mem i).mp u
    exact (mem _).mpr ⟨stepped b l,cs _ l r⟩
  obtain ⟨v,e,f,g⟩ := paired s t ((mem _).mpr ⟨p,c⟩) turn step a d
    (fun _ i => turn_twice ((mem _).mp i).1) (fun _ i => step_twice b ((mem _).mp i).1)
    (fun _ i => turn_free ((mem _).mp i).1) ((step_fixed b p).mpr z)
  obtain ⟨l,r⟩ := (mem v).mp e
  exact ⟨v,l,(step_fixed b l).mp f,r,g⟩

theorem five (b : Bad m) (p : Point m t) : (step t).x%5=t.x%5 := by
  by_cases y : 3∣t.y
  · rw [step,if_pos y];rfl
  have e := (step_eq b p y).1
  omega

theorem seven (b : Bad m) (p : Point m t) :
    (step t).x%7=(if 3∣t.y then t.x else -t.x)%7 := by
  by_cases y : 3∣t.y
  · rw [step,if_pos y,if_pos y];rfl
  have e := (step_eq b p y).1
  rw [if_neg y]
  omega

theorem endpoints (b : Bad m) (s : Products.Split m) : ∃ t, Point m t ∧ t.z=0 := by
  have odd := Products.odd_divisor b.eligible (dvd_refl m)
  have r := (Products.decompose odd s).resolve_left (fun h => b.miss (Products.solve b.eligible h))
  obtain ⟨x,y,w|w,a,o⟩ := Products.half_iff.mp r
  · obtain ⟨u,e,h⟩ : ∃ u : ℤ, u^2=x^2 ∧ u%4=y%4 := by
      by_cases g : x%4=y%4
      · exact ⟨x,rfl,g⟩
      exact ⟨-x,by ring,by omega⟩
    let t : V := ⟨u,y,0⟩
    have p : Base m t := ⟨by simp [norm,t,e,w],o,h⟩
    have d := b.residue p
    exact ⟨t,⟨p,by dsimp [t] at *;omega⟩,rfl⟩
  · obtain ⟨u,t⟩ := b.eligible.2
    have v : (u:ℤ)^2*m ≡ 1 [ZMOD 5] :=
      (show (u:ℤ)^2*m ≡ 1 [ZMOD 210] by exact_mod_cast t).of_dvd (by decide)
    have e : 4*((u:ℤ)^2*m)=5*(u*x)^2+7*(u*y)^2 := by linear_combination (u:ℤ)^2*w
    have c := Binary.squares5 ((u:ℤ)*y)
    have := v.eq
    omega

theorem distinct (b : Bad m) (p : Point m t) (z : t.z=0) :
    ∃ v, Point m v ∧ v.z=0 ∧ v.x%5=t.x%5 ∧ v≠t :=
  second (C:=fun v => v.x%5=t.x%5) b p z rfl (fun _ _ h => h)
    (fun _ q h => (five b q).trans h)


end Oct.Shift.Pairing
