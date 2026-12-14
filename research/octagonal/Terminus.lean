import Joins

/-!
# Two forced moves at three

For each surviving label specify a primitive direction w. Each of two
moves has a uniquely determined label at its destination. Pull back a
linear form vanishing on the destination direction through each move.
The cross product of the two resulting forms is a multiple of w by a
unit at three. This improves divisibility of t × w by a power of
three to divisibility by the next power, simultaneously for all t.

The last step only needs the earlier bounded result at the small
norm of w. The norm of the original point has no upper bound.
-/

namespace Oct.Shift.Lattice

theorem scale_out {d p : ℕ} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) {m k : ℤ} (e : k^2*m=d)
    (low : 0 ≤ m) (sm : m≤210000000000) : False := by
  by_cases hm : m=1
  · exact b.fail (square_case b.eligible k (by simpa [hm] using e))
  have cast : (m.toNat:ℤ)=m := Int.toNat_of_nonneg low
  have elig : Eligible m.toNat := by
    obtain ⟨_,r,h⟩ := b.eligible
    refine ⟨by omega,r*k.natAbs,?_⟩
    have eq : (r*k.natAbs)^2*m.toNat=r^2*d := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [mul_pow,cast,sq_abs, mul_assoc,e]
    rwa [eq]
  obtain ⟨x,y,z,a,u⟩ := small elig (by omega)
  rw [cast] at a
  have odd : k%2=1 := by
    have h := b.low
    by_contra f
    have even : (2:ℤ)∣k := Int.dvd_of_emod_eq_zero (by omega)
    have g : (2:ℤ) ∣ d := e ▸ dvd_mul_of_dvd_left (dvd_pow even (by decide)) _
    omega
  refine b.fail ⟨x*k,y*k,z*k,?_,?_⟩
  · linear_combination k^2*a+4*e
  · rw [Int.mul_emod,odd,u]
    decide

theorem exact_zero {v : V} (h : ∀ n : ℕ, v.divides (3^n)) : v=V.zero := by
  have f (a : ℤ) (p : ∀ n : ℕ, (3:ℤ)^n∣a) : a=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (p a.natAbs)
    rw [Int.natAbs_pow]
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _)
  exact V.ext (f _ fun n => (h n).1) (f _ fun n => (h n).2.1) (f _ fun n => (h n).2.2)

theorem proportional {x v a : V} (unit : a.dot v=1) (z : x.cross v=V.zero) :
    x=v.scale (a.dot x) := by
  have w : x.sub (v.scale (a.dot x))=(a.cross (x.cross v)) := by
    apply V.ext <;> simp only [V.sub,V.dot,V.scale,V.cross] at *
    · linear_combination -x.x*unit
    · linear_combination -x.y*unit
    · linear_combination -x.z*unit
  rw [z] at w
  apply V.ext
  · simpa [V.sub,V.cross,V.zero,sub_eq_zero] using congrArg V.x w
  · simpa [V.sub,V.cross,V.zero,sub_eq_zero] using congrArg V.y w
  · simpa [V.sub,V.cross,V.zero,sub_eq_zero] using congrArg V.z w

structure Arrow where
  step : Three
  j : ℕ
  f : ℕ

structure Pin where
  dir : V
  bez : V
  a : Arrow
  b : Arrow
  k : ℤ

structure Locks where
  atIndex : ℕ → Pin
  owner : V → ℕ

def validArrow (p q : ℤ) (L : Locks) (s : Site) (a : Arrow) : Bool :=
  step3 p q s a.step && decide (a.j=L.owner (target q s a.step))

def form (L : Locks) (a : Arrow) := pull a.step.A (L.atIndex a.j).dir a.f

def pinned (p q : ℤ) (C : Table) (L : Locks) (j : ℕ) : Bool :=
  let s := C.get j
  let v := L.atIndex j
  normal p q s.v && decide (L.owner s.v=j) &&
  decide (v.bez.dot v.dir=1) && decide (0≤K v.dir ∧ K v.dir≤210000000000) &&
  validArrow p q L s v.a && validArrow p q L s v.b &&
  decide (v.k%3≠0) && decide ((form L v.a).cross (form L v.b) = v.dir.scale v.k)

def HoldsAt (d : ℕ) (q : ℤ) (C : Table) (L : Locks) (n : ℕ) :=
  ∀ x, Ready d x → ∀ j, j<C.n → (C.get j).atPoint q x →
  (x.cross (L.atIndex j).dir).divides (3^n)

theorem next_multiple {d p : ℕ} {q : ℤ} {C : Table} {L : Locks} {n : ℕ}
    {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (l : Level p q) (cov : Cover d q C)
    (ok : ∀ i, i<C.n → pinned p q C L i=true) (k : HoldsAt d q C L n)
    {x : V} {s : Site} {a : Arrow} (r : Ready d x) (h : s.atPoint q x)
    (z : validArrow p q L s a=true) :
    (3:ℤ)^(n+1)∣(form L a).dot x := by
  simp only [validArrow,Bool.and_eq_true,decide_eq_true_eq] at z
  obtain ⟨v,y,ry,e,t⟩ := act3 b l r h z.1
  obtain ⟨j,hj,g⟩ := cov y ry
  have o := ok j hj
  simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at o
  have eq := same l o.1.1.1.1.1.1.1 v g.2 t
  have w : a.j=j := z.2.trans ((congrArg L.owner eq.symm).trans o.1.1.1.1.1.1.2)
  have d' := k y ry j hj g
  unfold form pull
  rw [w,row_eval,e,dot_right,pow_succ']
  apply mul_dvd_mul_left
  have target := dot_of_dvd (basis a.f) d'.1 d'.2.1 d'.2.2
  rw [show ((L.atIndex j).dir.cross (basis a.f)).dot y =
    (basis a.f).dot (y.cross (L.atIndex j).dir) by simp only [V.dot,V.cross];ring]
  exact target

theorem finish {d p : ℕ} {q : ℤ} {C : Table} {L : Locks}
    {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (l : Level p q) (cov : Cover d q C)
    (test : (List.range C.n).all (pinned p q C L)=true) : False := by
  simp only [List.all_eq_true,List.mem_range] at test
  have all (n : ℕ) : HoldsAt d q C L n := by
    induction n with
    | zero => intro x _ i _ _; simp [V.divides]
    | succ n ih =>
      intro x r i hi a
      have z := test _ hi
      simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at z
      obtain ⟨⟨⟨⟨_,u⟩,v⟩,w⟩,e⟩ := z
      have m := two_rows (next_multiple b l cov test ih r a u)
        (next_multiple b l cov test ih r a v)
      rw [e,show x.cross ((L.atIndex i).dir.scale (L.atIndex i).k)=
        (x.cross (L.atIndex i).dir).scale (L.atIndex i).k by
          apply V.ext <;> simp only [V.cross,V.scale] <;> ring] at m
      have pr : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact div_cancel ((pr.coprime_iff_not_dvd.mpr
        (mt Int.dvd_iff_emod_eq_zero.mp w)).symm.pow_right) m
  obtain ⟨x,r⟩ := b.start
  obtain ⟨i,hi,a⟩ := cov x r
  have z := test _ hi
  simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at z
  have eq := proportional z.1.1.1.1.1.2 (exact_zero fun n => all n x r i hi a)
  have h := r.norm
  rw [eq,scale] at h
  exact scale_out b h z.1.1.1.1.2.1 z.1.1.1.1.2.2

end Oct.Shift.Lattice
