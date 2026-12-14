import Lattice

/-! Normalization over a prime power, including the three possible directions at 3. -/

namespace Oct.Shift.Lattice

structure Level (p q : ℤ) : Prop where
  prime : Prime p
  large : 1<p
  divides : p∣q
  power : ∃ k : ℕ, q=p^k

theorem firstLevel {p : ℕ} (u : p.Prime) : Level p p :=
  ⟨Int.prime_iff_natAbs_prime.mpr u,by exact_mod_cast u.one_lt,dvd_refl _,1,by ring⟩

theorem Level.up {p q : ℤ} (l : Level p q) : Level p (p*q) := by
  obtain ⟨k,e⟩ := l.power
  exact ⟨l.prime,l.large,dvd_mul_right _ _,k+1,by rw [e,pow_succ']⟩

theorem Level.cp {p q a : ℤ} (l : Level p q) (h : ¬p∣a) : IsCoprime a q := by
  obtain ⟨k,e⟩ := l.power
  rw [e]
  exact (l.prime.coprime_iff_not_dvd.mpr h).symm.pow_right

def normal (p q : ℤ) (s : V) : Bool :=
  decide (s.red q=s) && (decide (s.x=1) ||
    (decide (s.x%p=0) && (decide (s.y=1) || (decide (s.y%p=0) && decide (s.z=1)))))

def Pivot (p : ℤ) (s : V) : Prop :=
  s.x=1 ∨ p∣s.x ∧ (s.y=1 ∨ p∣s.y ∧ s.z=1)

theorem normal_iff {p q : ℤ} {s : V} : normal p q s=true ↔ s.red q=s ∧ Pivot p s := by
  simp only [normal,Pivot,Bool.and_eq_true,Bool.or_eq_true_iff,decide_eq_true_eq,
    Int.dvd_iff_emod_eq_zero]

theorem lows {q : ℤ} {s t : V} (h : (t.sub s).divides q) : s.red q=t.red q :=
  V.ext (Int.modEq_iff_dvd.mpr h.1) (Int.modEq_iff_dvd.mpr h.2.1)
    (Int.modEq_iff_dvd.mpr h.2.2)

theorem cmp {p q : ℤ} {v w : V}
    (l : Level p q) (a : normal p q v=true) (b : normal p q w=true)
    (h : (v.cross w).divides q) : v=w := by
  obtain ⟨av,j⟩ := normal_iff.mp a
  obtain ⟨bw,k⟩ := normal_iff.mp b
  have u : ¬p∣(1:ℤ) := fun g => not_le.mpr l.large (Int.le_of_dvd (by decide) g)
  have t : (v.cross w).divides p := div_drop l.divides h
  suffices e : (w.sub v).divides q from av.symm.trans ((lows e).trans bw)
  rcases j with i|⟨ix,j|⟨iy,j⟩⟩ <;> rcases k with r|⟨rx,s|⟨ry,s⟩⟩
  · simp only [V.divides,V.cross,i,r,one_mul,mul_one] at h
    exact ⟨by simp [V.sub,i,r],h.2.2,by simpa [V.sub] using dvd_sub_comm.mp h.2.1⟩
  · have z := t.2.2
    simp only [V.cross,i,s,one_mul] at z
    exact (u ((dvd_sub_left (dvd_mul_of_dvd_right rx v.y)).mp z)).elim
  · have z := t.2.1
    simp only [V.cross,i,s,one_mul] at z
    exact (u ((dvd_sub_right (dvd_mul_of_dvd_right rx v.z)).mp z)).elim
  · have z := t.2.2
    simp only [V.cross,j,r,one_mul] at z
    exact (u ((dvd_sub_right (dvd_mul_of_dvd_left ix w.y)).mp z)).elim
  · simp only [V.divides,V.cross,j,s,one_mul,mul_one] at h
    exact ⟨dvd_sub_comm.mp h.2.2,by simp [V.sub,j,s],h.1⟩
  · have z := t.1
    simp only [V.cross,j,s,one_mul] at z
    exact (u ((dvd_sub_left (dvd_mul_of_dvd_right ry v.z)).mp z)).elim
  · have z := t.2.1
    simp only [V.cross,j,r,one_mul] at z
    exact (u ((dvd_sub_left (dvd_mul_of_dvd_left ix w.z)).mp z)).elim
  · have z := t.1
    simp only [V.cross,j,s,one_mul] at z
    exact (u ((dvd_sub_right (dvd_mul_of_dvd_left iy w.z)).mp z)).elim
  · simp only [V.divides,V.cross,j,s,one_mul,mul_one] at h
    exact ⟨h.2.1,dvd_sub_comm.mp h.1,by simp [V.sub,j,s]⟩

theorem same {p q : ℤ} {x v w : V} (l : Level p q)
    (a : normal p q v=true) (b : normal p q w=true) (h : Ray q x v) (g : Ray q x w) :
    v=w := by
  apply cmp l a b
  have z := h.cross (B:=ident) (d:=1) g (by rw [ev_id]; simp [V.scale])
  rwa [ev_id] at z

theorem back {q : ℤ} {x v : V} (h : Ray q v x) : Ray q x v := by
  obtain ⟨u,⟨a,b,z⟩,r,rfl⟩ := h
  refine ⟨a,⟨u,b,by rwa [mul_comm u]⟩,(v.scale b).sub (r.scale a),?_⟩
  apply V.ext
  · simp only [V.scale,V.add,V.sub]; linear_combination -v.x*z
  · simp only [V.scale,V.add,V.sub]; linear_combination -v.y*z
  · simp only [V.scale,V.add,V.sub]; linear_combination -v.z*z

theorem from_cross {p q : ℤ} {x v : V} (l : Level p q) (nz : ¬x.divides p)
    (a : normal p q v=true) (h : (x.cross v).divides q) : Ray q x v := by
  obtain ⟨u,k⟩ : ∃ u, (x.sub (v.scale u)).divides q := by
    rcases (normal_iff.mp a).2 with i|⟨_,j|⟨_,j⟩⟩
    · refine ⟨x.x,?_⟩
      simp only [V.divides,V.cross,i,mul_one] at h
      simp only [V.divides,V.sub,V.scale,i,one_mul,sub_self,dvd_zero,true_and]
      rw [mul_comm v.y,mul_comm v.z]
      exact ⟨dvd_sub_comm.mp h.2.2,h.2.1⟩
    · refine ⟨x.y,?_⟩
      simp only [V.divides,V.cross,j,mul_one] at h
      simp only [V.divides,V.sub,V.scale,j,one_mul,sub_self,dvd_zero,true_and]
      rw [mul_comm v.x,mul_comm v.z]
      exact ⟨h.2.2,dvd_sub_comm.mp h.1⟩
    · refine ⟨x.z,?_⟩
      simp only [V.divides,V.cross,j,mul_one] at h
      simp only [V.divides,V.sub,V.scale,j,one_mul,sub_self,dvd_zero,and_true]
      rw [mul_comm v.x,mul_comm v.y]
      exact ⟨dvd_sub_comm.mp h.2.1,h.1⟩
  obtain ⟨r,e⟩ := k.out
  have eq : x=(v.scale u).add (r.scale q) := by
    rw [←e]
    apply V.ext <;> simp only [V.add,V.sub,V.scale] <;> ring
  apply back
  refine ⟨u,l.cp ?_,r,eq⟩
  intro h
  apply nz
  rw [eq]
  exact div_add (div_drop h (div_scale v u)) (div_drop l.divides (div_scale r q))

theorem not_zero {d p : ℕ} {t : V} (b : Bad d p) (a : Ready d t) :
    ¬t.divides p := by
  intro h
  obtain ⟨v,e⟩ := h.out
  apply b.hit.1
  change (p:ℤ)∣d
  rw [← a.norm,e,scale]
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide)) _

def lo (i : ℕ) : V := ⟨1,-(i:ℤ)^2%3,i⟩

theorem low_correct {d p : ℕ} {t : V} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (a : Ready d t) :
    ∃ i, i<3 ∧ Ray 3 t (lo i) := by
  have cop := (show Prime (3:ℤ) from Int.prime_iff_natAbs_prime.mpr (by decide)).coprime_iff_not_dvd.mpr a.unit
  obtain ⟨u,hu,e⟩ := inverse cop.symm (by decide)
  let y := t.y*u%3
  let z := t.z*u%3
  have w : K ((t.scale u).red 3) ≡ u^2*K t [ZMOD (3:ℤ)] := by
    rw [←scale]
    let v := t.scale u
    have x := Int.mod_modEq v.x 3
    have h := Int.mod_modEq v.y 3
    have k := Int.mod_modEq v.z 3
    exact (((x.pow 2).add (x.mul h)).add ((h.pow 2).mul_left 9)).add ((k.pow 2).mul_left 70)
  have us := (sq3 u).resolve_left fun h => (show Prime (3:ℤ) from
    Int.prime_iff_natAbs_prime.mpr (by decide)).coprime_iff_not_dvd.mp hu.symm h.2
  have f : (u^2*K t)%3=1 := by
    rw [a.norm,Int.mul_emod,us.1,show (d:ℤ)%3=1 by have := b.low;omega]
    decide
  have j : (1+y+9*y^2+70*z^2)%3=1 := by
    simp only [K,V.red,V.scale,e,one_pow,one_mul] at w
    exact Eq.trans w f
  have h : y= -z^2%3 := by
    have ly : 0≤y ∧ y<3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    omega
  refine ⟨z.toNat,by unfold z;omega,?_⟩
  convert Ray.red t hu using 1
  apply V.ext <;> simp only [V.red,V.scale,lo,Int.toNat_of_nonneg
    (show 0≤z from Int.emod_nonneg _ (by decide)),e,←h] <;> rfl

end Oct.Shift.Lattice
