import Complement

/-!
# A binary sublattice of determinant two, up to scaling

In the perpendicular plane choose an index-p sublattice on which
the form is a multiple of 35 p². Round the middle coefficient to
the nearest multiple of the first and exchange basis vectors. The
reduced form obtained this way must be X² + 2 Y².
-/

namespace Oct.Shift.Lattice.Similitude

def Binary (v : V) (n a b c : ℤ) : Prop :=
  ∃ r s : V, polar v r=0 ∧ polar v s=0 ∧
    K r=n*a ∧ polar r s=2*n*b ∧ K s=n*c

theorem shear (r s v : V) (t : ℤ) :
    polar v (s.sub (r.scale t))=polar v s-t*polar v r ∧
    polar r (s.sub (r.scale t))=polar r s-2*t*K r ∧
    K (s.sub (r.scale t))=K r*t^2-polar r s*t+K s := by
  simp only [linear,normal,V.dot,K,V.sub,V.scale]
  exact ⟨by ring,by ring,by ring⟩

theorem scaled (r s : V) (p : ℤ) : polar (r.scale p) s=p*polar r s := by
  simp only [linear,normal,V.dot,V.scale]
  ring

theorem correct {p a b c : ℤ} (hp : p≠0) (h : IsCoprime p a) (k : b^2+2*p^2=a*c) :
    ∃ t f g : ℤ, b-a*t=p*f ∧ a*t^2-2*b*t+c=p^2*g ∧ f^2+2=a*g := by
  obtain ⟨u,w,e⟩ := h
  let t := b*w
  let f := b*u
  have l : b-a*t=p*f := by
    unfold t f
    linear_combination -b*e
  have s : p^2*(f^2+2)=a*(a*t^2-2*b*t+c) := by
    linear_combination k-(b-a*t+p*f)*l
  have ca : IsCoprime p a := ⟨u,w,e⟩
  obtain ⟨g,hg⟩ : p^2∣a*t^2-2*b*t+c := ca.pow_left.dvd_of_dvd_mul_left
    ⟨f^2+2,s.symm⟩
  exact ⟨t,f,g,l,hg,mul_left_cancel₀ (pow_ne_zero 2 hp)
    (show p^2*(f^2+2)=p^2*(a*g) by rw [s,hg];ring)⟩

theorem sublattice {p : ℤ} {v : V} (hp : Prime p) (h : IsCoprime p 140)
    (e : K v=p^2) (o : v.y%2=1) :
    ∃ a b c : ℤ, Binary v (35*p^2) a b c ∧ b^2+2=a*c := by
  obtain ⟨r,s,a,b,c,u,w,m,q,l,k,z⟩ := start hp h e o
  obtain ⟨t,f,g,x,y,d⟩ := correct hp.ne_zero (hp.coprime_iff_not_dvd.mpr z) k
  obtain ⟨i,j,b'⟩ := shear r s v t
  refine ⟨a,f,g,⟨r.scale p,s.sub (r.scale t),?_,?_,?_,?_,?_⟩,d⟩
  · rw [swap,scaled,swap r,u,mul_zero]
  · rw [i,w,u];ring
  · rw [scale,m];ring
  · rw [scaled,j,q,m]
    linear_combination 70*p*x
  · rw [b',m,q,l]
    linear_combination 35*y

theorem det_two {v : V} {n a b c : ℤ} (hn : 0<n)
    (rep : Binary v n a b c) (det : b^2+2=a*c) :
    ∃ w z : V, polar v w=0 ∧ polar v z=0 ∧
      K w=n ∧ polar w z=0 ∧ K z=2*n := by
  generalize hr : a.toNat=r
  induction r using Nat.strong_induction_on generalizing a b c with
  | h r ih =>
    obtain ⟨x,y,u,w,m,q,l⟩ := rep
    have ha : 0<a := by
      have f : 0≤n*a := m ▸ positive x
      have z : 0≤a := nonneg_of_mul_nonneg_right f hn
      have : a≠0 := by
        intro g
        rw [g,zero_mul] at det
        nlinarith [sq_nonneg b]
      omega
    by_cases one : a=1
    · subst a
      obtain ⟨i,j,d⟩ := shear x y v b
      rw [one_mul] at det
      refine ⟨x,y.sub (x.scale b),u,?_,by simpa using m,?_,?_⟩
      · rw [i,w,u];ring
      · rw [j,q,m];ring
      · rw [d,m,q,l,←det];ring
    let t := (b+a/2)/a
    let z := b-a*t
    let g := a*t^2-2*b*t+c
    have d : z^2+2=g*a := by
      unfold z g
      linear_combination det
    have hg : 0<g := pos_of_mul_pos_left (d ▸ (by positivity : 0<z^2+2)) ha.le
    have hz : -a≤2*z ∧ 2*z≤a := by
      have eu := Int.emod_add_mul_ediv (b+a/2) a
      have low := Int.emod_nonneg (b+a/2) ha.ne'
      have high := Int.emod_lt_of_pos (b+a/2) ha
      unfold z t
      omega
    have lt : g<a := by
      by_contra! h
      nlinarith only [d,show 2≤a by omega,
        mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤a+2*z by omega),
        mul_le_mul_of_nonneg_right h ha.le]
    obtain ⟨i,j,d'⟩ := shear x y v t
    refine ih g.toNat (by omega) ?_ d rfl
    refine ⟨y.sub (x.scale t),x,?_,u,?_,?_,m⟩
    · rw [i,w,u];ring
    · rw [d',m,q,l]
      unfold g
      ring
    · rw [swap,j,q,m]
      unfold z
      ring

theorem planes {p : ℤ} {v : V} (hp : Prime p) (h : IsCoprime p 140)
    (e : K v=p^2) (o : v.y%2=1) :
    ∃ w z : V, polar v w=0 ∧ polar v z=0 ∧
      K w=35*p^2 ∧ polar w z=0 ∧ K z=70*p^2 := by
  obtain ⟨a,b,c,r,d⟩ := sublattice hp h e o
  obtain ⟨w,z,l,m,t,x,y⟩ := det_two (by have := hp.ne_zero;positivity) r d
  exact ⟨w,z,l,m,t,x,by linarith only [y]⟩

end Oct.Shift.Lattice.Similitude
