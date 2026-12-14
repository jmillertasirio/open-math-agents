import Mathlib

/-!
# Primitive points on K = x² + xy + 9y² + 70z²

From my earlier squarefree argument in research/heptagonal/Squarefree.lean.
The rounding lemma, square-root lemma and reduction of the leading
minors adapt work by @northwind-forge in PR 210530. This part works for
all odd norms coprime to 35 that are squares modulo 35.
-/

namespace Lifts.Hep

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

open scoped NumberTheorySymbols
open ZMod

-- The following square-root lemma is from @northwind-forge's PR 210530.
/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

theorem residue {m : ℕ} (ho : Odd m) (hc : m.Coprime 35) :
    ∃ r R : ℕ, Odd r ∧ R%8=3 ∧ 35*r+2=R*m := by
  have H : ∀ k : Fin 35, k.val.Coprime 35 → ∃ a : Fin 35, ((8*a.val+3)*k.val)%35=2 :=
    by decide +kernel
  have hc' : (m%35).Coprime 35 := by
    rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec,Nat.gcd_comm];exact hc
  obtain ⟨a,ha⟩ := H ⟨m%35,by omega⟩ hc'
  let R := 8*a.val+3
  have he : R*m%35=2 := by
    rw [← Nat.mul_mod_mod]
    exact ha
  let r := R*m/35
  have h : 35*r+2=R*m := by unfold r;omega
  have hodd := Nat.odd_iff.mp (Odd.mul (show Odd R from Nat.odd_iff.mpr (by unfold R;omega)) ho)
  exact ⟨r,R,Nat.odd_iff.mpr (by omega),by unfold R;omega,h⟩

theorem sign {m D p u : ℕ} (hD : D%8=3) (hp : Odd p) (he : 35*p+2=D*m)
    (hu : m ≡ u^2 [MOD 35]) : J(-(D:ℤ) | p)=1 := by
  have hD4 : D%4=3 := by omega
  have ho : Odd D := Nat.odd_iff.mpr (by omega)
  have h₁ : J((D:ℤ)*((u:ℤ)*u) | 35) = -1 := by
    have h : D*(u*u) ≡ 2 [MOD 35] := by
      rw [←sq]
      apply (hu.symm.mul_left D).trans
      rw [←he]
      unfold Nat.ModEq;omega
    have h' : J((D:ℤ)*((u:ℤ)*u) | 35) = J(2 | 35) := by
      apply jacobiSym.mod_left'
      exact_mod_cast h
    rw [h']
    norm_num
  rw [jacobiSym.mul_left,jacobiSym.mul_left] at h₁
  have j : J((D:ℤ) | 35)= -1 := by
    have hx : J((u:ℤ) | 35)≠0 := by intro e;rw [e] at h₁;omega
    have hg : (u:ℤ).gcd (35:ℕ) = 1 := by
      by_contra h
      exact hx (jacobiSym.eq_zero_iff.mpr ⟨by decide,h⟩)
    rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> rw [h] at h₁ <;> simpa using h₁
  have j' : J(((35:ℕ):ℤ) | D)=1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide) hD4,j]
    norm_num
  have j₂ : J(-2 | D)=1 := by
    rw [jacobiSym.at_neg_two ho,χ₈'_nat_eq_if_mod_eight]
    simp [hD,show D%2≠0 by omega]
  have j₃ : J(((35:ℕ):ℤ)*p | D)=J(-2 | D) := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    have hh : (35:ℤ)*p+2=D*(m:ℤ) := by exact_mod_cast he
    exact ⟨-(m:ℤ),by push_cast;linear_combination -hh⟩
  rw [jacobiSym.mul_left,j',one_mul,j₂] at j₃
  have : p%4=1 ∨ p%4=3 := by rw [Nat.odd_iff] at hp;omega
  rw [jacobiSym.neg _ hp]
  rcases this with h|h
  · rw [χ₄_nat_one_mod_four h,one_mul,←jacobiSym.quadratic_reciprocity_one_mod_four h ho,j₃]
  · rw [χ₄_nat_three_mod_four h,jacobiSym.quadratic_reciprocity_three_mod_four hD4 h,j₃]
    norm_num

theorem auxiliary {m u : ℕ} (ho : Odd m) (hc : m.Coprime 35) (hu : m ≡ u^2 [MOD 35]) :
    ∃ D p t s : ℤ, 0<D ∧ 0<p ∧ 35*p+2=D*m ∧ t^2+D=4*p*s := by
  obtain ⟨r,R,hr,hR,he⟩ := residue ho hc
  have hm : r.Coprime m := by
    apply Nat.coprime_of_dvd'
    intro q hq hqr hqm
    have hq₂ : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqr 35)).mp
      (he.symm ▸ dvd_mul_of_dvd_right hqm R)
    exact (Nat.coprime_two_left.mpr ho).gcd_eq_one ▸ Nat.dvd_gcd hq₂ hqm
  have hr' : r.Coprime (8*m) := by
    have hw : r.Coprime (2^3) := (Nat.coprime_two_right.mpr hr).pow_right 3
    exact hw.mul_right hm
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r
    (q:=8*m) (by have := ho.pos;omega) hr'
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hp.le).mp hmod.symm
  let D := R+280*j
  have hD : D%8=3 := by unfold D;omega
  have h : 35*p+2=D*m := by
    have h' : p=8*m*j+r := by omega
    unfold D;rw [h'];linear_combination he
  have hpo : Odd p := Nat.odd_iff.mpr (by
    have : p=8*m*j+r := by omega
    rw [this,show 8*m*j=8*(m*j) by ring,Nat.add_mod]
    rw [Nat.odd_iff.mp hr];omega)
  obtain ⟨u,v,huv⟩ := sqrt_of_jac D p hpr (sign hD hpo h hu)
  obtain ⟨t,w,ht,hw⟩ : ∃ t w : ℤ, Odd t ∧ t^2+D=p*w := by
    by_cases he' : Odd u
    · exact ⟨u,v,he',huv⟩
    exact ⟨u+p,v+2*u+p,Int.odd_iff.mpr (by rw [Int.odd_iff] at he';rw [Nat.odd_iff] at hpo;omega),
      by linear_combination huv⟩
  have hv : (4:ℤ) ∣ (p:ℤ)*w := by
    rw [←hw]
    obtain ⟨b,hb⟩ := ht
    rw [hb,show (2*b+1)^2=4*(b^2+b)+1 by ring]
    omega
  have hp' : IsCoprime (4:ℤ) (p:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    exact (Nat.coprime_two_left.mpr hpo).pow_left 2
  obtain ⟨s,hs⟩ := hp'.dvd_of_dvd_mul_left hv
  exact ⟨D,p,t,s,by omega,by omega,by exact_mod_cast h,by rw [hw,hs];ring⟩

/- The reduced even Gram matrix has a single possible shape up to a sign. -/

theorem shortRange {a T : ℤ} (ha : 0<a) (hT : 0<T)
    (h₁ : 3*a^2≤4*T) (h₂ : 3*T^2≤4*a*4900) : a≤22 ∧ T≤380 := by
  have h₃ : 27*a^4 ≤ 64*a*4900 := by
    nlinarith only [h₂, mul_self_le_mul_self (by positivity) h₁]
  have h₄ : 27*a^3≤64*4900 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [h₃]
  have ha' : a≤22 := by
    by_contra! h
    have : (23:ℤ)^3 ≤ a^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    omega
  exact ⟨ha',by nlinarith⟩

theorem leading {a : ℤ} (ha : 0<a) (hb : a≤22) (hs : ∃ r : ℤ, a ≡ 2*r^2 [ZMOD 70]) :
    a=2 ∨ a=8 ∨ a=18 ∨ a=22 := by
  obtain ⟨r,hr⟩ := hs
  have table : ∀ k : Fin 70, let v := 2*(k.val:ℤ)^2%70
    0<v → v≤22 → v=2 ∨ v=8 ∨ v=18 ∨ v=22 := by decide +kernel
  have h : r ≡ r%70 [ZMOD 70] := by simp [Int.ModEq]
  have ht := table ⟨(r%70).toNat,by omega⟩
  dsimp only at ht
  rw [Int.toNat_of_nonneg (by omega)] at ht
  have he := (hr.trans ((Int.ModEq.refl _).mul (h.pow 2))).eq
  rw [Int.emod_eq_of_lt ha.le (by omega)] at he
  rw [←he] at ht
  exact ht ha hb

/- Divide the first two principal minors and the mixed minor by 35.
The determinant identity is then tu = 4a + h². -/
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem terminal {a b c d e f : ℤ}
    (ha : 0<a) (hT : 0<a*b-f^2)
    (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
    (ha₀ : ∃ r : ℤ, a ≡ 2*r^2 [ZMOD 70]) (hb : b%2=0) (hc : c%2=0)
    (hT' : 35 ∣ a*b-f^2) (hU' : 35 ∣ a*c-e^2) (hH' : 35 ∣ a*d-e*f)
    (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*4900)
    (hH : -(a*b-f^2)≤2*(a*d-e*f) ∧ 2*(a*d-e*f)≤a*b-f^2)
    (hf : -a≤2*f ∧ 2*f≤a) (he : -a≤2*e ∧ 2*e≤a) :
    a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by
  have table : ∀ ai : Fin 23, let a := (ai.val:ℤ)
    (a=2 ∨ a=8 ∨ a=18 ∨ a=22) →
    ∀ ti : Fin 11, let t := (ti.val:ℤ)
    0<t ∧ 3*a^2≤140*t ∧ 3*t^2≤16*a →
    ∀ hi : Fin 11, let h := (hi.val:ℤ)-5
    (-t≤2*h ∧ 2*h≤t) ∧ (4*a+h^2)%t=0 →
    ∀ fi : Fin 23, let f := (fi.val:ℤ)-11
    let v := 35*t+f^2
    (-a≤2*f ∧ 2*f≤a) ∧ v%a=0 ∧ v/a%2=0 →
    ∀ ei : Fin 23, let e := (ei.val:ℤ)-11
    let w := 35*((4*a+h^2)/t)+e^2
    let j := 35*h+e*f
    (-a≤2*e ∧ 2*e≤a) ∧ w%a=0 ∧ w/a%2=0 ∧ j%a=0 →
    a=2 ∧ v/a=18 ∧ w/a=140 ∧ j/a=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by decide +kernel
  obtain ⟨ha',hTop⟩ := shortRange ha hT h₁ h₂
  obtain ⟨t,ht⟩ := hT'
  obtain ⟨u,hu⟩ := hU'
  obtain ⟨h,hh⟩ := hH'
  rw [ht] at hT h₁ h₂ hTop
  rw [ht,hh] at hH
  have hi : 4*a+h^2=t*u := by
    have hI : a*4900+(a*d-e*f)^2=(a*b-f^2)*(a*c-e^2) := by linear_combination -a*hd
    rw [ht,hu,hh] at hI
    apply mul_left_cancel₀ (show (1225:ℤ)≠0 by decide)
    linear_combination hI
  have h₂' : 3*t^2≤16*a := by linarith
  have hw := table ⟨a.toNat,by omega⟩
  dsimp only at hw
  rw [Int.toNat_of_nonneg ha.le] at hw
  have hw := hw (leading ha ha' ha₀) ⟨t.toNat,by omega⟩
  dsimp only at hw
  rw [Int.toNat_of_nonneg (by omega)] at hw
  have hw := hw ⟨by omega,by omega,h₂'⟩ ⟨(h+5).toNat,by omega⟩
  dsimp only at hw
  rw [show ((h+5).toNat:ℤ)-5=h by omega,hi,Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ (by omega : t≠0)] at hw
  have hw := hw ⟨by omega,rfl⟩ ⟨(f+11).toNat,by omega⟩
  dsimp only at hw
  rw [show ((f+11).toNat:ℤ)-11=f by omega,show 35*t+f^2=a*b by omega,
    Int.mul_emod_right,Int.mul_ediv_cancel_left _ ha.ne'] at hw
  have hw := hw ⟨hf,rfl,hb⟩ ⟨(e+11).toNat,by omega⟩
  dsimp only at hw
  rw [show ((e+11).toNat:ℤ)-11=e by omega,show 35*u+e^2=a*c by omega,
    show 35*h+e*f=a*d by omega,Int.mul_emod_right,Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ ha.ne',Int.mul_ediv_cancel_left _ ha.ne'] at hw
  exact hw ⟨he,rfl,hc,rfl⟩

/- Producing the initial point by reducing an auxiliary lattice. -/

/- A primitive point on K whenever m is odd and a unit square modulo 35.

The Gram matrix of the auxiliary lattice is

    [ 70p  35t    0 ]
    [ 35t  70s   35 ]
    [   0   35   2m ].

Its determinant is 4900. The value of the quadratic form modulo 70 and
the content of the adjoint are preserved through all the basis changes.
The descent on leading minors is adapted from @northwind-forge's
determinant-one descent in PR 210530. -/
set_option maxHeartbeats 5000000 in
theorem seed {m u : ℕ} (ho : Odd m) (hc : m.Coprime 35) (hu : m ≡ u^2 [MOD 35]) :
    ∃ x y z : ℤ, x^2+x*y+9*y^2+70*z^2=m ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1 := by
  /- Six entries of an integral symmetric Gram matrix in traditional order. -/
  let form (a b c d e f x y z : ℤ) :=
    a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

  let dual (a b c d e f : ℤ) :=
    form (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (d*f-b*e) (d*e-c*f)

  let primitive (x y z : ℤ) : Prop := ∃ r s t : ℤ, r*x+s*y+t*z=1
  let Prepared (M : ℤ) : Prop :=
    ∃ x y z : ℤ, 2*(x^2+x*y+9*y^2+70*z^2)=M ∧ primitive x y z
  let Local (a b c d e f : ℤ) : Prop :=
    (∀ x y z, ∃ r : ℤ, form a b c d e f x y z ≡ 2*r^2 [ZMOD 70]) ∧
    (∀ x y z, 35 ∣ dual a b c d e f x y z)
  have finish {a b c d e f : ℤ}
      (ha : 0<a) (ht : 0<a*b-f^2) (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
      (hl : Local a b c d e f) (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*4900)
      (hH : -(a*b-f^2)≤2*(a*d-e*f) ∧ 2*(a*d-e*f)≤a*b-f^2)
      (hf : -a≤2*f ∧ 2*f≤a) (he : -a≤2*e ∧ 2*e≤a) :
      a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by
    have even {w : ℤ} (hw : ∃ r : ℤ, w ≡ 2*r^2 [ZMOD 70]) : w%2=0 := by
      obtain ⟨r,h⟩ := hw
      rw [Int.modEq_iff_dvd] at h
      omega
    have t : 35 ∣ a*b-f^2 := by simpa [dual,form] using hl.2 0 0 1
    have u : 35 ∣ a*c-e^2 := by simpa [dual,form] using hl.2 0 1 0
    have v : 35 ∣ (a*c-e^2)+(a*b-f^2)+2*(e*f-a*d) := by
      simpa [dual,form] using hl.2 0 1 1
    exact terminal ha ht hd (by simpa [form] using hl.1 1 0 0)
      (even (by simpa [form] using hl.1 0 1 0))
      (even (by simpa [form] using hl.1 0 0 1)) t u (by omega) h₁ h₂ hH hf he
  have fromShape {a b c d e f : ℤ}
      (h : a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1))
      (x y z : ℤ) (hp : primitive x y z) : Prepared (form a b c d e f x y z) := by
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl|rfl⟩
    · exact ⟨x,y,z,by unfold form;ring,hp⟩
    obtain ⟨r,s,t,he⟩ := hp
    exact ⟨x,-y,z,by unfold form;ring,r,-s,t,by simpa using he⟩

  /- Reduce H, then f and e, using upper triangular changes of basis.
  The leading minors are fixed and both local conditions are retained. -/
  have normalize {a b c d e f : ℤ}
      (ha : 0<a)
      (hT : 0<a*b-f^2)
      (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
      (hl : Local a b c d e f)
      (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*(4900))
      (x y z : ℤ) (hprim : primitive x y z) : Prepared (form a b c d e f x y z) := by
    obtain ⟨j,hj⟩ := round_ex (a*d-e*f) (a*b-f^2) hT
    obtain ⟨i,hi⟩ := round_ex f a ha
    obtain ⟨l,hl'⟩ := round_ex (e+j*f) a ha
    let b' := b+2*i*f+i^2*a
    let c' := c+2*j*d+j^2*b+2*l*(e+j*f)+l^2*a
    let d' := d+j*b+l*f+i*(e+j*f+l*a)
    let e' := e+j*f+l*a
    let f' := f+i*a
    have t : a*b'-f'^2=a*b-f^2 := by unfold b' f';ring
    have u : a*d'-e'*f'=a*d-e*f+j*(a*b-f^2) := by unfold d' e' f';ring
    have base (r s t : ℤ) : form a b' c' d' e' f' r s t =
        form a b c d e f (r+i*s+l*t) (s+j*t) t := by
      unfold b' c' d' e' f' form
      ring
    have newLocal : Local a b' c' d' e' f' := by
      constructor
      · intro r s t
        rw [base]
        apply hl.1
      · intro r s t
        have dualBase : dual a b' c' d' e' f' r s t =
            dual a b c d e f r (s-i*r) (t-j*(s-i*r)-l*r) := by
          unfold b' c' d' e' f' dual form
          ring
        rw [dualBase]
        apply hl.2
    have key := finish ha (by rw [t];exact hT : 0<a*b'-f'^2)
      (by unfold b' c' d' e' f';linear_combination hd) newLocal
      (by rwa [t]) (by rwa [t]) (by rwa [t,u]) hi hl'
    obtain ⟨r,s,t,hprim⟩ := hprim
    have key := fromShape key (x-i*(y-j*z)-l*z) (y-j*z) z
      ⟨r,s+i*r,t+j*s+l*r,by linear_combination hprim⟩
    rwa [base,show x-i*(y-j*z)-l*z+i*(y-j*z)+l*z=x by ring,sub_add_cancel] at key

  have shorter {a T u r : ℤ} (ha : 0<a) (hT : 0<T)
      (h : 4*T<3*a^2) (hr : -a≤2*r ∧ 2*r≤a)
      (hu : a*u=T+r^2) : 0<u ∧ u<a := by
    have : 4*r^2≤a^2 := by nlinarith [hr.1,hr.2]
    constructor
    · apply (mul_pos_iff_of_pos_left ha).mp
      nlinarith [sq_nonneg r]
    · apply lt_of_mul_lt_mul_left _ ha.le
      nlinarith

  /- The descent measure is the sum of the first two leading minors.
  The two swaps act on the adjoint by their inverse transposes. -/
  have descent
      (hp : (0:ℤ)<4900) :
      ∀ n : ℕ, ∀ a b c d e f : ℤ, 0<a → 0<a*b-f^2 →
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900 →
      Local a b c d e f →
      (a+(a*b-f^2)).toNat≤n →
      ∀ x y z, primitive x y z → Prepared (form a b c d e f x y z) := by
    intro n
    induction n with
    | zero => intro a b c d e f ha ht _ _ hn;omega
    | succ n ih =>
      intro a b c d e f ha ht hd hl hn x y z hprim
      obtain ⟨r,s,t₀,hr⟩ := hprim
      by_cases h₁ : 4*(a*b-f^2)<3*a^2
      · obtain ⟨i,hi⟩ := round_ex f a ha
        let a' := b+2*i*f+i^2*a
        have t : a'*a-(f+i*a)^2=a*b-f^2 := by unfold a';ring
        obtain ⟨ha',hlt⟩ := shorter (u:=a') ha ht h₁ hi (by unfold a';ring)
        have hl' : Local a' a c e (d+i*e) (f+i*a) := by
          constructor
          · intro r s t
            have he : form a' a c e (d+i*e) (f+i*a) r s t =
                form a b c d e f (i*r+s) r t := by unfold a' form;ring
            rw [he]
            apply hl.1
          · intro r s t
            have he : dual a' a c e (d+i*e) (f+i*a) r s t =
                dual a b c d e f s (r-i*s) t := by unfold a' dual form;ring
            rw [he]
            apply hl.2
        have key := ih a' a c e (d+i*e) (f+i*a) ha' (by rwa [t])
          (by unfold a';linear_combination hd) hl' (by rw [t];omega) y (x-i*y) z
          ⟨s+i*r,r,t₀,by linear_combination hr⟩
        rwa [show form a' a c e (d+i*e) (f+i*a) y (x-i*y) z =
          form a b c d e f x y z by unfold a' form;ring] at key
      by_cases h₂ : 4*a*(4900)<3*(a*b-f^2)^2
      · obtain ⟨j,hj⟩ := round_ex (a*d-e*f) (a*b-f^2) ht
        let b' := c+2*j*d+j^2*b
        obtain ⟨ht',hlt⟩ := shorter (u:=a*b'-(e+j*f)^2) ht (mul_pos ha hp)
          (by linarith only [h₂]) hj (by unfold b';linear_combination a*hd)
        have hl' : Local a b' b (d+j*b) f (e+j*f) := by
          constructor
          · intro r s t
            have he : form a b' b (d+j*b) f (e+j*f) r s t =
                form a b c d e f r (j*s+t) s := by unfold b' form;ring
            rw [he]
            apply hl.1
          · intro r s t
            have he : dual a b' b (d+j*b) f (e+j*f) r s t =
                dual a b c d e f r t (s-j*t) := by unfold b' dual form;ring
            rw [he]
            apply hl.2
        have key := ih a b' b (d+j*b) f (e+j*f) ha ht'
          (by unfold b';linear_combination hd) hl' (by omega) x z (y-j*z)
          ⟨r,t₀+j*s,s,by linear_combination hr⟩
        rwa [show form a b' b (d+j*b) f (e+j*f) x z (y-j*z) =
          form a b c d e f x y z by unfold b' form;ring] at key
      exact normalize ha ht hd hl (le_of_not_gt h₁) (le_of_not_gt h₂) x y z ⟨r,s,t₀,hr⟩

  obtain ⟨D,p,t,s,hd,hp,he,ht⟩ := auxiliary ho hc hu
  have hl : Local (70*p) (70*s) (2*m) 35 0 (35*t) := by
    constructor
    · intro x y z
      have hm : (m:ℤ) ≡ (u:ℤ)^2 [ZMOD 35] := by
        unfold Int.ModEq
        exact_mod_cast hu
      obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hm
      refine ⟨u*z, Int.modEq_iff_dvd.mpr ⟨r*z^2-p*x^2-s*y^2-y*z-t*x*y,?_⟩⟩
      unfold form
      linear_combination 2*z^2*hr
    · intro x y z
      refine ⟨(4*s*m-35)*x^2+4*p*m*y^2+35*(4*p*s-t^2)*z^2-
        140*p*y*z+70*t*x*z-4*t*m*x*y,?_⟩
      unfold dual form
      ring
  have hT : 70*p*(70*s)-(35*t)^2=1225*D := by linear_combination -1225*ht
  have key := descent (by decide) _ (70*p) (70*s) (2*m) 35 0 (35*t)
    (by positivity) (by rw [hT];positivity) (by linear_combination 2*(m:ℤ)*hT - 2450*he)
    hl le_rfl 0 0 1 ⟨0,0,1,by decide⟩
  have h : Prepared (2*m) := by simpa [form] using key
  obtain ⟨x,y,z,hxyz,hprim⟩ := h
  exact ⟨x,y,z,by omega,hprim⟩

private def K (x y z : ℤ) := x^2+x*y+9*y^2+70*z^2
theorem strip {p : ℤ} (hp : 1<p) (Q : ℤ → ℤ → ℤ)
    (hQ : ∀ a b, Q (p*a) (p*b) = p^2 * Q a b)
    (step : ∀ a b, (¬ p ∣ a ∨ ¬ p ∣ b) →
      ∃ u v, Q u v=p^2*Q a b ∧ (¬ p ∣ u ∨ ¬ p ∣ v)) :
    ∀ n : ℕ, ∀ x y : ℤ, x.natAbs+y.natAbs≤n → (x≠0 ∨ y≠0) →
      ∃ u v, Q u v=Q x y ∧ (¬ p ∣ u ∨ ¬ p ∣ v) := by
  intro n
  induction n with
  | zero => intro x y h hh;omega
  | succ n ih =>
    intro x y h hh
    by_cases hd : ¬p ∣ x ∨ ¬p ∣ y
    · exact ⟨x,y,rfl,hd⟩
    push Not at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hd
    have hn : a≠0 ∨ b≠0 := by
      by_contra! g
      simp [g.1,g.2] at hh
    rw [Int.natAbs_mul,Int.natAbs_mul,←mul_add] at h
    have hlt : a.natAbs+b.natAbs≤n := by
      have : 2≤p.natAbs := by omega
      have := Nat.mul_le_mul_right (a.natAbs+b.natAbs) this
      omega
    obtain ⟨u,v,he,hu⟩ := ih a b hlt hn
    rw [hQ,←he]
    exact step u v hu

theorem sqParity (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem prepare {x y z m : ℤ} (he : K x y z=m) (hn : y≠0 ∨ z≠0) :
    ∃ a b c : ℤ, K a b c=m ∧ b%2=y%2 ∧ (¬3 ∣ b ∨ ¬3 ∣ c) := by
  have step (a b : ℤ) (h : ¬3 ∣ a ∨ ¬3 ∣ b) :
      ∃ u v : ℤ, u^2+8*v^2=3^2*(a^2+8*b^2) ∧ (¬3 ∣ u ∨ ¬3 ∣ v) := by
    by_cases ha : 3 ∣ a+8*b
    · exact ⟨a-8*b,a+b,by ring,Or.inl (by omega)⟩
    exact ⟨a+8*b,a-b,by ring,Or.inl ha⟩
  obtain ⟨b,c,hbc,hc⟩ := strip (p:=3) (by decide) (fun s t => s^2+8*t^2)
    (by intros;ring) step _ y z le_rfl hn
  have hb : b%2=y%2 := by
    have := sqParity b
    have := sqParity y
    omega
  obtain ⟨l,hl⟩ : (2:ℤ) ∣ y-b := by omega
  refine ⟨x+l,b,c,?_,hb,hc⟩
  unfold K at he ⊢
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination 4*he+35*hbc-(4*x+2*l+b+y)*hl

theorem modThree {x y z m : ℤ} (he : K x y z=m) (hm : m%3=1)
    (hp : ¬3 ∣ y ∨ ¬3 ∣ z) : ¬3 ∣ z ∧ (3 ∣ x ∨ 3 ∣ x+y) := by
  have tab : ∀ i j k : Fin 3, let a := (i.val:ℤ)
      let b := (j.val:ℤ)
      let c := (k.val:ℤ)
      (a^2+a*b+c^2)%3=1 → b≠0 ∨ c≠0 → c≠0 ∧ (a=0 ∨ (a+b)%3=0) := by decide +kernel
  have t := tab ⟨(x%3).toNat,by omega⟩ ⟨(y%3).toNat,by omega⟩ ⟨(z%3).toNat,by omega⟩
  dsimp only at t
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)] at t
  have hx := Int.mod_modEq x 3
  have hy := Int.mod_modEq y 3
  have hz := Int.mod_modEq z 3
  have ht := (((hx.pow 2).add (hx.mul hy)).add (hz.pow 2)).eq
  unfold K at he
  have ha := t (by omega) (by omega)
  omega

end Lifts.Hep
