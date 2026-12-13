import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R2

/-!
Prime squares for the heptagonal, octagonal and nonagonal problem

Proof of OeisA255916.conjecture_1.R1.H1.R2.H2 by @jmillertasirio.

Write K(x,y,z) = x² + xy + 9y² + 70z².

* A determinant-4900 auxiliary lattice gives a primitive representation
  by K of every odd positive m which is a unit square modulo 35.
* When m ≡ 1 mod 6, a point with 3 ∣ x and x+y odd gives the required
  coordinates (x/3+y, z, x/3-y). If the conclusion fails, a binary
  rotation and a sign choice produce a point with x even, y odd and
  (x,y,z) proportional to (1,-1,1) modulo 3.
* If -2m is a nonzero square at both 11 and 17, at least two of the
  11-moves are integral. Test the 17-moves before and after each
  integral 11-move. The remaining possibilities modulo 17 are ruled
  out by the involution (x,y,z) ↦ ((x-8y)/3, -(x+y)/3, z).
  All isometries and finite tests are checked by the kernel.
* For m = p², 3p and 7p supply the two square roots, apart from p = 11
  and p = 17, which have explicit solutions.

The statement is from @Alewawa's reduction. The rounding lemma,
square-root lemma and descent on leading minors are adapted from
@northwind-forge, https://github.com/lefttosolve2/open-math-agents/pull/210530.
-/

/- Primitive representations by the norm x²+xy+9y²+70z². -/

namespace Heptagonal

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

/- Finding a point suitable for the local moves. -/

def K (x y z : ℤ) := x^2+x*y+9*y^2+70*z^2

def Target (m : ℤ) : Prop :=
  ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=4*m ∧ u%2=1

theorem direct {x y z m : ℤ} (he : K x y z=m) (hd : 3 ∣ x)
    (ho : (x+y)%2=1) : Target m := by
  obtain ⟨a,ha⟩ := hd
  subst x
  unfold K at he
  exact ⟨a+y,z,a-y,by linear_combination 4*he,by omega⟩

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

/- The invariant 4K = (2x+y)² + 35(y²+8z²) lets us remove common
factors of 3 from (y,z) without changing the parity of y. -/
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

/- A counterexample away from the axis must have y odd.
After preparation, choose one of x and -x-y, then a sign for z. -/
theorem orient {x y z m : ℤ} (he : K x y z=m) (ho : m%2=1) (hm : m%3=1)
    (hf : ¬Target m) (hn : y≠0 ∨ z≠0) :
    y%2=1 ∧ ∃ a b c : ℤ, K a b c=m ∧ a%2=0 ∧ b%2=1 ∧ ¬3 ∣ a ∧ 3 ∣ a+b ∧ 3 ∣ c-a := by
  obtain ⟨a,b,c,h,hb,hc⟩ := prepare he hn
  obtain ⟨hd,ht⟩ := modThree h hm hc
  have h' : K (-a-b) b c=m := by unfold K at h ⊢;linear_combination h
  have h₁ : 3 ∣ a → (a+b)%2≠1 := fun hn ho => hf (direct h hn ho)
  have h₂ : 3 ∣ a+b → a%2≠1 := fun hn ho => hf (direct h' (by omega) (by omega))
  have h₃ : a%2=1 ∨ b%2=1 := by
    by_contra! u
    have : 2 ∣ a*b := dvd_mul_of_dvd_left (by omega) _
    have := sqParity a
    have := sqParity b
    unfold K at h
    omega
  have h₄ : b%2=1 := by omega
  refine ⟨by omega,?_⟩
  obtain ⟨u,hu,hu₀,hu₁,hu₂⟩ :
      ∃ u : ℤ, K u b c=m ∧ u%2=0 ∧ ¬3 ∣ u ∧ 3 ∣ u+b := by
    by_cases ha : a%2=0
    · exact ⟨a,h,ha,by omega,by omega⟩
    exact ⟨-a-b,h',by omega,by omega,by omega⟩
  by_cases hit : 3 ∣ c-u
  · exact ⟨u,b,c,hu,hu₀,h₄,hu₁,hu₂,hit⟩
  refine ⟨u,b,-c,by simpa [K] using hu,hu₀,h₄,hu₁,hu₂,?_⟩
  rcases (show u%3=1 ∨ u%3=2 by omega) with h|h <;> omega

/- Certificates for rational isometries of K. -/

structure V where
  x : ℤ
  y : ℤ
  z : ℤ

def V.norm (v : V) : ℤ := K v.x v.y v.z

def V.lin (a v : V) : ℤ := a.x*v.x+a.y*v.y+a.z*v.z

def V.polar (u v : V) : ℤ :=
  2*u.x*v.x+u.x*v.y+u.y*v.x+18*u.y*v.y+140*u.z*v.z

/-- A row which is a multiple of the plane equation modulo p. -/
def V.aligned (p : ℤ) (d a : V) : Bool :=
  let k := if d.x=1 then a.x else a.y
  decide (p ∣ a.x-k*d.x ∧ p ∣ a.y-k*d.y ∧ p ∣ a.z-k*d.z)

theorem V.divide {p : ℤ} {d a v : V} (h : aligned p d a) (hd : p ∣ d.lin v) :
    p ∣ a.lin v := by
  unfold aligned at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  let k := if d.x=1 then a.x else a.y
  rw [show a.lin v=(a.x-k*d.x)*v.x+(a.y-k*d.y)*v.y+(a.z-k*d.z)*v.z+k*d.lin v by
    unfold lin;ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2.1 _))
    (dvd_mul_of_dvd_left h.2.2 _)) (dvd_mul_of_dvd_right hd _)

/-- The first entry cuts out the plane of integrality.
The other three entries are the rows of the numerator matrix. -/
structure Move where
  d : V
  a : V
  b : V
  c : V

def Move.mul (T : Move) (v : V) : V := ⟨T.a.lin v,T.b.lin v,T.c.lin v⟩

def Move.i (T : Move) : V := ⟨T.a.x,T.b.x,T.c.x⟩
def Move.j (T : Move) : V := ⟨T.a.y,T.b.y,T.c.y⟩
def Move.k (T : Move) : V := ⟨T.a.z,T.b.z,T.c.z⟩

def Move.gram (p : ℤ) (T : Move) : Prop :=
  T.i.norm=p^2 ∧ T.j.norm=9*p^2 ∧ T.k.norm=70*p^2 ∧
  T.i.polar T.j=p^2 ∧ T.i.polar T.k=0 ∧ T.j.polar T.k=0

instance (p : ℤ) (T : Move) : Decidable (T.gram p) := by unfold Move.gram;infer_instance

def Move.valid (p : ℤ) (T : Move) : Bool :=
  V.aligned p T.d T.a && V.aligned p T.d T.b && V.aligned p T.d T.c &&
    decide (T.gram p ∧ T.b.z%2=0 ∧
      ((T.b.y%2=1 ∧ T.a.y%2=0 ∧ T.a.z%2=0) ∨ (T.b.y%2=0 ∧ ¬ p ∣ 2*T.a.x+T.b.x)))

theorem Move.keep {p : ℤ} {T : Move} (h : T.gram p) (v : V) :
    (T.mul v).norm=p^2*v.norm := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [mul,i,j,k,V.lin,V.polar,V.norm,K] at *
  linear_combination v.x^2*h₁ + v.y^2*h₂ + v.z^2*h₃ +
    v.x*v.y*h₄ + v.x*v.z*h₅ + v.y*v.z*h₆

theorem Move.axis {p : ℤ} {T : Move} {u : ℤ} {v : V} (h : T.gram p)
    (hp : p≠0) (ha : T.a.lin v=p*u) (hb : T.b.lin v=0) (hc : T.c.lin v=0) :
    (2*T.a.x+T.b.x)*u=p*(2*v.x+v.y) := by
  obtain ⟨h₁,_,_,h₄,h₅,_⟩ := h
  apply mul_left_cancel₀ hp
  simp only [i,j,k,V.lin,V.polar,V.norm,K] at *
  linear_combination 2*v.x*h₁+v.y*h₄+v.z*h₅-
    (2*T.a.x+T.b.x)*ha-(T.a.x+18*T.b.x)*hb-140*T.c.x*hc

def Ready (m : ℤ) (v : V) : Prop :=
  v.norm=m ∧ v.x%2=0 ∧ v.y%2=1 ∧ ¬3 ∣ v.x

def V.scale (p : ℤ) (v : V) : V := ⟨p*v.x,p*v.y,p*v.z⟩

theorem V.linEven {a v : V} (hx : v.x%2=0) (hy : a.y%2=0) (hz : a.z%2=0) :
    (2:ℤ) ∣ a.lin v :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ v.x) _)
    (dvd_mul_of_dvd_left (by omega : (2:ℤ) ∣ a.y) _))
      (dvd_mul_of_dvd_left (by omega : (2:ℤ) ∣ a.z) _)

theorem oddCancel {p x : ℤ} (hp : p%2=1) (h : 2 ∣ p*x) : x%2=0 := by
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,hp] at h
  simpa using h

/-- Under the counterexample assumption every integral move returns a ready point.
If the second coordinate becomes even, orient forces an axial point. Polarizing
against the first column then contradicts the last test in valid. -/
theorem Move.run {p m : ℤ} {T : Move} {v : V} (hp : Prime p) (ho : p%2=1)
    (hu : ¬p ∣ m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Ready m v) (ht : T.valid p) (hd : p ∣ T.d.lin v) :
    T.b.y%2=1 ∧ ∃ w : V, T.mul v=w.scale p ∧ Ready m w := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hg,hz,hs⟩ := ht
  obtain ⟨x,hx⟩ := V.divide ha hd
  obtain ⟨y,hy⟩ := V.divide hb hd
  obtain ⟨z,hz'⟩ := V.divide hc hd
  have he : K x y z=m := by
    have hw := keep hg v
    rw [hv.1] at hw
    change K (T.a.lin v) (T.b.lin v) (T.c.lin v)=p^2*m at hw
    rw [hx,hy,hz'] at hw
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    unfold K at hw ⊢
    linear_combination hw
  have hodd : T.b.y%2=1 := by
    by_contra! heven
    have hall := V.linEven hv.2.1 (by omega : T.b.y%2=0) hz
    rw [hy] at hall
    have he' := oddCancel ho hall
    have hyz : y=0 ∧ z=0 := by
      by_contra! h
      have := (orient he (by omega) (by omega) hn (by omega)).1
      omega
    rw [hyz.1,mul_zero] at hy
    rw [hyz.2,mul_zero] at hz'
    have hk : p ∣ (2*T.a.x+T.b.x)*x := ⟨_,axis hg hp.ne_zero hx hy hz'⟩
    have hax := (hp.dvd_or_dvd hk).resolve_left (hs.resolve_left (fun h => heven h.1)).2
    have : x^2=m := by simpa [K,hyz.1,hyz.2] using he
    exact hu (this ▸ dvd_pow hax (by decide : 2≠0))
  have hy' : y%2=1 := by
    have h₁ : 2 ∣ T.b.x*v.x := dvd_mul_of_dvd_right (by have := hv.2.1;omega) _
    have h₂ : 2 ∣ T.b.z*v.z := dvd_mul_of_dvd_left (by omega) _
    have h₃ : (T.b.y*v.y)%2=1 := by rw [Int.mul_emod,hodd,hv.2.2.1];decide
    have h₄ : (p*y)%2=1 := by unfold V.lin at hy;omega
    rw [Int.mul_emod,ho] at h₄
    simpa using h₄
  have hxy : T.a.y%2=0 ∧ T.a.z%2=0 := by
    exact (hs.resolve_right (by omega)).2
  have h₀ : x%2=0 := oddCancel ho (hx ▸ V.linEven hv.2.1 hxy.1 hxy.2)
  refine ⟨hodd,⟨x,y,z⟩,by simp only [mul,V.scale,hx,hy,hz'],he,h₀,hy',?_⟩
  intro h
  exact hn (direct he h (by omega))

/- Projective coordinates for the finite computation. -/

/-- Equality in projective coordinates up to a nonzero scalar. -/
def Seen (q : ℕ) (u v : V) : Prop :=
  ∃ s : ZMod q, s≠0 ∧ (u.x:ZMod q)=s*v.x ∧ (u.y:ZMod q)=s*v.y ∧ (u.z:ZMod q)=s*v.z

theorem shifted {q : ℕ} (a u v : V) {s : ZMod q}
    (hx : (u.x:ZMod q)=s*v.x) (hy : (u.y:ZMod q)=s*v.y) (hz : (u.z:ZMod q)=s*v.z) :
    (a.lin u:ZMod q)=s*a.lin v := by
  unfold V.lin
  push_cast
  rw [hx,hy,hz]
  ring

theorem Seen.line {q : ℕ} [Fact q.Prime] {u v : V} (h : Seen q u v) (a : V) :
    (q:ℤ) ∣ a.lin u ↔ (q:ℤ) ∣ a.lin v := by
  obtain ⟨s,hs,hx,hy,hz⟩ := h
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,
    shifted a u v hx hy hz,mul_eq_zero,or_iff_right hs]

theorem Seen.move {p : ℤ} {q : ℕ} [Fact q.Prime] {u v w : V} {T : Move}
    (h : Seen q u v) (hp : (p:ZMod q)≠0) (he : T.mul v=w.scale p) :
    Seen q (T.mul u) w := by
  obtain ⟨s,hs,hx,hy,hz⟩ := h
  have f (a : V) (x : ℤ) (ha : a.lin v=p*x) :
      (a.lin u:ZMod q)=s*p*x := by
    rw [shifted a u v hx hy hz,ha,Int.cast_mul,mul_assoc]
  exact ⟨s*p,mul_ne_zero hs hp,f T.a w.x (congrArg V.x he),
    f T.b w.y (congrArg V.y he),f T.c w.z (congrArg V.z he)⟩

theorem Seen.first {q : ℕ} [Fact q.Prime] {u v : V} (h : Seen q u v) :
    (q:ℤ) ∣ u.x ↔ (q:ℤ) ∣ v.x := by
  simpa [V.lin] using h.line ⟨1,0,0⟩

def base : V := ⟨1,-1,1⟩

def Start (m : ℤ) (v : V) : Prop := Ready m v ∧ 3 ∣ v.x+v.y ∧ 3 ∣ v.z-v.x

theorem Start.show3 {v : V} {m : ℤ} (h : Start m v) : Seen 3 base v := by
  obtain ⟨⟨_,_,_,hx⟩,hy,hz⟩ := h
  have hx' : (v.x:ZMod 3)≠0 := fun t => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp t)
  have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hy
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hz
  push_cast at hy' hz'
  refine ⟨(v.x:ZMod 3)⁻¹,inv_ne_zero hx',?_,?_,?_⟩
  · simp [base,hx']
  · rw [show (v.y:ZMod 3)= -v.x from eq_neg_of_add_eq_zero_right hy']
    simp [base,hx']
  · rw [sub_eq_zero.mp hz']
    simp [base,hx']

def sample {q : ℕ} (i : Bool) (j k : Fin q) : V :=
  ⟨if i then 1 else 0,j.val,k.val⟩

def SquareAt (q : ℕ) (m : ℤ) : Prop := ∃ r : ZMod q, r≠0 ∧ r^2= -2*m

theorem SquareAt.unit {q : ℕ} {m : ℤ} [Fact q.Prime] (h : SquareAt q m) :
    ¬(q:ℤ) ∣ m := by
  obtain ⟨r,hr,he⟩ := h
  intro hd
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd,mul_zero] at he
  exact pow_ne_zero 2 hr he

/-- Euler's criterion for a nonzero square. -/
def splitTest (q : ℕ) (a : V) : Prop :=
  (-2*a.norm)^((q-1)/2)%(q:ℤ)=1

instance (q : ℕ) (a : V) : Decidable (splitTest q a) := by unfold splitTest;infer_instance

theorem chart {q : ℕ} [hq : Fact q.Prime] {v : V} {m : ℤ}
    (ho : q%2=1) (he : v.norm=m) (hs : SquareAt q m) :
    ∃ i : Bool, ∃ j k : Fin q, Seen q (sample i j k) v ∧ splitTest q (sample i j k) := by
  obtain ⟨r,hr,hr'⟩ := hs
  obtain ⟨s,i,hs,hi⟩ : ∃ (s : ZMod q) (i : Bool), s≠0 ∧
      (((if i then (1:ℤ) else 0):ℤ):ZMod q)=s*v.x := by
    by_cases h : (v.x:ZMod q)=0
    · exact ⟨1,false,one_ne_zero,by simp [h]⟩
    exact ⟨(v.x:ZMod q)⁻¹,true,inv_ne_zero h,by simp [h]⟩
  let j : Fin q := ⟨(s*v.y).val,ZMod.val_lt _⟩
  let k : Fin q := ⟨(s*v.z).val,ZMod.val_lt _⟩
  let a := sample i j k
  have hx : (a.x:ZMod q)=s*v.x := hi
  have hy : (a.y:ZMod q)=s*v.y := by simp [a,sample,j]
  have hz : (a.z:ZMod q)=s*v.z := by simp [a,sample,k]
  refine ⟨i,j,k,⟨s,hs,hx,hy,hz⟩,?_⟩
  have hw : ((-2*a.norm:ℤ):ZMod q)=(s*r)^2 := by
    have h := congrArg (fun t : ℤ => (t:ZMod q)) he
    unfold V.norm K at h ⊢
    push_cast at h ⊢
    rw [hx,hy,hz]
    linear_combination -2*s^2*h-s^2*hr'
  have ht : (-2*a.norm)^((q-1)/2) ≡ 1 [ZMOD (q:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_pow,hw,←pow_mul,show 2*((q-1)/2)=q-1 by omega]
    simpa only [Int.cast_one] using ZMod.pow_card_sub_one_eq_one (mul_ne_zero hs hr)
  have hq' := hq.out.one_lt
  exact ht.eq.trans (Int.emod_eq_of_lt (by decide) (by omega))

/- The two-prime test. At least two p-moves must be integral.
For each of them check the q-moves of the resulting point. -/

def hits (p : ℕ) (v : V) (T : Move) : Bool := decide ((p:ℤ) ∣ T.d.lin v)

def good (b : V) (T : Move) : Bool := decide (T.b.y%2=1 ∧ ¬3 ∣ T.a.lin b)

def clearAt (q : ℕ) (Q : List Move) (b a : V) : Bool :=
  Q.all fun T => !(hits q a T) || good b T

/- In this test b denotes the projective triple modulo 3 and a the
projective triple modulo q. When p ≠ 3,q, denominator p is a unit in
both fields, so just the numerator matrix is needed for a p-move. -/
def passes (q : ℕ) (P Q : List Move) (a : V) : Bool :=
  clearAt q Q base a && decide (2≤(P.filter fun T =>
    good base T && clearAt q Q (T.mul base) (T.mul a)).length)

structure Family (p : ℕ) (P : List Move) : Prop where
  prime : p.Prime
  odd : p%2=1
  unit : (p:ZMod 3)≠0
  valid : P.all (Move.valid p)
  two : ∀ (i : Bool) (j k : Fin p), splitTest p (sample i j k) →
    2≤(P.filter (hits p (sample i j k))).length

theorem monotoneCount {L : List Move} {f g : Move → Bool}
    (h : ∀ t ∈ L, f t=true → g t=true) :
    (L.filter f).length ≤ (L.filter g).length := by
  induction L with
  | nil => simp
  | cons t l ih =>
    have hl := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    rw [List.filter_cons,List.filter_cons]
    by_cases hf : f t=true
    · rw [if_pos hf,if_pos (ht hf),List.length_cons,List.length_cons]
      omega
    rw [if_neg hf]
    split
    · rw [List.length_cons]
      omega
    exact hl

theorem Family.choose {p : ℕ} {P : List Move} {m : ℤ} {v b : V} {T : Move}
    (D : Family p P) (hs : SquareAt p m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Ready m v) (hb : Seen 3 b v) (ht : T ∈ P) (hd : (p:ℤ) ∣ T.d.lin v) :
    good b T ∧ ∃ w : V, Ready m w ∧ Seen 3 (T.mul b) w ∧ T.mul v=w.scale p := by
  have : Fact p.Prime := ⟨D.prime⟩
  have h₀ := List.all_eq_true.mp D.valid _ ht
  obtain ⟨hy,w,he,hw⟩ := Move.run (Nat.prime_iff_prime_int.mp D.prime)
    (by exact_mod_cast D.odd) hs.unit hm hn hv h₀ hd
  have hb' := hb.move (by simpa using D.unit) he
  have hu : ¬3 ∣ T.a.lin b := fun h => hw.2.2.2 (hb'.first.mp h)
  exact ⟨decide_eq_true ⟨hy,hu⟩,w,hw,hb',he⟩

theorem Family.clear {q : ℕ} {Q : List Move} {m : ℤ} {v a b : V}
    (D : Family q Q) (hs : SquareAt q m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Ready m v) (hb : Seen 3 b v) (ha : Seen q a v) :
    clearAt q Q b a := by
  have : Fact q.Prime := ⟨D.prime⟩
  apply List.all_eq_true.mpr
  intro T ht
  by_cases h : (q:ℤ) ∣ T.d.lin a
  · rw [Bool.or_eq_true]
    exact Or.inr (D.choose hs hm hn hv hb ht ((ha.line _).mp h)).1
  simp [hits,h]

theorem Family.cross {p q : ℕ} {P Q : List Move} {m : ℤ} {v a : V}
    (D : Family p P) (E : Family q Q) (hpq : (p:ZMod q)≠0)
    (hp : SquareAt p m) (hq : SquareAt q m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Start m v) (ha : Seen q a v) : passes q P Q a := by
  have : Fact p.Prime := ⟨D.prime⟩
  have : Fact q.Prime := ⟨E.prime⟩
  obtain ⟨i,j,k,hv',hs⟩ := chart D.odd hv.1.1 hp
  rw [passes,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨E.clear hq hm hn hv.1 hv.show3 ha,(D.two i j k hs).trans (monotoneCount ?_)⟩
  intro T ht hh
  have hd := (hv'.line _).mp (of_decide_eq_true hh)
  obtain ⟨h,w,hw,hb,he⟩ := D.choose hp hm hn hv.1 hv.show3 ht hd
  rw [Bool.and_eq_true]
  exact ⟨h,E.clear hq hm hn hw hb (ha.move (by simpa using hpq) he)⟩

/- The extra symmetry at 3 removes the last possible lines. -/

def reflectAt (s : ℤ) : Move :=
  ⟨⟨1,1,0⟩,⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,3*s⟩⟩

theorem Start.changePoint {m : ℤ} {v : V} (hn : ¬Target m) (hv : Start m v) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∃ w : V, Start m w ∧ (reflectAt s).mul v=w.scale 3 := by
  obtain ⟨⟨he,hx,hy,hx'⟩,⟨k,hk⟩,hz⟩ := hv
  have h : K (k-3*v.y) (-k) v.z=m := by
    unfold V.norm K at he
    unfold K
    rw [show v.x=3*k-v.y by omega] at he
    linear_combination he
  have hn' : ¬3 ∣ k-3*v.y := fun t => hn (direct h t (by omega))
  have sign (a b : ℤ) (ha : ¬3 ∣ a) (hb : ¬3 ∣ b) : 3 ∣ a-b ∨ 3 ∣ -a-b := by
    clear * - ha hb
    rcases (show a%3=1 ∨ a%3=2 by omega) with g|g <;>
      rcases (show b%3=1 ∨ b%3=2 by omega) with f|f <;> omega
  have hh := sign v.z (k-3*v.y) (by clear * - hz hx';omega) hn'
  have hk' : (k-3*v.y)%2=0 ∧ (-k)%2=1 ∧ 3 ∣ k-3*v.y+(-k) := by
    clear * - hx hy hk
    omega
  rcases hh with hit|hit
  · refine ⟨1,Or.inl rfl,⟨k-3*v.y,-k,v.z⟩,⟨⟨h,hk'.1,hk'.2.1,hn'⟩,hk'.2.2,hit⟩,?_⟩
    simp only [reflectAt,Move.mul,V.lin,V.scale,V.mk.injEq]
    omega
  have h' : K (k-3*v.y) (-k) (-v.z)=m := by simpa [K] using h
  refine ⟨-1,Or.inr rfl,⟨k-3*v.y,-k,-v.z⟩,⟨⟨h',hk'.1,hk'.2.1,hn'⟩,hk'.2.2,hit⟩,?_⟩
  simp only [reflectAt,Move.mul,V.lin,V.scale,V.mk.injEq]
  omega

def Exclusion (q : ℕ) (P Q : List Move) : Prop :=
  ∀ (i : Bool) (j k : Fin q), let a := sample i j k
    splitTest q a → passes q P Q a →
    passes q P Q ((reflectAt 1).mul a) = false ∧ passes q P Q ((reflectAt (-1)).mul a) = false

theorem pair {p q : ℕ} {P Q : List Move} {m : ℤ} {x y z : ℤ}
    (D : Family p P) (E : Family q Q)
    (hpq : (p:ZMod q)≠0) (h3 : (3:ZMod q)≠0) (test : Exclusion q P Q)
    (hp : SquareAt p m) (hq : SquareAt q m) (hm : m%6=1)
    (he : K x y z=m) (hno : y≠0 ∨ z≠0) : Target m := by
  by_contra hn
  obtain ⟨_,u,v,w,hw⟩ := orient he (by omega) (by omega) hn hno
  have h : Start m ⟨u,v,w⟩ := ⟨⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1⟩,hw.2.2.2.2⟩
  have : Fact q.Prime := ⟨E.prime⟩
  obtain ⟨i,j,k,ha,hs⟩ := chart E.odd h.1.1 hq
  have out := test i j k hs (D.cross E hpq hp hq hm hn h ha)
  obtain ⟨s,hd,t,ht,he'⟩ := h.changePoint hn
  have key := D.cross E hpq hp hq hm hn ht (ha.move (by simpa using h3) he')
  rcases hd with rfl|rfl
  · rw [out.1] at key
    contradiction
  rw [out.2] at key
  contradiction

/- Explicit rotations and kernel checks. -/

def moves11 : List Move :=
  [⟨⟨1,3,1⟩,⟨5,-18,60⟩,⟨-2,5,20⟩,⟨-1,-3,-1⟩⟩,
   ⟨⟨1,3,-1⟩,⟨5,-18,-60⟩,⟨-2,5,-20⟩,⟨-1,-3,1⟩⟩,
   ⟨⟨1,-2,1⟩,⟨-3,-16,-80⟩,⟨-2,-7,20⟩,⟨-1,2,-1⟩⟩,
   ⟨⟨1,-2,-1⟩,⟨-3,-16,80⟩,⟨-2,-7,-20⟩,⟨-1,2,1⟩⟩,
   ⟨⟨1,1,-4⟩,⟨-6,-17,68⟩,⟨-1,10,4⟩,⟨-1,-1,-7⟩⟩,
   ⟨⟨1,1,4⟩,⟨-6,-17,-68⟩,⟨-1,10,-4⟩,⟨-1,-1,7⟩⟩,
   ⟨⟨1,0,-4⟩,⟨7,0,-72⟩,⟨-1,-11,4⟩,⟨-1,0,-7⟩⟩,
   ⟨⟨1,0,4⟩,⟨7,0,72⟩,⟨-1,-11,-4⟩,⟨-1,0,7⟩⟩,
   ⟨⟨1,-1,0⟩,⟨-5,27,0⟩,⟨-3,-8,0⟩,⟨0,0,-11⟩⟩,
   ⟨⟨1,2,0⟩,⟨-5,-32,0⟩,⟨-3,5,0⟩,⟨0,0,-11⟩⟩,
   ⟨⟨0,1,-5⟩,⟨-11,-2,-12⟩,⟨0,-7,24⟩,⟨0,-3,-7⟩⟩,
   ⟨⟨0,1,5⟩,⟨-11,-2,12⟩,⟨0,-7,-24⟩,⟨0,-3,7⟩⟩]

set_option maxHeartbeats 30000000 in
theorem family11 : Family 11 moves11 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

def moves17 : List Move :=
  [⟨⟨1,1,-8⟩,⟨1,1,-144⟩,⟨-1,16,8⟩,⟨-2,-2,-1⟩⟩,
   ⟨⟨1,1,8⟩,⟨1,1,144⟩,⟨-1,16,-8⟩,⟨-2,-2,1⟩⟩,
   ⟨⟨1,0,-8⟩,⟨1,0,-144⟩,⟨-1,-17,8⟩,⟨-2,0,-1⟩⟩,
   ⟨⟨1,0,8⟩,⟨1,0,144⟩,⟨-1,-17,-8⟩,⟨-2,0,1⟩⟩,
   ⟨⟨1,-8,-7⟩,⟨3,10,-140⟩,⟨0,-17,0⟩,⟨-2,-1,-3⟩⟩,
   ⟨⟨1,-8,7⟩,⟨3,10,140⟩,⟨0,-17,0⟩,⟨-2,-1,3⟩⟩,
   ⟨⟨1,3,-4⟩,⟨3,43,-80⟩,⟨-5,2,20⟩,⟨-1,-3,-13⟩⟩,
   ⟨⟨1,3,4⟩,⟨3,43,80⟩,⟨-5,2,-20⟩,⟨-1,-3,13⟩⟩,
   ⟨⟨1,-2,-4⟩,⟨3,-40,-80⟩,⟨-5,-7,20⟩,⟨-1,2,-13⟩⟩,
   ⟨⟨1,-2,4⟩,⟨3,-40,80⟩,⟨-5,-7,-20⟩,⟨-1,2,13⟩⟩,
   ⟨⟨1,4,-6⟩,⟨15,-8,-56⟩,⟨-1,13,-28⟩,⟨-1,-4,-11⟩⟩,
   ⟨⟨1,4,6⟩,⟨15,-8,56⟩,⟨-1,13,28⟩,⟨-1,-4,11⟩⟩,
   ⟨⟨1,-3,-6⟩,⟨-14,-9,84⟩,⟨-1,-14,-28⟩,⟨-1,3,-11⟩⟩,
   ⟨⟨1,-3,6⟩,⟨-14,-9,-84⟩,⟨-1,-14,28⟩,⟨-1,3,11⟩⟩,
   ⟨⟨1,-6,0⟩,⟨-13,27,0⟩,⟨-3,-16,0⟩,⟨0,0,-17⟩⟩,
   ⟨⟨1,7,0⟩,⟨-13,-40,0⟩,⟨-3,13,0⟩,⟨0,0,-17⟩⟩,
   ⟨⟨0,1,3⟩,⟨-17,-8,-24⟩,⟨0,-1,48⟩,⟨0,-6,-1⟩⟩,
   ⟨⟨0,1,-3⟩,⟨-17,-8,24⟩,⟨0,-1,-48⟩,⟨0,-6,1⟩⟩]

set_option maxHeartbeats 30000000 in
theorem family17 : Family 17 moves17 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 30000000 in
theorem exclude11_17 : Exclusion 17 moves11 moves17 := by
  unfold Exclusion
  decide +kernel

/- Prime squares, including the cases where one auxiliary prime divides the norm. -/

theorem nonaxis {m t : ℕ} (hne : m≠1) (ho : Odd m) (hc : m.Coprime 35)
    (hu : m ≡ t^2 [MOD 35]) :
    ∃ x y z : ℤ, K x y z=m ∧ (y≠0 ∨ z≠0) := by
  obtain ⟨x,y,z,he,r,s,w,hw⟩ := seed ho hc hu
  refine ⟨x,y,z,he,?_⟩
  by_contra! h
  have h₁ : x*r=1 := by simpa [h.1,h.2,mul_comm] using hw
  have h₂ : (m:ℤ)=1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h₁ with hx|hx <;>
      simpa [hx,h.1,h.2] using he.symm
  exact hne (by omega)

theorem splitSquare {p q : ℕ} [hq : Fact q.Prime]
    (hp : p.Prime) (hne : p≠q) (r : ZMod q) (hr : r≠0) (he : r^2= -2) :
    SquareAt q ((p^2:ℕ):ℤ) := by
  have hu : (p:ZMod q)≠0 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp
      ((ZMod.natCast_eq_zero_iff p q).mp h)).symm
  refine ⟨r*p,mul_ne_zero hr hu,?_⟩
  push_cast
  rw [mul_pow,he]

theorem primeSquare {p : ℕ} (hp : p.Prime) (hc : p.Coprime 210) :
    Target ((p^2:ℕ):ℤ) := by
  by_cases hp₁ : p=11
  · subst p;exact ⟨3,1,1,by decide,by decide⟩
  by_cases hp₂ : p=17
  · subst p;exact ⟨1,2,1,by decide,by decide⟩
  have ho : Odd p := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 210))
  have h₃ : ¬3 ∣ p := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.of_dvd_right (by decide : 3 ∣ 210)).symm
  have hm : ((p^2:ℕ):ℤ)%6=1 := by
    have he := ((Nat.mod_modEq p 6).pow 2).symm
    have ht := Nat.odd_iff.mp ho
    unfold Nat.ModEq at he
    rcases (show p%6=1 ∨ p%6=5 by omega) with h|h <;> rw [h] at he <;> omega
  have hne : p^2≠1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by decide : 2≠0))
  obtain ⟨x,y,z,he,hv⟩ := nonaxis (t:=p) hne ho.pow
    ((hc.of_dvd_right (by decide : 35 ∣ 210)).pow_left 2) (Nat.ModEq.refl _)
  exact pair family11 family17 (by decide) (by decide) exclude11_17
    (@splitSquare p 11 ⟨by decide⟩ hp hp₁ 3 (by decide) (by decide))
    (@splitSquare p 17 ⟨by decide⟩ hp hp₂ 7 (by decide) (by decide)) hm he hv

end Heptagonal

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R1_H1_R2.H2 := by
  intro p hp hc
  exact Heptagonal.primeSquare hp hc
