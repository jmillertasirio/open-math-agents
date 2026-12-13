import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R2

/-!
A squarefree sieve for the heptagonal, octagonal and nonagonal problem

Reduction of OeisA255916.conjecture_1.R1.H1.R2.H1 by @jmillertasirio.
Thanks to @Alewawa for the parent reduction. The rounding lemma,
square-root lemma and reduction of the leading minors adapt work by
@northwind-forge in PR 210530. The auxiliary form and first steps of
the local argument also appear in my prime-square proof, PR 286418.

We show that a counterexample d must exceed 210,000,000,000 and
that -2d cannot be a nonzero square at any prime in auxiliaryPrimes.
The two hypotheses separate the cases in which none or some of those
primes divide d.

* Use a determinant-4900 auxiliary lattice to produce a primitive
  point on K(x,y,z) = x² + xy + 9y² + 70z². Under the counterexample
  assumption every point off the first axis has y odd. We can choose
  x even, and then 3 does not divide x.
* Fix a prime q where -2d is a nonzero square. Integral isometries
  of denominator q impose constraints on the projective point at
  q, according to the projective point at 3. Assign a height to the
  point at q. A finite check proves that it has a move of
  denominator 3 decreasing the height, or is on one of a short list
  of lines modulo both primes. Those lines have the maximum height.
* On each line two moves of denominator 3 force matching lines for
  the images. Two matches modulo 3^k lift the original match to one
  modulo 3^(k+1), by a determinant calculation on the three minors.
  Thus the point is on that line over the rationals. Parity or a
  factor of 35 excludes each line.
* For the six possible progressions of d a separate bitset check
  handles the first billion indices. We also show positivity of the
  original count for n ≤ 1,000,000,000. Every shift is justified in Lean.
  The prime tables are certificates. The kernel checks every move,
  every height comparison and every entry of the finite calculation.
-/

namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1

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

private def K (x y z : ℤ) := x^2+x*y+9*y^2+70*z^2

private def Target (m : ℤ) : Prop :=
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

private structure V where
  x : ℤ
  y : ℤ
  z : ℤ

private def V.norm (v : V) : ℤ := K v.x v.y v.z

private def V.lin (a v : V) : ℤ := a.x*v.x+a.y*v.y+a.z*v.z

private def V.polar (u v : V) : ℤ :=
  2*u.x*v.x+u.x*v.y+u.y*v.x+18*u.y*v.y+140*u.z*v.z

private def V.aligned (p : ℤ) (d a : V) : Bool :=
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
private structure Move where
  d : V
  a : V
  b : V
  c : V

private def Move.mul (T : Move) (v : V) : V := ⟨T.a.lin v,T.b.lin v,T.c.lin v⟩

private def Move.i (T : Move) : V := ⟨T.a.x,T.b.x,T.c.x⟩
private def Move.j (T : Move) : V := ⟨T.a.y,T.b.y,T.c.y⟩
private def Move.k (T : Move) : V := ⟨T.a.z,T.b.z,T.c.z⟩

private def Move.gram (p : ℤ) (T : Move) : Prop :=
  T.i.norm=p^2 ∧ T.j.norm=9*p^2 ∧ T.k.norm=70*p^2 ∧
  T.i.polar T.j=p^2 ∧ T.i.polar T.k=0 ∧ T.j.polar T.k=0

local instance (p : ℤ) (T : Move) : Decidable (T.gram p) := by unfold Move.gram;infer_instance

private def Move.valid (p : ℤ) (T : Move) : Bool :=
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

private def Ready (m : ℤ) (v : V) : Prop :=
  v.norm=m ∧ v.x%2=0 ∧ v.y%2=1 ∧ ¬3 ∣ v.x

private def V.scale (p : ℤ) (v : V) : V := ⟨p*v.x,p*v.y,p*v.z⟩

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

private def Seen (q : ℕ) (u v : V) : Prop :=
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

private def base : V := ⟨1,-1,1⟩

private def Start (m : ℤ) (v : V) : Prop := Ready m v ∧ 3 ∣ v.x+v.y ∧ 3 ∣ v.z-v.x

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

private def sample {q : ℕ} (i : Bool) (j k : Fin q) : V :=
  ⟨if i then 1 else 0,j.val,k.val⟩

private def SquareAt (q : ℕ) (m : ℤ) : Prop := ∃ r : ZMod q, r≠0 ∧ r^2= -2*m

theorem SquareAt.unit {q : ℕ} {m : ℤ} [Fact q.Prime] (h : SquareAt q m) :
    ¬(q:ℤ) ∣ m := by
  obtain ⟨r,hr,he⟩ := h
  intro hd
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd,mul_zero] at he
  exact pow_ne_zero 2 hr he

private def splitTest (q : ℕ) (a : V) : Prop :=
  (-2*a.norm)^((q-1)/2)%(q:ℤ)=1

local instance (q : ℕ) (a : V) : Decidable (splitTest q a) := by unfold splitTest;infer_instance

/- The point of the local tests is to force an integral move with a forbidden image. -/

private def hits (p : ℕ) (v : V) (T : Move) : Bool := decide ((p:ℤ) ∣ T.d.lin v)

private def good (b : V) (T : Move) : Bool := decide (T.b.y%2=1 ∧ ¬3 ∣ T.a.lin b)

private def clearAt (q : ℕ) (Q : List Move) (b a : V) : Bool :=
  Q.all fun T => !(hits q a T) || good b T

/- Recognition of projective points using three minors. -/

private def D (u v : V) : ℤ := u.x*v.y-u.y*v.x
private def E (u v : V) : ℤ := u.x*v.z-u.z*v.x
private def F (u v : V) : ℤ := u.y*v.z-u.z*v.y

private def Meets (p : ℤ) (u v : V) : Prop :=
  p ∣ D u v ∧ p ∣ E u v ∧ p ∣ F u v

local instance (p : ℤ) (u v : V) : Decidable (Meets p u v) := by unfold Meets;infer_instance

private def NonzeroAt (p : ℤ) (u : V) : Prop := ¬p ∣ u.x ∨ ¬p ∣ u.y ∨ ¬p ∣ u.z

local instance (p : ℤ) (u : V) : Decidable (NonzeroAt p u) := by unfold NonzeroAt;infer_instance

theorem NonzeroAt.of_unit {m p : ℤ} {v : V} (h : v.norm=m) (hh : ¬p ∣ m) :
    NonzeroAt p v := by
  by_contra! ht
  unfold NonzeroAt at ht
  push Not at ht
  apply hh
  rw [←h]
  unfold V.norm K
  exact dvd_add (dvd_add (dvd_add (dvd_pow ht.1 (by decide)) (dvd_mul_of_dvd_left ht.1 _))
    (dvd_mul_of_dvd_right (dvd_pow ht.2.1 (by decide)) _))
      (dvd_mul_of_dvd_right (dvd_pow ht.2.2 (by decide)) _)

theorem Seen.link {q : ℕ} [Fact q.Prime] {a b v : V} (ha : Seen q a v)
    (hb : Seen q b v) : Meets q a b := by
  obtain ⟨s,_,hx,hy,hz⟩ := ha
  obtain ⟨t,_,ix,iy,iz⟩ := hb
  unfold Meets D E F
  simp only [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,hx,hy,hz,ix,iy,iz]
  exact ⟨by ring,by ring,by ring⟩

theorem Seen.nonzero {q : ℕ} [Fact q.Prime] {a b : V} (ha : Seen q a b) (hb : NonzeroAt q b) :
    NonzeroAt q a := by
  obtain ⟨s,hs,hx,hy,hz⟩ := ha
  simpa only [NonzeroAt,←ZMod.intCast_zmod_eq_zero_iff_dvd,hx,hy,hz,mul_eq_zero,
    or_iff_right hs] using hb

theorem Seen.trans {q : ℕ} [Fact q.Prime] {a b c : V} (ha : Seen q a b)
    (hb : Seen q b c) : Seen q a c := by
  obtain ⟨s,hs,hx,hy,hz⟩ := ha
  obtain ⟨t,ht,ix,iy,iz⟩ := hb
  exact ⟨s*t,mul_ne_zero hs ht,by rw [hx,ix,mul_assoc],
    by rw [hy,iy,mul_assoc],by rw [hz,iz,mul_assoc]⟩

theorem meet_seen {q : ℕ} [Fact q.Prime] {a b : V}
    (ha : NonzeroAt q a) (hb : NonzeroAt q b) (h : Meets q a b) : Seen q a b := by
  simp only [NonzeroAt,Meets,D,E,F,←ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub,Int.cast_mul,sub_eq_zero] at ha hb h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have key {s t : ZMod q} (ht : t≠0)
      (hx : a.x*t=s*b.x) (hy : a.y*t=s*b.y) (hz : a.z*t=s*b.z) : Seen q a b := by
    have hs : s≠0 := by
      intro he
      rw [he,zero_mul,mul_eq_zero,or_iff_left ht] at hx hy hz
      exact ha.elim (fun g => g hx) (fun g => g.elim (fun l => l hy) (fun l => l hz))
    have eq {x y : ZMod q} (hh : x*t=s*y) : x=s/t*y := by
      rw [div_mul_eq_mul_div,eq_div_iff ht]
      exact hh
    exact ⟨s/t,div_ne_zero hs ht,eq hx,eq hy,eq hz⟩
  rcases hb with h|h|h
  · exact key h rfl h₁.symm h₂.symm
  · exact key h h₁ rfl h₃.symm
  exact key h h₂ h₃ rfl

private def shapes : List V := [⟨1,0,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩]

theorem Ready.atThree {m : ℤ} {v : V} (h : Ready m v) (hm : m%6=1) :
    ∃ b ∈ shapes, Seen 3 b v := by
  obtain ⟨he,h₀,h₁,hx⟩ := h
  have hh : NonzeroAt 3 v := Or.inl hx
  by_cases g : 3 ∣ v.y ∧ 3 ∣ v.z
  · refine ⟨⟨1,0,0⟩,by simp [shapes],meet_seen (by decide) hh ?_⟩
    simpa [Meets,D,E,F] using g
  obtain ⟨hz,hy⟩ := modThree he (by omega) (by omega)
  have hy := hy.resolve_left hx
  by_cases hj : 3 ∣ v.z-v.x
  · exact ⟨base,by simp [shapes,base],Start.show3 ⟨⟨he,h₀,h₁,hx⟩,hy,hj⟩⟩
  refine ⟨⟨1,-1,-1⟩,by simp [shapes],meet_seen (by decide) hh ?_⟩
  simp only [Meets,D,E,F,one_mul,neg_one_mul]
  clear * - hx hz hy hj
  rcases (show v.x%3=1 ∨ v.x%3=2 by omega) with u|u <;>
    rcases (show v.z%3=1 ∨ v.z%3=2 by omega) with w|w <;> omega

/- Finite elimination by moves of denominator three. -/

private def switch : Move := ⟨⟨1,1,0⟩,⟨1,-8,0⟩,⟨-1,-1,0⟩,⟨0,0,-3⟩⟩
private def plus : Move := ⟨⟨0,1,1⟩,⟨3,2,-4⟩,⟨0,-1,8⟩,⟨0,-1,-1⟩⟩
private def minus : Move := ⟨⟨0,1,-1⟩,⟨3,2,4⟩,⟨0,-1,-8⟩,⟨0,-1,1⟩⟩

private def active (T : Move) (a : V) : Prop := T.valid 3 ∧ 3 ∣ T.d.lin a

local instance (T : Move) (a : V) : Decidable (active T a) := by unfold active;infer_instance

private def includesLine (q : ℕ) (L : List V) (v : V) : Prop :=
  ∃ w ∈ L, Seen 3 w v ∧ Seen q w v

private def covers (m : ℤ) (q : ℕ) (L : List V) : Prop :=
  ∀ v, Ready m v → includesLine q L v

private def matchesLine (q : ℕ) (b a w : V) : Bool :=
  decide (Meets 3 w b ∧ Meets q w a ∧ ¬3 ∣ w.x ∧ NonzeroAt q w)

theorem advance {m : ℤ} {q : ℕ} [Fact q.Prime] (hu : (3:ZMod q)≠0)
    (hm : m%6=1) (hn : ¬Target m) {v a : V} (hv : Ready m v)
    (ha : Seen 3 a v) (ha' : Seen q a v) {T : Move} (ht : active T a) :
    ∃ u : V, Ready m u ∧ Seen q (T.mul a) u ∧ T.mul v=u.scale 3 := by
  obtain ⟨_,u,he,hr⟩ := Move.run (p:=3) (by norm_num) (by decide) (by omega)
    hm hn hv ht.1 ((ha.line _).mp ht.2)
  exact ⟨u,hr,ha'.move (by simpa using hu) he,he⟩

/-
Lifting at 3

Use D,E,F as the coordinates of the exterior product in that order.
A matched pair at level k maps to another such pair along each legal
move. In the other direction two matches of level k force a match of
level k+1. This is a rank calculation over the integers.
-/

private def wedge (a b : V) : V := ⟨D a b,E a b,F a b⟩
private def normal (a : V) : V := ⟨a.z,-a.y,a.x⟩
private def det (a b c : V) := a.x*F b c-a.y*E b c+a.z*D b c

theorem recover {a b c v : V} {r : ℕ}
    (hd : ¬3 ∣ det a b c) (ha : 3^r ∣ a.lin v) (hb : 3^r ∣ b.lin v) (hc : 3^r ∣ c.lin v) :
    3^r ∣ v.x ∧ 3^r ∣ v.y ∧ 3^r ∣ v.z := by
  have h : IsCoprime ((3:ℤ)^r) (det a b c) :=
    (Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left
  constructor
  · apply h.dvd_of_dvd_mul_left
    rw [show det a b c*v.x=F b c*a.lin v+F c a*b.lin v+F a b*c.lin v by
      unfold det F E D V.lin;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)
  constructor
  · apply h.dvd_of_dvd_mul_left
    rw [show det a b c*v.y= -E b c*a.lin v-E c a*b.lin v-E a b*c.lin v by
      unfold det F E D V.lin;ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)
  · apply h.dvd_of_dvd_mul_left
    rw [show det a b c*v.z=D b c*a.lin v+D c a*b.lin v+D a b*c.lin v by
      unfold det F E D V.lin;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)

private def r₀ : V := ⟨0,1,1⟩
private def r₁ : V := ⟨-1,8,4⟩
private def r₂ : V := ⟨-1,-8,-4⟩

private def raises (T : Move) (r : V) : Prop :=
  ∀ (u v : V) (k : ℕ), Meets ((3:ℤ)^(k+2)) (T.mul u) (T.mul v) →
    3^(k+1) ∣ r.lin (wedge u v)

theorem raise₀ : raises switch r₀ := by
  intro u v k hh
  have h := hh.2.2
  rw [pow_succ',show F (switch.mul u) (switch.mul v)=3*r₀.lin (wedge u v) by
    simp only [switch,r₀,wedge,Move.mul,V.lin,F,E,D];ring] at h
  exact (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp h

theorem raise₁ : raises plus r₁ := by
  intro u v k hh
  have h := hh.1
  rw [pow_succ',show D (plus.mul u) (plus.mul v)=3*r₁.lin (wedge u v) by
    simp only [plus,r₁,wedge,Move.mul,V.lin,F,E,D];ring] at h
  exact (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp h

theorem raise₂ : raises minus r₂ := by
  intro u v k hh
  have h := hh.1
  rw [pow_succ',show D (minus.mul u) (minus.mul v)=3*r₂.lin (wedge u v) by
    simp only [minus,r₂,wedge,Move.mul,V.lin,F,E,D];ring] at h
  exact (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp h

theorem meets_scaled {k : ℕ} {s : ℤ} {a v : V}
    (h : Meets ((3:ℤ)^k) a v) :
    Meets ((3:ℤ)^(k+2)) (a.scale (s*3)) (v.scale 3) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := h
  unfold Meets
  rw [pow_add]
  refine ⟨⟨s*i,?_⟩,⟨s*j,?_⟩,⟨s*l,?_⟩⟩ <;> simp only [D,E,F,V.scale] at *
  · linear_combination 9*s*hi
  · linear_combination 9*s*hj
  · linear_combination 9*s*hl

private def same (a b : V) : Prop := a.x=b.x ∧ a.y=b.y ∧ a.z=b.z

local instance (a b : V) : Decidable (same a b) := by unfold same;infer_instance

theorem same.eq {a b : V} (h : same a b) : a=b := by
  cases a;cases b
  rw [V.mk.injEq];exact h

private def along (q : ℕ) (W : List V) (a : V) (T : Move) : Bool :=
  decide (active T a) && W.all fun b =>
    decide (Meets q (T.mul a) b → same (T.mul a) (b.scale 3) ∨ same (T.mul a) (b.scale (-3)))

private def locked (q : ℕ) (W : List V) (a : V) : Bool :=
  let A := along q W a switch
  let B := along q W a plus
  let C := along q W a minus
  (A && B && decide (¬3 ∣ det (normal a) r₀ r₁)) ||
  (A && C && decide (¬3 ∣ det (normal a) r₀ r₂)) ||
  (B && C && decide (¬3 ∣ det (normal a) r₁ r₂))

set_option maxHeartbeats 1000000 in
theorem liftAtThree {m : ℤ} {q : ℕ} [Fact q.Prime] (hu : (3:ZMod q)≠0)
    (hm : m%6=1) (hn : ¬Target m) {W : List V} (hc : covers m q W)
    (hl : W.all (locked q W)) (k : ℕ) :
    ∀ (a v : V), a ∈ W → Ready m v → Seen 3 a v → Seen q a v → Meets (3^k) a v := by
  induction k with
  | zero => intros; simp [Meets]
  | succ k ih =>
    intro a v ha hv h₃ hq
    have step {T : Move} {r : V} (hr : raises T r) (ht : along q W a T) :
        3^(k+1) ∣ r.lin (wedge a v) := by
      rw [along,Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨u,hᵤ,he,he'⟩ := advance hu hm hn hv h₃ hq ht.1
      obtain ⟨b,hb,h₁,h₂⟩ := hc u hᵤ
      have hj := ih b u hb hᵤ h₁ h₂
      have hh := (of_decide_eq_true (List.all_eq_true.mp ht.2 b hb)) (he.link h₂)
      apply hr
      rw [he']
      rcases hh with hp | hp
      · rw [hp.eq]
        exact meets_scaled (s:=1) hj
      rw [hp.eq]
      exact meets_scaled (s:=-1) hj
    have h0 : 3^(k+1) ∣ (normal a).lin (wedge a v) := by
      rw [show (normal a).lin (wedge a v)=0 by simp only [normal,V.lin,wedge,D,E,F];ring]
      exact dvd_zero _
    have key := List.all_eq_true.mp hl a ha
    simp only [locked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at key
    rcases key with (⟨⟨h,i⟩,j⟩ | ⟨⟨h,i⟩,j⟩) | ⟨⟨h,i⟩,j⟩
    · exact recover j h0 (step raise₀ h) (step raise₁ i)
    · exact recover j h0 (step raise₀ h) (step raise₂ i)
    exact recover j h0 (step raise₁ h) (step raise₂ i)

/- A compatible line must be the actual direction of the point.
Rule out each such direction by parity or a common factor with 35. -/

private def dividesNorm (p : ℤ) (a : V) : Prop :=
  p ∣ a.norm ∧ (¬p ∣ a.x ∨ ¬p ∣ a.z)

local instance (p : ℤ) (a : V) : Decidable (dividesNorm p a) := by unfold dividesNorm;infer_instance

private def obstructed (a : V) : Bool :=
  decide (a.x%2=1 ∨ (a.y%2=0 ∧ a.z%2=1) ∨ dividesNorm 5 a ∨ dividesNorm 7 a)

theorem V.norm_scale (v : V) (t : ℤ) : (v.scale t).norm=t^2*v.norm := by
  simp only [V.norm,K,scale]
  ring

theorem propNorm {m p : ℤ} {a v : V} (hp : Prime p) (h : dividesNorm p a)
    (hv : v.norm=m) (hd : D a v=0) (he : E a v=0) (hf : F a v=0) : p ∣ m := by
  have key (s t : ℤ) (hs : ¬p ∣ s) (hh : v.scale s=a.scale t) : p ∣ m := by
    have ht : p ∣ s^2*m := by
      rw [←hv,←V.norm_scale,hh,V.norm_scale]
      exact dvd_mul_of_dvd_right h.1 _
    exact (hp.dvd_or_dvd ht).resolve_left fun g => hs (hp.dvd_of_dvd_pow g)
  unfold D at hd
  unfold E at he
  unfold F at hf
  rcases h.2 with hx|hz
  · apply key a.x v.x hx
    simp only [V.scale,V.mk.injEq]
    exact ⟨mul_comm _ _,by linear_combination hd,by linear_combination he⟩
  apply key a.z v.z hz
  simp only [V.scale,V.mk.injEq]
  exact ⟨by linear_combination -he,by linear_combination -hf,mul_comm _ _⟩

theorem impossible {m : ℤ} {a v : V} (h5 : ¬5 ∣ m) (h7 : ¬7 ∣ m) (hv : Ready m v)
    (ho : obstructed a) (h : ∀ k : ℕ, Meets (3^k) a v) : False := by
  have lim (r : ℤ) (hr : ∀ k : ℕ, 3^k ∣ r) : r=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hr r.natAbs)
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hd := lim _ fun k => (h k).1
  have he := lim _ fun k => (h k).2.1
  have hf := lim _ fun k => (h k).2.2
  rw [obstructed,decide_eq_true_eq] at ho
  rcases ho with hx|⟨hy,hz⟩|ha|ha
  · have h₁ : (a.x*v.y)%2=1 := by rw [Int.mul_emod,hx,hv.2.2.1];decide
    have h₂ : (a.y*v.x)%2=0 := by rw [Int.mul_emod,hv.2.1,mul_zero];decide
    unfold D at hd
    omega
  · have h₁ : (a.z*v.y)%2=1 := by rw [Int.mul_emod,hz,hv.2.2.1];decide
    have h₂ : (a.y*v.z)%2=0 := by rw [Int.mul_emod,hy,zero_mul];decide
    unfold F at hf
    omega
  · exact h5 (propNorm (by norm_num) ha hv.1 hd he hf)
  exact h7 (propNorm (by norm_num) ha hv.1 hd he hf)

private def resolves (q : ℕ) : Prop :=
  ∀ {m x y z : ℤ}, m%6=1 → ¬5 ∣ m → ¬7 ∣ m → K x y z=m → (y≠0 ∨ z≠0) →
    SquareAt q m → Target m

/- A projectively invariant height for eliminating residue classes. -/

theorem conciseChart {q : ℕ} [hq : Fact q.Prime] {v : V} {m : ℤ}
    (ho : q%2=1) (he : v.norm=m) (hs : SquareAt q m) :
    ∃ i : Bool, ∃ j k : Fin q, (i=true ∨ j.val≤1) ∧ Seen q (sample i j k) v ∧ splitTest q (sample i j k) := by
  obtain ⟨r,hr,hr'⟩ := hs
  obtain ⟨s,i,hs,hi,hj⟩ : ∃ (s : ZMod q) (i : Bool), s≠0 ∧
      (((if i then (1:ℤ) else 0):ℤ):ZMod q)=s*v.x ∧ (i=true ∨ (s*v.y).val≤1) := by
    by_cases h : (v.x:ZMod q)=0
    · by_cases g : (v.y:ZMod q)=0
      · exact ⟨1,false,one_ne_zero,by simp [h],by simp [g]⟩
      exact ⟨(v.y:ZMod q)⁻¹,false,inv_ne_zero g,by simp [h],Or.inr (by simp [g,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hq.out.one_lt])⟩
    exact ⟨(v.x:ZMod q)⁻¹,true,inv_ne_zero h,by simp [h],Or.inl rfl⟩
  let j : Fin q := ⟨(s*v.y).val,ZMod.val_lt _⟩
  let k : Fin q := ⟨(s*v.z).val,ZMod.val_lt _⟩
  let a := sample i j k
  have hx : (a.x:ZMod q)=s*v.x := hi
  have hy : (a.y:ZMod q)=s*v.y := by simp [a,sample,j]
  have hz : (a.z:ZMod q)=s*v.z := by simp [a,sample,k]
  refine ⟨i,j,k,hj,⟨s,hs,hx,hy,hz⟩,?_⟩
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

private def pivot (q : ℕ) (v : V) : ℤ := if v.x%(q:ℤ)=0 then v.y else v.x

private def coord (q : ℕ) (v : V) (z : ℤ) : ℤ :=
  (((pivot q v%(q:ℤ))^(q-2)%(q:ℤ))*z)%(q:ℤ)

private def tag (q : ℕ) (v : V) : ℕ × ℕ :=
  let i := if v.x%(q:ℤ)=0 then (if v.y%(q:ℤ)=0 then q+1 else q) else (coord q v v.y).toNat
  (i,(coord q v v.z).toNat)

theorem Seen.tag_eq {q : ℕ} [hq : Fact q.Prime] {a v : V} (h : Seen q a v) :
    tag q a=tag q v := by
  obtain ⟨s,hs,hx,hy,hz⟩ := h
  have zc {x y : ℤ} (he : (x:ZMod q)=s*y) : x%(q:ℤ)=0 ↔ y%(q:ℤ)=0 := by
    rw [←Int.dvd_iff_emod_eq_zero,←Int.dvd_iff_emod_eq_zero,
      ←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,he,
      mul_eq_zero,or_iff_right hs]
  have hp : (pivot q a:ZMod q)=s*pivot q v := by
    simp only [pivot,zc hx]
    split <;> assumption
  have eq {x y : ℤ} (he : (x:ZMod q)=s*y) : coord q a x=coord q v y := by
    have red (n : ℤ) : ((n%(q:ℤ):ℤ):ZMod q)=n :=
      (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.mod_modEq _ _)
    unfold coord
    apply Int.ModEq.eq
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul,red,red,
      Int.cast_pow,Int.cast_pow,red,red,hp,he,mul_pow]
    have ht : s^(q-2)*s=1 := by
      rw [←pow_succ,show q-2+1=q-1 by have := hq.out.two_le;omega]
      exact ZMod.pow_card_sub_one_eq_one hs
    linear_combination (pivot q v:ZMod q)^(q-2)*y*ht
  simp only [tag,zc hx,zc hy,eq hy,eq hz]

/- The table is indexed by the normalized projective point with
z and -z identified. A cell contains the height and two indices
into the list of q-moves. All three values are just hints. -/
private def cell (q table : ℕ) (a : V) : ℕ :=
  let u := tag q a
  table >>> (20*(u.1*((q+1)/2)+min u.2 (q-u.2)))

private def height (q table : ℕ) (a : V) : ℕ := cell q table a % 16

theorem Seen.height_eq {q : ℕ} [Fact q.Prime] {a v : V} (h : Seen q a v) (table : ℕ) :
    height q table a = height q table v := by
  simp only [height,cell,h.tag_eq]

/- The bounded calculation for one prime. -/

private structure Rotations (p : ℕ) (P : List Move) : Prop where
  prime : p.Prime
  odd : p%2=1
  unit : (p:ZMod 3)≠0
  valid : P.all (Move.valid p)

theorem Rotations.choose {p : ℕ} {P : List Move} {m : ℤ} {v b : V} {T : Move}
    (D : Rotations p P) (hs : SquareAt p m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Ready m v) (hb : Seen 3 b v) (ht : T ∈ P) (hd : (p:ℤ) ∣ T.d.lin v) :
    good b T ∧ ∃ w : V, Ready m w ∧ Seen 3 (T.mul b) w ∧ T.mul v=w.scale p := by
  have : Fact p.Prime := ⟨D.prime⟩
  have h₀ := List.all_eq_true.mp D.valid _ ht
  obtain ⟨hy,w,he,hw⟩ := Move.run (Nat.prime_iff_prime_int.mp D.prime)
    (by exact_mod_cast D.odd) hs.unit hm hn hv h₀ hd
  have hb' := hb.move (by simpa using D.unit) he
  have hu : ¬3 ∣ T.a.lin b := fun h => hw.2.2.2 (hb'.first.mp h)
  exact ⟨decide_eq_true ⟨hy,hu⟩,w,hw,hb',he⟩

theorem Rotations.clear {q : ℕ} {Q : List Move} {m : ℤ} {v a b : V}
    (D : Rotations q Q) (hs : SquareAt q m) (hm : m%6=1) (hn : ¬Target m)
    (hv : Ready m v) (hb : Seen 3 b v) (ha : Seen q a v) :
    clearAt q Q b a := by
  have : Fact q.Prime := ⟨D.prime⟩
  apply List.all_eq_true.mpr
  intro T ht
  by_cases h : (q:ℤ) ∣ T.d.lin a
  · rw [Bool.or_eq_true]
    exact Or.inr (D.choose hs hm hn hv hb ht ((ha.line _).mp h)).1
  simp [hits,h]

private def selected (q table paired : ℕ) (Q : List Move) (a : V) : List Move :=
  let bits := cell q table a
  let read (i : ℕ) := if 2*(tag q a).2>q ∧ i<paired then i ^^^ 1 else i
  Q[read ((bits >>> 4)%256)]?.toList ++ Q[read ((bits >>> 12)%256)]?.toList

theorem fromSelected {q table paired : ℕ} {Q : List Move} {a : V} :
    selected q table paired Q a ⊆ Q := by
  intro T ht
  simp only [selected,List.mem_append,Option.mem_toList] at ht
  exact ht.elim (fun e => List.mem_of_getElem? e) (fun e => List.mem_of_getElem? e)

private def smaller (q table : ℕ) (a b : V) (T : Move) : Bool :=
  decide (active T b ∧ height q table (T.mul a)<height q table a)

private def atPoint (q table paired : ℕ) (Q : List Move) (W : List V) (a : V) : Bool :=
  let L := selected q table paired Q a
  shapes.all fun b => !(clearAt q L b a) ||
    ([switch,plus,minus].any (smaller q table a b) || W.any (matchesLine q b a))

private def descendTest (q table paired : ℕ) (Q : List Move) (W : List V) : Prop :=
  ∀ (i : Bool) (j : Fin q), i=true ∨ j.val≤1 → ∀ k : Fin q, let a := sample i j k
    splitTest q a → atPoint q table paired Q W a

theorem down {q table paired : ℕ} {m : ℤ} {Q : List Move} {W : List V}
    (D : Rotations q Q) (hu : (3:ZMod q)≠0) (hs : SquareAt q m)
    (hm : m%6=1) (hn : ¬Target m) (hw : W.all fun w => height q table w == 15)
    (hc : descendTest q table paired Q W) :
    covers m q W := by
  have : Fact q.Prime := ⟨D.prime⟩
  suffices ∀ n : ℕ, ∀ v : V, height q table v≤n → Ready m v → includesLine q W v from
    fun v hv => this _ v le_rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hh hv
    obtain ⟨i,j,k,hj,ha,ht⟩ := conciseChart D.odd hv.1 hs
    obtain ⟨b,hb,hb'⟩ := hv.atThree hm
    have h : clearAt q (selected q table paired Q (sample i j k)) b (sample i j k) :=
      List.all_eq_true.mpr fun T hT =>
        List.all_eq_true.mp (D.clear hs hm hn hv hb' ha) _ (fromSelected hT)
    have key := List.all_eq_true.mp (hc i j hj k ht) _ hb
    rw [h] at key
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at key
    rcases key with ⟨T,_,ht'⟩|⟨w,hw,hw'⟩
    · rw [smaller,decide_eq_true_eq] at ht'
      obtain ⟨_,u,he,hr⟩ := Move.run (p:=3) (by norm_num) (by decide) (by omega)
        hm hn hv ht'.1.1 ((hb'.line _).mp ht'.1.2)
      have hu' := ha.move (by simpa using hu) he
      have hl := ht'.2
      rw [hu'.height_eq,ha.height_eq] at hl
      obtain ⟨w,hW,_,hwu⟩ := ih _ (hl.trans_le hh) _ le_rfl hr
      have ht : height q table w=15 := eq_of_beq (List.all_eq_true.mp hw _ hW)
      rw [hwu.height_eq] at ht
      have htop : height q table v<16 := Nat.mod_lt _ (by decide)
      omega
    · rw [matchesLine,decide_eq_true_eq] at hw'
      have h₃ : NonzeroAt 3 v := Or.inl hv.2.2.2
      exact ⟨w,hw,(meet_seen (Or.inl hw'.2.2.1) (hb'.nonzero h₃) hw'.1).trans hb',
        (meet_seen hw'.2.2.2 (ha.nonzero (.of_unit hv.1 hs.unit)) hw'.2.1).trans ha⟩

theorem settle {q table paired : ℕ} {Q : List Move} {W : List V}
    (hq : Rotations q Q) (hu : (3:ZMod q)≠0)
    (check : descendTest q table paired Q W)
    (test : W.all fun w => height q table w == 15) (hl : W.all (locked q W))
    (ho : W.all obstructed) : resolves q := by
  intro m x y z hm h5 h7 he hno hs
  by_contra hn
  have : Fact q.Prime := ⟨hq.prime⟩
  have hc := down hq hu hs hm hn test check
  obtain ⟨_,u,v,w,hr⟩ := orient he (by omega) (by omega) hn hno
  have hv : Ready m ⟨u,v,w⟩ := ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1⟩
  obtain ⟨a,ha,h₃,hq'⟩ := hc _ hv
  exact impossible h5 h7 hv (List.all_eq_true.mp ho a ha)
    (fun k => liftAtThree hu hm hn hc hl k a _ ha hv h₃ hq')

/- The test at 13. -/

private def axes13 : List V :=
  [ ⟨2,1,-1⟩, ⟨2,1,1⟩, ⟨4,-3,0⟩, ⟨8,-2,-1⟩, ⟨8,-2,1⟩ ]

private def moves13 : List Move :=
  [ ⟨⟨1,2,-4⟩,⟨-3,-32,64⟩,⟨-3,7,12⟩,⟨-1,-2,-9⟩⟩,
    ⟨⟨1,2,4⟩,⟨-3,-32,-64⟩,⟨-3,7,-12⟩,⟨-1,-2,9⟩⟩,
    ⟨⟨1,-1,-4⟩,⟨6,-19,-76⟩,⟨-3,-10,12⟩,⟨-1,1,-9⟩⟩,
    ⟨⟨1,-1,4⟩,⟨6,-19,76⟩,⟨-3,-10,-12⟩,⟨-1,1,9⟩⟩,
    ⟨⟨1,4,1⟩,⟨9,-16,-56⟩,⟨-2,5,-28⟩,⟨-1,-4,-1⟩⟩,
    ⟨⟨1,4,-1⟩,⟨9,-16,56⟩,⟨-2,5,28⟩,⟨-1,-4,1⟩⟩,
    ⟨⟨1,-3,1⟩,⟨-7,-18,84⟩,⟨-2,-7,-28⟩,⟨-1,3,-1⟩⟩,
    ⟨⟨1,-3,-1⟩,⟨-7,-18,-84⟩,⟨-2,-7,28⟩,⟨-1,3,1⟩⟩,
    ⟨⟨1,3,-6⟩,⟨10,-9,-60⟩,⟨-1,10,-20⟩,⟨-1,-3,-7⟩⟩,
    ⟨⟨1,3,6⟩,⟨10,-9,60⟩,⟨-1,10,20⟩,⟨-1,-3,7⟩⟩,
    ⟨⟨1,-2,-6⟩,⟨-9,-8,80⟩,⟨-1,-11,-20⟩,⟨-1,2,-7⟩⟩,
    ⟨⟨1,-2,6⟩,⟨-9,-8,-80⟩,⟨-1,-11,20⟩,⟨-1,2,7⟩⟩,
    ⟨⟨1,-5,0⟩,⟨11,-16,0⟩,⟨-3,-11,0⟩,⟨0,0,-13⟩⟩,
    ⟨⟨1,6,0⟩,⟨11,27,0⟩,⟨-3,8,0⟩,⟨0,0,-13⟩⟩ ]

private def table13 : ℕ := (
    (0xd0c009010000000a050060200000000000000000b0300000008070040000000000000000000605300000020100a09000000000000000000000000000000008060050020b02000000000000b010000000000004030000000706f0c0400c0300c0a00c0720c0800c000000000701f09020000000000000000000000b0a000000000000b06100000000000804001000090000a041000000000000000060300000000000000000503000000000000a01209080080200700f00000000000000000000050400d0a00d0600d0400d0200d0100d09000000000000805000000000000a0610000003020000000000000000030100b0900705100000 <<< 0))

theorem rotations13 : Rotations 13 moves13 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend13 : descendTest 13 table13 12 moves13 axes13 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single13 : resolves 13 := by
  exact settle rotations13 (by decide) descend13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 17. -/

private def axes17 : List V :=
  [ ⟨1,0,0⟩, ⟨2,1,-4⟩, ⟨2,1,4⟩, ⟨8,-11,-1⟩, ⟨8,-11,1⟩,
    ⟨8,-2,-1⟩, ⟨8,-2,1⟩, ⟨32,1,-1⟩, ⟨32,1,1⟩, ⟨34,-3,0⟩ ]

private def moves17 : List Move :=
  [ ⟨⟨1,1,-8⟩,⟨1,1,-144⟩,⟨-1,16,8⟩,⟨-2,-2,-1⟩⟩,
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
    ⟨⟨0,1,3⟩,⟨-17,-8,-24⟩,⟨0,-1,48⟩,⟨0,-6,-1⟩⟩,
    ⟨⟨0,1,-3⟩,⟨-17,-8,24⟩,⟨0,-1,-48⟩,⟨0,-6,1⟩⟩,
    ⟨⟨1,-6,0⟩,⟨-13,27,0⟩,⟨-3,-16,0⟩,⟨0,0,-17⟩⟩,
    ⟨⟨1,7,0⟩,⟨-13,-40,0⟩,⟨-3,13,0⟩,⟨0,0,-17⟩⟩ ]

private def table17 : ℕ := (
    (0x111000c080000000f0500b060000000000000000000000302f0a060000000e0500d0800000000000000000000001000000000000000000000000c0b009060030000000005040000000000008040000000d00000000070300e0a000000000000e0700a0000c05000000000000903100000000001100011080110b0110600f111110d01103211040000000000004010000000000000000000000e0310b090070600e0800000000000070100a050000000d0300000000000000000c0600000000000000000f0100403f00000090800904f000000000000000000000e0b0060300d010000000f0c000000000000000000000070500a0310800000000000000a091000000000000000040000f031000000d0c00d05000000000000b0000e060000000803f0000000000000000f000000000000000000000000503f0c0700b0a010010100d010070100a01004010080100300f10000000000000b052060100e09000000000000c030000000000000000000000f0d00000008010000000b031060500000000000000000000000000090700c0a003010000000f0ef <<< 0))

theorem rotations17 : Rotations 17 moves17 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend17 : descendTest 17 table17 16 moves17 axes17 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single17 : resolves 17 := by
  exact settle rotations17 (by decide) descend17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 19. -/

private def axes19 : List V :=
  [ ⟨1,0,0⟩, ⟨2,1,-1⟩, ⟨2,1,1⟩, ⟨4,-3,0⟩, ⟨4,2,-1⟩,
    ⟨4,2,1⟩, ⟨14,7,-1⟩, ⟨14,7,1⟩, ⟨20,-5,-2⟩, ⟨20,-5,2⟩,
    ⟨32,6,-3⟩, ⟨32,6,3⟩, ⟨40,-10,-1⟩, ⟨40,-10,1⟩ ]

private def moves19 : List Move :=
  [ ⟨⟨1,2,-8⟩,⟨3,-32,128⟩,⟨-3,13,24⟩,⟨-2,-4,-3⟩⟩,
    ⟨⟨1,2,8⟩,⟨3,-32,-128⟩,⟨-3,13,-24⟩,⟨-2,-4,3⟩⟩,
    ⟨⟨1,-1,-8⟩,⟨3,35,128⟩,⟨-3,-16,24⟩,⟨-2,2,-3⟩⟩,
    ⟨⟨1,-1,8⟩,⟨3,35,-128⟩,⟨-3,-16,-24⟩,⟨-2,2,3⟩⟩,
    ⟨⟨1,-8,-6⟩,⟨9,-34,-92⟩,⟨-1,-11,44⟩,⟨-2,-3,-7⟩⟩,
    ⟨⟨1,-8,6⟩,⟨9,-34,92⟩,⟨-1,-11,-44⟩,⟨-2,-3,7⟩⟩,
    ⟨⟨1,9,-6⟩,⟨9,43,-92⟩,⟨-1,10,44⟩,⟨-2,1,-7⟩⟩,
    ⟨⟨1,9,6⟩,⟨9,43,92⟩,⟨-1,10,-44⟩,⟨-2,1,7⟩⟩,
    ⟨⟨1,-9,-5⟩,⟨9,14,-140⟩,⟨0,-19,0⟩,⟨-2,-1,-9⟩⟩,
    ⟨⟨1,-9,5⟩,⟨9,14,140⟩,⟨0,-19,0⟩,⟨-2,-1,9⟩⟩,
    ⟨⟨1,6,7⟩,⟨11,9,-132⟩,⟨-5,8,-16⟩,⟨-1,-6,-7⟩⟩,
    ⟨⟨1,6,-7⟩,⟨11,9,132⟩,⟨-5,8,16⟩,⟨-1,-6,7⟩⟩,
    ⟨⟨1,-5,7⟩,⟨11,2,-132⟩,⟨-5,-13,-16⟩,⟨-1,5,-7⟩⟩,
    ⟨⟨1,-5,-7⟩,⟨11,2,132⟩,⟨-5,-13,16⟩,⟨-1,5,7⟩⟩,
    ⟨⟨1,1,-2⟩,⟨-15,-34,68⟩,⟨-2,17,4⟩,⟨-1,-1,-17⟩⟩,
    ⟨⟨1,1,2⟩,⟨-15,-34,-68⟩,⟨-2,17,-4⟩,⟨-1,-1,17⟩⟩,
    ⟨⟨1,0,-2⟩,⟨17,0,-72⟩,⟨-2,-19,4⟩,⟨-1,0,-17⟩⟩,
    ⟨⟨1,0,2⟩,⟨17,0,72⟩,⟨-2,-19,-4⟩,⟨-1,0,17⟩⟩,
    ⟨⟨0,1,-7⟩,⟨19,18,-12⟩,⟨0,-17,24⟩,⟨0,-3,-17⟩⟩,
    ⟨⟨0,1,7⟩,⟨19,18,12⟩,⟨0,-17,-24⟩,⟨0,-3,17⟩⟩ ]

private def table19 : ℕ := (
    (0xf0b01307000000000000400100000000000d0800000011102110df1205200000000000602000000000000b080000000f0e0110e8000000d0a00704000000000000000003000000000908011030000000000000000120d6000000b010090600f04100000110700e01300000130a000000090510d0200000000000000001105f000000000009000000000b03000000120ff0d0700000013115090200e060000000a0400000000000000000c000000001108100000000000000000000070100f0c00000013020050401101100000120810e0300c0500a060000000000000000000001104f000000c0700b0200800f130ff00000000000000000000110c100000000000000000000120470a080000000603001000110600d030130b0000000f01000000000000000008050000001100100000000000d050000000e020000000a0701209200000121140b040000000f060000000d000090300000000000000001102000000000000000009070000000e040130d30a01000000110b0000000f0901201200000000000000005020000000d0cf110910700000000000001303000000000000e0c0000000b0a0110a00f08304020000000000000000120010000000000070600000013060000000c080000000000000000040100e0b003020110f10c0a0030100000000000000000705000000000001312f <<< 0))

theorem rotations19 : Rotations 19 moves19 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend19 : descendTest 19 table19 20 moves19 axes19 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single19 : resolves 19 := by
  exact settle rotations19 (by decide) descend19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 23. -/

private def axes23 : List V :=
  [ ⟨2,3,0⟩, ⟨4,-1,-1⟩, ⟨4,-1,1⟩, ⟨4,2,-1⟩, ⟨4,2,1⟩ ]

private def moves23 : List Move :=
  [ ⟨⟨1,3,-8⟩,⟨8,-45,120⟩,⟨-5,8,40⟩,⟨-2,-6,-7⟩⟩,
    ⟨⟨1,3,8⟩,⟨8,-45,-120⟩,⟨-5,8,-40⟩,⟨-2,-6,7⟩⟩,
    ⟨⟨1,-2,-8⟩,⟨-3,-40,-160⟩,⟨-5,-13,40⟩,⟨-2,4,-7⟩⟩,
    ⟨⟨1,-2,8⟩,⟨-3,-40,160⟩,⟨-5,-13,-40⟩,⟨-2,4,7⟩⟩,
    ⟨⟨1,-9,-6⟩,⟨-15,43,44⟩,⟨-1,-14,52⟩,⟨-2,-5,-11⟩⟩,
    ⟨⟨1,-9,6⟩,⟨-15,43,-44⟩,⟨-1,-14,-52⟩,⟨-2,-5,11⟩⟩,
    ⟨⟨1,10,-6⟩,⟨-15,-58,44⟩,⟨-1,13,52⟩,⟨-2,3,-11⟩⟩,
    ⟨⟨1,10,6⟩,⟨-15,-58,-44⟩,⟨-1,13,-52⟩,⟨-2,3,11⟩⟩,
    ⟨⟨1,4,-4⟩,⟨9,-56,56⟩,⟨-7,-5,28⟩,⟨-1,-4,-19⟩⟩,
    ⟨⟨1,4,4⟩,⟨9,-56,-56⟩,⟨-7,-5,-28⟩,⟨-1,-4,19⟩⟩,
    ⟨⟨1,-3,-4⟩,⟨9,65,56⟩,⟨-7,-2,28⟩,⟨-1,3,-19⟩⟩,
    ⟨⟨1,-3,4⟩,⟨9,65,-56⟩,⟨-7,-2,-28⟩,⟨-1,3,19⟩⟩,
    ⟨⟨1,2,-2⟩,⟨-9,-64,64⟩,⟨-6,11,12⟩,⟨-1,-2,-21⟩⟩,
    ⟨⟨1,2,2⟩,⟨-9,-64,-64⟩,⟨-6,11,-12⟩,⟨-1,-2,21⟩⟩,
    ⟨⟨1,-1,-2⟩,⟨15,-38,-76⟩,⟨-6,-17,12⟩,⟨-1,1,-21⟩⟩,
    ⟨⟨1,-1,2⟩,⟨15,-38,76⟩,⟨-6,-17,-12⟩,⟨-1,1,21⟩⟩,
    ⟨⟨1,7,11⟩,⟨-13,-22,156⟩,⟨-5,11,-32⟩,⟨-1,-7,-11⟩⟩,
    ⟨⟨1,7,-11⟩,⟨-13,-22,-156⟩,⟨-5,11,32⟩,⟨-1,-7,11⟩⟩,
    ⟨⟨1,-6,11⟩,⟨-13,9,156⟩,⟨-5,-16,-32⟩,⟨-1,6,-11⟩⟩,
    ⟨⟨1,-6,-11⟩,⟨-13,9,-156⟩,⟨-5,-16,32⟩,⟨-1,6,11⟩⟩,
    ⟨⟨1,8,3⟩,⟨21,-16,40⟩,⟨-3,-1,60⟩,⟨-1,-8,-3⟩⟩,
    ⟨⟨1,8,-3⟩,⟨21,-16,-40⟩,⟨-3,-1,-60⟩,⟨-1,-8,3⟩⟩,
    ⟨⟨1,-7,3⟩,⟨-18,-35,-100⟩,⟨-3,-2,60⟩,⟨-1,7,-3⟩⟩,
    ⟨⟨1,-7,-3⟩,⟨-18,-35,100⟩,⟨-3,-2,-60⟩,⟨-1,7,3⟩⟩ ]

private def table23 : ℕ := (
    (0x90800000000000170000000000000130b000000110e014040000000903007060000000000000000000000f0501206010020160c00000015092000000100007020000001101000000150a017040130e0000000c09000000000000000000000000000000000000161200f0300700009050000000c0a0000001110f0000000000100400000000000140ef0000013010170b0000000c06003020000001600000000120b00000009021110f0000000000000000140500d0c0050300a07000000000000e09000000000001510000000000000d000171600000017110151200901000000000000a0300f070000000d04000000000000000000000140900e05000000000000000000000160d013060110200b0a00000012090000001006017020000000b040140d00f010000000000000000090000b0300e0710000000000161100d05000000000000000015130000001208000000000000a04000000150d10000017030100700f0000000000000151100e08200000000000d0100000000000000000a0600502000000131201304000000080600d0211400000000000000000000000110b0170f000000170e0000000d03008071100b0000000000000000000001401012040000000a010130d00000000000110800000000000000001503016070000000f0e00f0d1000000000017150000000a080000000604002000121000000000000 <<< 0) +
    (0x120e01604011000000000000007031140a00000000000000000c08100000100c01406013020000000000005010160800000000000000000e0a000000000000f0c000000030000704000000171400b0801211000000000000000000000000000c0b01613000000000000000000000080500e031070101514000000040100f0a0110c0000000000015061120200000017080000000000016060150210000000000130c000000000000a00000000000001008005040000001005000000140f0000000c07f12010000000000000000160b00 <<< 4096))

theorem rotations23 : Rotations 23 moves23 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend23 : descendTest 23 table23 24 moves23 axes23 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single23 : resolves 23 := by
  exact settle rotations23 (by decide) descend23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 29. -/

private def axes29 : List V :=
  [ ⟨2,1,-1⟩, ⟨2,1,1⟩, ⟨4,-10,-1⟩, ⟨4,-10,1⟩, ⟨4,-6,-3⟩,
    ⟨4,-6,3⟩, ⟨4,-3,0⟩, ⟨4,2,-1⟩, ⟨4,2,1⟩, ⟨28,2,-1⟩,
    ⟨28,2,1⟩ ]

private def moves29 : List Move :=
  [ ⟨⟨1,2,12⟩,⟨13,-32,-192⟩,⟨-3,23,-36⟩,⟨-3,-6,-7⟩⟩,
    ⟨⟨1,2,-12⟩,⟨13,-32,192⟩,⟨-3,23,36⟩,⟨-3,-6,7⟩⟩,
    ⟨⟨1,-1,12⟩,⟨-10,-19,228⟩,⟨-3,-26,-36⟩,⟨-3,3,-7⟩⟩,
    ⟨⟨1,-1,-12⟩,⟨-10,-19,-228⟩,⟨-3,-26,36⟩,⟨-3,3,7⟩⟩,
    ⟨⟨1,3,-5⟩,⟨5,-72,120⟩,⟨-8,5,40⟩,⟨-2,-6,-19⟩⟩,
    ⟨⟨1,3,5⟩,⟨5,-72,-120⟩,⟨-8,5,-40⟩,⟨-2,-6,19⟩⟩,
    ⟨⟨1,-2,-5⟩,⟨3,-64,-160⟩,⟨-8,-13,40⟩,⟨-2,4,-19⟩⟩,
    ⟨⟨1,-2,5⟩,⟨3,-64,160⟩,⟨-8,-13,-40⟩,⟨-2,4,19⟩⟩,
    ⟨⟨1,4,-8⟩,⟨15,-56,112⟩,⟨-7,1,56⟩,⟨-2,-8,-13⟩⟩,
    ⟨⟨1,4,8⟩,⟨15,-56,-112⟩,⟨-7,1,-56⟩,⟨-2,-8,13⟩⟩,
    ⟨⟨1,-3,-8⟩,⟨-8,-63,-168⟩,⟨-7,-8,56⟩,⟨-2,6,-13⟩⟩,
    ⟨⟨1,-3,8⟩,⟨-8,-63,168⟩,⟨-7,-8,-56⟩,⟨-2,6,13⟩⟩,
    ⟨⟨1,-13,-3⟩,⟨-16,63,48⟩,⟨-5,-22,44⟩,⟨-2,-3,-23⟩⟩,
    ⟨⟨1,-13,3⟩,⟨-16,63,-48⟩,⟨-5,-22,-44⟩,⟨-2,-3,23⟩⟩,
    ⟨⟨1,14,-3⟩,⟨21,62,-92⟩,⟨-5,17,44⟩,⟨-2,1,-23⟩⟩,
    ⟨⟨1,14,3⟩,⟨21,62,92⟩,⟨-5,17,-44⟩,⟨-2,1,23⟩⟩,
    ⟨⟨1,-10,-11⟩,⟨-23,27,108⟩,⟨-1,10,-76⟩,⟨-2,-9,-7⟩⟩,
    ⟨⟨1,-10,11⟩,⟨-23,27,-108⟩,⟨-1,10,76⟩,⟨-2,-9,7⟩⟩,
    ⟨⟨1,11,-11⟩,⟨-23,-50,108⟩,⟨-1,-11,-76⟩,⟨-2,7,-7⟩⟩,
    ⟨⟨1,11,11⟩,⟨-23,-50,-108⟩,⟨-1,-11,76⟩,⟨-2,7,7⟩⟩,
    ⟨⟨1,6,-6⟩,⟨-15,-61,148⟩,⟨-7,16,-16⟩,⟨-1,-6,-23⟩⟩,
    ⟨⟨1,6,6⟩,⟨-15,-61,-148⟩,⟨-7,16,16⟩,⟨-1,-6,23⟩⟩,
    ⟨⟨1,-5,-6⟩,⟨-15,46,148⟩,⟨-7,-23,-16⟩,⟨-1,5,-23⟩⟩,
    ⟨⟨1,-5,6⟩,⟨-15,46,-148⟩,⟨-7,-23,16⟩,⟨-1,5,23⟩⟩,
    ⟨⟨1,10,7⟩,⟨-21,-7,172⟩,⟨-5,8,-64⟩,⟨-1,-10,-7⟩⟩,
    ⟨⟨1,10,-7⟩,⟨-21,-7,-172⟩,⟨-5,8,64⟩,⟨-1,-10,7⟩⟩,
    ⟨⟨1,-9,7⟩,⟨-21,-14,172⟩,⟨-5,-13,-64⟩,⟨-1,9,-7⟩⟩,
    ⟨⟨1,-9,-7⟩,⟨-21,-14,-172⟩,⟨-5,-13,64⟩,⟨-1,9,7⟩⟩,
    ⟨⟨1,5,0⟩,⟨-7,81,0⟩,⟨-9,-16,0⟩,⟨0,0,-29⟩⟩,
    ⟨⟨1,-4,0⟩,⟨-7,-88,0⟩,⟨-9,7,0⟩,⟨0,0,-29⟩⟩ ]

private def table29 : ℕ := (
    (0x1304f000000000007000000000e080180c0170201b1a0000000d020150900000005001191300e0b01a06f000001710000000000000000000000000001a010150e000000000001307018170000000000000000000000b03000000110800c04000000150d01709100000130f000000110101b020000000000000000000000000019060000000b0a014060191001613000000000000000000000000000f051000000a01000000000001b0800d0c00c0901413000000000000000000000160a0000001a100180400000007020000000f00000000130301a051140a000000000000000000000000001900000000160e00000000000110d009080120800c0b00000014000000001b0e1110700000000000000000000000000050300000017160100e0120120000000000140200b0400000000000000000000017060000001b0d018090000000000008070120c000000190f0140501701010030000001a0b0000000000000000000000000000000000001a1700000000000000001814000000000000f020000000d010090410b070111000000016041080300c0601b120000000000014110000000000000000190a000000000000f0e0191100000000000000000000016120000000a000140700e051000001b0930000000000030200000000000020000a0800e0c000000121000000006041161401a18000000000000000000000 <<< 0) +
    (0x17140000000605f0000000000110600000000000040300000000000000000d0b0120901b0f0000001401000000191800000000000000001917000000100800c050000000000000000120701a0000b020140e00000016020000000000000000000000000006000180d00e091000000000012041100a000000151401c0401c0001c1b01c0e01c1601c0701c0801c0c01c0a01c1101c1901c0301c1201c150000001d1801d0f01d1101d0111d0a01d0201d0d01d0901d1601d1b01d0511d0601d1501d121000000a07000000000000000000000000000f030080420c0100000000000181501a161000001312f0000000000000000b050000001a0d01909000000000000000015020100f0170711301100000000001b03000000000001806000000000000000017080150c01100000000130e0000000504100000000000000011040170d009000000000e0711b1500000000000130b00000019030000001700000000190e010020000000000000000150500000008061130c000000000001a0a00000000000000000f070160d009010000001a1500000018030130a010040000000000000000000001b05f00000000000000000000150a000000160ff130201901000000110c000000000000706000000180a00d060090301511000000000001b130000000000000000160510000000000010010000000000100b000000000000 <<< 4096) +
    (0x1d1c00d0900000007030180500000000000000001b100000000f010160b0000000000014120000000f0b000000050121a07000000000000000019120000000d03014090000000000016100000000000000000000001b1800b0800f0c00000002010121100000000 <<< 8192))

theorem rotations29 : Rotations 29 moves29 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend29 : descendTest 29 table29 28 moves29 axes29 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single29 : resolves 29 := by
  exact settle rotations29 (by decide) descend29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 37. -/

private def axes37 : List V :=
  [ ⟨2,3,0⟩, ⟨4,-1,-1⟩, ⟨4,-1,1⟩, ⟨4,2,-1⟩, ⟨4,2,1⟩,
    ⟨8,-2,-1⟩, ⟨8,-2,1⟩, ⟨32,6,-3⟩, ⟨32,6,3⟩, ⟨40,-10,-1⟩,
    ⟨40,-10,1⟩ ]

private def moves37 : List Move :=
  [ ⟨⟨1,-17,12⟩,⟨-3,88,-184⟩,⟨-5,11,88⟩,⟨-4,-6,-11⟩⟩,
    ⟨⟨1,-17,-12⟩,⟨-3,88,184⟩,⟨-5,11,-88⟩,⟨-4,-6,11⟩⟩,
    ⟨⟨1,18,12⟩,⟨8,107,96⟩,⟨-5,-16,88⟩,⟨-4,2,-11⟩⟩,
    ⟨⟨1,18,-12⟩,⟨8,107,-96⟩,⟨-5,-16,-88⟩,⟨-4,2,11⟩⟩,
    ⟨⟨1,11,11⟩,⟨-15,94,20⟩,⟨-1,-11,100⟩,⟨-4,-7,-7⟩⟩,
    ⟨⟨1,11,-11⟩,⟨-15,94,-20⟩,⟨-1,-11,-100⟩,⟨-4,-7,7⟩⟩,
    ⟨⟨1,-10,11⟩,⟨-15,-109,20⟩,⟨-1,10,100⟩,⟨-4,3,-7⟩⟩,
    ⟨⟨1,-10,-11⟩,⟨-15,-109,-20⟩,⟨-1,10,-100⟩,⟨-4,3,7⟩⟩,
    ⟨⟨1,3,18⟩,⟨10,-81,180⟩,⟨-9,10,60⟩,⟨-3,-9,-17⟩⟩,
    ⟨⟨1,3,-18⟩,⟨10,-81,-180⟩,⟨-9,10,-60⟩,⟨-3,-9,17⟩⟩,
    ⟨⟨1,-2,18⟩,⟨-1,-72,-240⟩,⟨-9,-19,60⟩,⟨-3,6,-17⟩⟩,
    ⟨⟨1,-2,-18⟩,⟨-1,-72,240⟩,⟨-9,-19,-60⟩,⟨-3,6,17⟩⟩,
    ⟨⟨1,6,-13⟩,⟨11,-45,264⟩,⟨-11,8,32⟩,⟨-2,-12,-11⟩⟩,
    ⟨⟨1,6,13⟩,⟨11,-45,-264⟩,⟨-11,8,-32⟩,⟨-2,-12,11⟩⟩,
    ⟨⟨1,-5,-13⟩,⟨11,56,264⟩,⟨-11,-19,32⟩,⟨-2,10,-11⟩⟩,
    ⟨⟨1,-5,13⟩,⟨11,56,-264⟩,⟨-11,-19,-32⟩,⟨-2,10,11⟩⟩,
    ⟨⟨1,5,-8⟩,⟨-15,73,-176⟩,⟨-9,-8,72⟩,⟨-2,-10,-21⟩⟩,
    ⟨⟨1,5,8⟩,⟨-15,73,176⟩,⟨-9,-8,-72⟩,⟨-2,-10,21⟩⟩,
    ⟨⟨1,-4,-8⟩,⟨-15,-88,-176⟩,⟨-9,-1,72⟩,⟨-2,8,-21⟩⟩,
    ⟨⟨1,-4,8⟩,⟨-15,-88,176⟩,⟨-9,-1,-72⟩,⟨-2,8,21⟩⟩,
    ⟨⟨1,-13,-10⟩,⟨-19,62,-180⟩,⟨-8,-7,80⟩,⟨-2,-11,-17⟩⟩,
    ⟨⟨1,-13,10⟩,⟨-19,62,180⟩,⟨-8,-7,-80⟩,⟨-2,-11,17⟩⟩,
    ⟨⟨1,14,-10⟩,⟨27,82,100⟩,⟨-8,-1,80⟩,⟨-2,9,-17⟩⟩,
    ⟨⟨1,14,10⟩,⟨27,82,-100⟩,⟨-8,-1,-80⟩,⟨-2,9,17⟩⟩,
    ⟨⟨1,-16,-3⟩,⟨-27,62,44⟩,⟨-5,-31,52⟩,⟨-2,-5,-31⟩⟩,
    ⟨⟨1,-16,3⟩,⟨-27,62,-44⟩,⟨-5,-31,-52⟩,⟨-2,-5,31⟩⟩,
    ⟨⟨1,17,-3⟩,⟨32,63,-96⟩,⟨-5,26,52⟩,⟨-2,3,-31⟩⟩,
    ⟨⟨1,17,3⟩,⟨32,63,96⟩,⟨-5,26,-52⟩,⟨-2,3,31⟩⟩,
    ⟨⟨1,-18,-2⟩,⟨-33,2,140⟩,⟨0,-37,0⟩,⟨-2,-1,-33⟩⟩,
    ⟨⟨1,-18,2⟩,⟨-33,2,-140⟩,⟨0,-37,0⟩,⟨-2,-1,33⟩⟩,
    ⟨⟨1,13,7⟩,⟨21,14,-260⟩,⟨-11,5,-40⟩,⟨-1,-13,-7⟩⟩,
    ⟨⟨1,13,-7⟩,⟨21,14,260⟩,⟨-11,5,40⟩,⟨-1,-13,7⟩⟩,
    ⟨⟨1,-12,7⟩,⟨-10,9,300⟩,⟨-11,-16,-40⟩,⟨-1,12,-7⟩⟩,
    ⟨⟨1,-12,-7⟩,⟨-10,9,-300⟩,⟨-11,-16,40⟩,⟨-1,12,7⟩⟩,
    ⟨⟨1,7,-6⟩,⟨33,46,-124⟩,⟨-7,25,-32⟩,⟨-1,-7,-31⟩⟩,
    ⟨⟨1,7,6⟩,⟨33,46,124⟩,⟨-7,25,32⟩,⟨-1,-7,31⟩⟩,
    ⟨⟨1,-6,-6⟩,⟨33,-13,-124⟩,⟨-7,-32,-32⟩,⟨-1,6,-31⟩⟩,
    ⟨⟨1,-6,6⟩,⟨33,-13,124⟩,⟨-7,-32,32⟩,⟨-1,6,31⟩⟩ ]

private def table37 : ℕ := (
    (0x1e1400903010000000001206000000000000000000000000001c163000000d0b005040140900000000000251002318f000001c01f00000200d01613f0e02000000000000000000000000001a0701f04000000110c0000001d1b01f16125150080700000000000000002303000000180a3000000000000000200f004001000000000000000000001700200000110f025060000000a02000000150c01e1301d0800000000000232101a0400000000000191800000000000000001b0a00000000000250e021120171100000000000190101f0300000015040000001c060220800d0c0210b0000000000000000190200000000000251c0000000d070000001300022110090401a1700000000000140e400000000001d06018012000001b0b0000002012022090250f00000000000000001404000000000001e0301611000000000000000009020220e0000000000000000000001f1400c0b0251801d1600000013060201a0000000000010010000000000000000000002314000000160801b1201e0010000000000000002504000000100b00e0700000000000211801c0c00302000000170301507000000000000000000000230121c100210400d080000001a0f01913000000000001f0b10000000000000000f0d0211f00000012100000001b1901715006040000000000000000252300000000000020000a0800000000000 <<< 0) +
    (0x30000000f0bf0000000000150001b100000000000000000232200e01018161000001a0c000000201d000000240800502000000100600000000000221e1120b10000000000000001514f0000000000000000000017130000002410000000221801f05f000000e030200c0140801d0101b07000000000000b0a100000000001a100000001e07024020000000000014000000001705000000000001c1200f0a1180d0000002109000000000002311000000140f4241c0130120d060000000000000000210a009050000000000019030000001b170000001f1e0000001a1500c020242101f1d011090230a3190e000000000000000000000120500000000000000000000006000000001908000000240a02000000000000001513000000160701e11000000230c0000001d0500000000000000001b0300f0e41a030240b016060000000000000000180800000000000000002001015120000001f1101c05100000230d00000000000241e00000000000170e0000001c0b300000130d0000000000000000000000800018060000002205015020201101b1a0251b00c010000001d0300000000000000000000000000170b1221210000021070000001e0e01410019050000000908000000250700000000000000002221000000000001f13100000140c0100f01d0900b0200000017010000001a05000000220f0201b025190000000 <<< 4096) +
    (0x130e02501000000150601912120040000000000023000170201e0b2000001b0f000000000000000000000000000c080000001d10025240000000e0400000000000000001815000000000001a01000000231c10b060170d010030000001f090000002413000000120411f1c1000000d0200000000000000000000000000100901b15000000180e00000007000230b12420000000171600500000000000000907000000100c0000001d1a0000000000000000000001e160210f0000002415022030190a11312013020100500f080000000000000000211600000000000000001f190221b0000000a012240c0000001d14000000000002016000000110501e1910000000000221a0000000e0800a002000001c14000000240d0000000000000000120200706000000221301c030180510d010170a5141102007000000000000000000000241b0000000000000000000001e0f00000000000140a100000230600c0501f1a01d0f00000000000000001811024170000000000020020000001209000000010000000000000130b5000000e000050300000000000231e0000002409000000000001b0c011060211d0000001817000000000000000000000000001a090000000b05100000211502401000000070201c190231611f0d0120e00000000000111001f07021080000001c13300000190d0000001605124 <<< 8192) +
    (0x1a1200000000000000001e01000000000000e060000001d0c000000201801708023150110b000000000002505000000181000000000000000002003000000000000c040000001d0e0000001e1a0150a1251701309000000000002307000000000000000000000121100000000000070401b1800a0900000000000201f0020100000025220000000f0c0161501d1c000000000001e090000000a0600f040000001103000000221c01a000160d0000000000018140251300000000000212001c0a100000120d00801022041160e000000000000000014020000002111000000000000000019060251e000000000002317000000000000b04221140000001f0c0000001d1911a0800703000000000 <<< 12288))

theorem rotations37 : Rotations 37 moves37 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend37 : descendTest 37 table37 38 moves37 axes37 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single37 : resolves 37 := by
  exact settle rotations37 (by decide) descend37
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 47. -/

private def axes47 : List V :=
  [ ⟨1,-7,-2⟩, ⟨1,-7,2⟩, ⟨1,3,-3⟩, ⟨1,3,3⟩, ⟨2,1,-1⟩,
    ⟨2,1,1⟩, ⟨2,3,0⟩, ⟨4,-3,0⟩, ⟨4,-1,-1⟩, ⟨4,-1,1⟩,
    ⟨7,-9,0⟩, ⟨8,-2,-1⟩, ⟨8,-2,1⟩, ⟨19,2,-2⟩, ⟨19,2,2⟩,
    ⟨20,10,-1⟩, ⟨20,10,1⟩, ⟨23,-6,0⟩, ⟨28,-6,-3⟩, ⟨28,-6,3⟩ ]

private def moves47 : List Move :=
  [ ⟨⟨1,-17,21⟩,⟨9,-106,236⟩,⟨-7,25,88⟩,⟨-5,-9,-11⟩⟩,
    ⟨⟨1,-17,-21⟩,⟨9,-106,-236⟩,⟨-7,25,-88⟩,⟨-5,-9,11⟩⟩,
    ⟨⟨1,18,21⟩,⟨9,115,236⟩,⟨-7,-32,88⟩,⟨-5,4,-11⟩⟩,
    ⟨⟨1,18,-21⟩,⟨9,115,-236⟩,⟨-7,-32,-88⟩,⟨-5,4,11⟩⟩,
    ⟨⟨1,2,10⟩,⟨15,-64,-320⟩,⟨-6,35,-60⟩,⟨-5,-10,-3⟩⟩,
    ⟨⟨1,2,-10⟩,⟨15,-64,320⟩,⟨-6,35,60⟩,⟨-5,-10,3⟩⟩,
    ⟨⟨1,-1,10⟩,⟨-9,-38,380⟩,⟨-6,-41,-60⟩,⟨-5,5,-3⟩⟩,
    ⟨⟨1,-1,-10⟩,⟨-9,-38,-380⟩,⟨-6,-41,60⟩,⟨-5,5,3⟩⟩,
    ⟨⟨1,20,-15⟩,⟨-13,-72,336⟩,⟨-5,41,28⟩,⟨-5,-6,-19⟩⟩,
    ⟨⟨1,20,15⟩,⟨-13,-72,-336⟩,⟨-5,41,-28⟩,⟨-5,-6,19⟩⟩,
    ⟨⟨1,-19,-15⟩,⟨-13,59,336⟩,⟨-5,-46,28⟩,⟨-5,1,-19⟩⟩,
    ⟨⟨1,-19,15⟩,⟨-13,59,-336⟩,⟨-5,-46,-28⟩,⟨-5,1,19⟩⟩,
    ⟨⟨1,-18,23⟩,⟨-18,89,244⟩,⟨-3,-40,72⟩,⟨-5,-4,-21⟩⟩,
    ⟨⟨1,-18,-23⟩,⟨-18,89,-244⟩,⟨-3,-40,-72⟩,⟨-5,-4,21⟩⟩,
    ⟨⟨1,19,23⟩,⟨21,70,-316⟩,⟨-3,37,72⟩,⟨-5,-1,-21⟩⟩,
    ⟨⟨1,19,-23⟩,⟨21,70,316⟩,⟨-3,37,-72⟩,⟨-5,-1,21⟩⟩,
    ⟨⟨1,15,-9⟩,⟨11,-70,324⟩,⟨-11,23,52⟩,⟨-4,-13,-11⟩⟩,
    ⟨⟨1,15,9⟩,⟨11,-70,-324⟩,⟨-11,23,-52⟩,⟨-4,-13,11⟩⟩,
    ⟨⟨1,-14,-9⟩,⟨11,81,324⟩,⟨-11,-34,52⟩,⟨-4,9,-11⟩⟩,
    ⟨⟨1,-14,9⟩,⟨11,81,-324⟩,⟨-11,-34,-52⟩,⟨-4,9,11⟩⟩,
    ⟨⟨1,-9,17⟩,⟨-15,-53,356⟩,⟨-9,34,-12⟩,⟨-4,-11,-21⟩⟩,
    ⟨⟨1,-9,-17⟩,⟨-15,-53,-356⟩,⟨-9,34,12⟩,⟨-4,-11,21⟩⟩,
    ⟨⟨1,10,17⟩,⟨-15,38,356⟩,⟨-9,-43,-12⟩,⟨-4,7,-21⟩⟩,
    ⟨⟨1,10,-17⟩,⟨-15,38,-356⟩,⟨-9,-43,12⟩,⟨-4,7,21⟩⟩,
    ⟨⟨1,-22,-4⟩,⟨27,64,-296⟩,⟨-8,35,32⟩,⟨-4,-6,-31⟩⟩,
    ⟨⟨1,-22,4⟩,⟨27,64,296⟩,⟨-8,35,-32⟩,⟨-4,-6,31⟩⟩,
    ⟨⟨1,23,-4⟩,⟨-19,80,264⟩,⟨-8,-43,32⟩,⟨-4,2,-31⟩⟩,
    ⟨⟨1,23,4⟩,⟨-19,80,-264⟩,⟨-8,-43,-32⟩,⟨-4,2,31⟩⟩,
    ⟨⟨1,3,16⟩,⟨32,-45,-240⟩,⟨-5,32,-80⟩,⟨-4,-12,-17⟩⟩,
    ⟨⟨1,3,-16⟩,⟨32,-45,240⟩,⟨-5,32,80⟩,⟨-4,-12,17⟩⟩,
    ⟨⟨1,-2,16⟩,⟨-27,-40,320⟩,⟨-5,-37,-80⟩,⟨-4,8,-17⟩⟩,
    ⟨⟨1,-2,-16⟩,⟨-27,-40,-320⟩,⟨-5,-37,80⟩,⟨-4,8,17⟩⟩,
    ⟨⟨1,-23,20⟩,⟨33,40,-280⟩,⟨0,-47,0⟩,⟨-4,-2,-33⟩⟩,
    ⟨⟨1,-23,-20⟩,⟨33,40,280⟩,⟨0,-47,0⟩,⟨-4,-2,33⟩⟩,
    ⟨⟨1,5,-12⟩,⟨34,-65,156⟩,⟨-9,2,108⟩,⟨-3,-15,-11⟩⟩,
    ⟨⟨1,5,12⟩,⟨34,-65,-156⟩,⟨-9,2,-108⟩,⟨-3,-15,11⟩⟩,
    ⟨⟨1,-4,-12⟩,⟨-25,-88,-264⟩,⟨-9,-11,108⟩,⟨-3,12,-11⟩⟩,
    ⟨⟨1,-4,12⟩,⟨-25,-88,264⟩,⟨-9,-11,-108⟩,⟨-3,12,11⟩⟩,
    ⟨⟨1,6,-8⟩,⟨35,-72,96⟩,⟨-11,-19,88⟩,⟨-2,-12,-31⟩⟩,
    ⟨⟨1,6,8⟩,⟨35,-72,-96⟩,⟨-11,-19,-88⟩,⟨-2,-12,31⟩⟩,
    ⟨⟨1,-5,-8⟩,⟨35,107,96⟩,⟨-11,8,88⟩,⟨-2,10,-31⟩⟩,
    ⟨⟨1,-5,8⟩,⟨35,107,-96⟩,⟨-11,8,-88⟩,⟨-2,10,31⟩⟩,
    ⟨⟨1,-16,-14⟩,⟨-33,58,-196⟩,⟨-8,-13,112⟩,⟨-2,-15,-19⟩⟩,
    ⟨⟨1,-16,14⟩,⟨-33,58,196⟩,⟨-8,-13,-112⟩,⟨-2,-15,19⟩⟩,
    ⟨⟨1,17,-14⟩,⟨41,86,84⟩,⟨-8,5,112⟩,⟨-2,13,-19⟩⟩,
    ⟨⟨1,17,14⟩,⟨41,86,-84⟩,⟨-8,5,-112⟩,⟨-2,13,19⟩⟩,
    ⟨⟨1,-11,0⟩,⟨23,-112,0⟩,⟨-15,-23,0⟩,⟨0,0,-47⟩⟩,
    ⟨⟨1,12,0⟩,⟨-8,-143,0⟩,⟨-15,8,0⟩,⟨0,0,-47⟩⟩ ]

private def table47 : ℕ := (
    (0x62111a0200000000000000002d01000000000000d070100401f1712a28000000261402c04000000000001d0102b1701a101291300d030250f00000000000000000a06000000201f600000000000000000000221900000000000090811a07000000190c0000002115000000230901100000000281f02716100000000002a1d0000000000000000050200f0a02c130000000000000000000000000000000000001f03000000241b20000000000000002d150080410000000000220c02b076181200000000000000000e0002917027111201d00b0a00000000000201e0291202a1720000000000000002c05000000250e01b1010000023190261501c01000000000000b0600000000000000000d02000000000000e02011091260141806000000221c0000001e1300000000000160d000000280b0000000000000000211b000000150402d24f00000000002b2a00d040000002d1d0000002b2400000000000270f10b00020070000000000000000000001e08100000291100000000000170302313000000181401b1a1282300000000000170b0000000000019020000000000000000210c0251d000000000002a1202c091100f01a14027051000001e006000000000007060000000a0801210000000000000000000000000000000006046000001a180161402d2b00301000000000002826000000242201f1d00e0c00000000000 <<< 0) +
    (0xc00000000000150700000000000000002618125120200301711000000000002a083000001a0d0000000a0500000000000230102d29000000000001f0f000000000002d220290d0000000000027130150101a160000000000000000000002104000000000000e0702b1f00000009020000001c0a0000002511519180000001a0912a0300000000000190000e05000000240c0000001f1001c150000000000028200000002c27113060000000000000000220b0000001716000000000001c0f0110601f1b0232100000025170000000000000000000002d180000000000029080150b01200000000260c0000002a041000000302000000281e00402000000000002c1202b1d00000026162000001b0700f0b000000000002209000000190d01101000000000000000020150000002524f00000201802708500000000000d010130b0241e0000000000000000000002a23000000000001d1001b050000002803000000140f000000170622d2cf00000100b00000000000000002d0c017000220202506000000000002904000000271ef000002b1400000000000211301808300000000001c1b0000000000000000000002a0a000000280700000000000200e11916014090000002c1121c0300000000000120c0000001a000231e000000000002624100000220f00000000000000001c120000002408100000180a000000000002 <<< 4096) +
    (0x26230170e1000000000004000281901c0701e0a02b0d0000001a12000000000001110f2a27f00000180e0000001605100000000001c0d0151202210000000000000000000000291a0000000806f00000000002502021010000002d0a01f1e0000001d03028060130c02d11200000200f0000001a0100000000000272410000015090000000000000000231f0000002a0b0181610000000000050400000000000221a008001250400000000000000002b190000001d1701f070000002c2100c0b0130f000000000001511000000000000000027030000000000000000000001b020000001f160000000000000000180b02a290000000000026204100502d0000000000000000001d120250830d060220e0151401e100000002c26100000230b0000002821012060000001b093240d000000000000e0410000000000000002b0301c14019011000000000000000000000c0a02a1910000000000130e0250501e07208011270201c1700000000000000001411000000221b0000000000000000000002c200000000000029280201c00000000000000000f0010000029160000002d1400000000000230c01e030000000000000000181300000000000271012a070251b109041000000000000000000001404000000100910000000000221d02c242280a000000190640f020000000000026001000001e120211a0000000000016 <<< 8192) +
    (0xd0c000000160600000000000260811d11000000000000000000000150f0000000d000000000000000000251e02a2202019100000280201a050120b00000019030210d000000000000000000000270410000000000292302b120000000000000000241d01a15000000160b000000110f0000002c0851e01000000000002513000000000000000000000000002d2802a0911a0c022010000000b05017100000000000000000271811f0e1000001506021030000001d1c02e1122e0002e1602e1a42e0202e2002e0602e0b02e08f2e0e02e2c42e1902e1f02e1302e1c02e0402e2302e2522e2642e2b02e0c02e1402e290000002b0e0000001b0b02205000000291c01f18026072000000000000000000000000024000211100000014030000002d16000000000001209000000000002d1f000000250a0271d00d0900000000000000001b0f01202000000281402017100000000000000000000000002a100000000000007010190502322000000000000000023160191001e040140c0210a0000002b01000000060301d08000000271b100000000002c0f02925000000000000000000000000000000029140070020000000000000000000000000000002a110000002d1e0240a0180511302000000000000c09000000201601b0e0261d000000000002109100000000002515000000000002c0300000000000000 <<< 12288) +
    (0x28040261e120130000002b150250700000000000000002d0d01d1b000000110b023020000000f0e02c02027230000000000000000000002a0d000000000002108105001000000000000000160e01e0b00000024150000001c06000000291901a1300000000000241150000000000290c00e062000000000000000000001c0b000000271200000000000000001a170200412c22000000090302b1ef1500000000171201c0502b2130f091000000b020000000000023070000002d1a100000280100000025180110c00000000000000001f1400000000000000002726f0b0100000000000000000000000000000002c1d000000000000000022130260f11f08119140160302a2402910000000000000d05000000210720000029240261b10000018100200a000000000001f04100000140d0060202b003000000000000000231701d090000000000000000000002d0f00000013120160811f0c0000002d0702214000000000002a1b000000270a0110301205000000000000000025210280e0000000000000000000001c180000000100015130000000000000000000000000000000190e20000000000000002001f1c0c0291b02c0a024020160400807f00000000002b273000002310000000250002b0f123050281c00000015030000000000021100000001e1810000013090000002d170260620000000000000001b0a00000 <<< 16384) +
    (0x2f2e0000000000000000222102a0502c180280802516000000110700000013000270c0000001d0f000000000001e1b0150a00000000000000000000000000000000000000000242102c0702a1a0260a02314000000130500000011020290e0000001f0d000000000001c1901708500000000000000000000000001b18000000171400e0d0282700000000000000001f1c003000000000a090252200000000000000000000000000070400000000000131002c2b0212001d050000001f1502b200000000f0852d1b2100c000000000000000000000000001612023060000000a020000002418000000000002800000000000002f0602f1202f2402f1e02f0302f2202f1102f1502f2902f1d02f1902f2c02f1b02f0102f0f02f2a02f2102f1702f0c02f0502f2602f0a02f080000000000017011000000000000000000000000018091 <<< 20480))

theorem rotations47 : Rotations 47 moves47 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend47 : descendTest 47 table47 46 moves47 axes47 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single47 : resolves 47 := by
  exact settle rotations47 (by decide) descend47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 83. -/

private def axes83 : List V :=
  [ ⟨1,-6,-3⟩, ⟨1,-6,3⟩, ⟨1,0,0⟩, ⟨1,2,-1⟩, ⟨1,2,1⟩,
    ⟨4,-10,-1⟩, ⟨4,-10,1⟩, ⟨4,-6,-3⟩, ⟨4,-6,3⟩, ⟨5,1,-1⟩,
    ⟨5,1,1⟩, ⟨7,-10,-1⟩, ⟨7,-10,1⟩, ⟨7,-3,0⟩, ⟨8,6,-3⟩,
    ⟨8,6,3⟩, ⟨11,9,0⟩, ⟨16,-10,-1⟩, ⟨16,-10,1⟩, ⟨17,-3,-3⟩,
    ⟨17,-3,3⟩, ⟨19,-7,-2⟩, ⟨19,-7,2⟩, ⟨25,-4,-2⟩, ⟨25,-4,2⟩,
    ⟨28,2,-1⟩, ⟨28,2,1⟩, ⟨29,1,-1⟩, ⟨29,1,1⟩, ⟨31,-3,0⟩,
    ⟨32,-2,-1⟩, ⟨32,-2,1⟩, ⟨32,6,-3⟩, ⟨32,6,3⟩, ⟨40,-10,-1⟩,
    ⟨40,-10,1⟩ ]

private def moves83 : List Move :=
  [ ⟨⟨1,-39,-8⟩,⟨-5,112,-624⟩,⟨-16,43,128⟩,⟨-8,-20,-19⟩⟩,
    ⟨⟨1,-39,8⟩,⟨-5,112,624⟩,⟨-16,43,-128⟩,⟨-8,-20,19⟩⟩,
    ⟨⟨1,40,-8⟩,⟨21,176,496⟩,⟨-16,-59,128⟩,⟨-8,12,-19⟩⟩,
    ⟨⟨1,40,8⟩,⟨21,176,-496⟩,⟨-16,-59,-128⟩,⟨-8,12,19⟩⟩,
    ⟨⟨1,-30,37⟩,⟨-24,-193,440⟩,⟨-13,58,100⟩,⟨-8,-9,-47⟩⟩,
    ⟨⟨1,-30,-37⟩,⟨-24,-193,-440⟩,⟨-13,58,-100⟩,⟨-8,-9,47⟩⟩,
    ⟨⟨1,31,37⟩,⟨37,-98,-540⟩,⟨-13,-71,100⟩,⟨-8,1,-47⟩⟩,
    ⟨⟨1,31,-37⟩,⟨37,-98,540⟩,⟨-13,-71,-100⟩,⟨-8,1,47⟩⟩,
    ⟨⟨1,23,14⟩,⟨-39,16,616⟩,⟨-8,65,-112⟩,⟨-8,-18,-29⟩⟩,
    ⟨⟨1,23,-14⟩,⟨-39,16,-616⟩,⟨-8,65,112⟩,⟨-8,-18,29⟩⟩,
    ⟨⟨1,-22,14⟩,⟨47,128,-504⟩,⟨-8,-73,-112⟩,⟨-8,10,-29⟩⟩,
    ⟨⟨1,-22,-14⟩,⟨47,128,504⟩,⟨-8,-73,112⟩,⟨-8,10,29⟩⟩,
    ⟨⟨1,11,-25⟩,⟨-41,130,444⟩,⟨-7,-77,92⟩,⟨-8,-5,-49⟩⟩,
    ⟨⟨1,11,25⟩,⟨-41,130,-444⟩,⟨-7,-77,-92⟩,⟨-8,-5,49⟩⟩,
    ⟨⟨1,-10,-25⟩,⟨48,101,-536⟩,⟨-7,70,92⟩,⟨-8,-3,-49⟩⟩,
    ⟨⟨1,-10,25⟩,⟨48,101,536⟩,⟨-7,70,-92⟩,⟨-8,-3,49⟩⟩,
    ⟨⟨1,26,-17⟩,⟨-22,-157,540⟩,⟨-17,56,40⟩,⟨-7,-16,-47⟩⟩,
    ⟨⟨1,26,17⟩,⟨-22,-157,-540⟩,⟨-17,56,-40⟩,⟨-7,-16,47⟩⟩,
    ⟨⟨1,-25,-17⟩,⟨39,-62,-580⟩,⟨-17,-73,40⟩,⟨-7,9,-47⟩⟩,
    ⟨⟨1,-25,17⟩,⟨39,-62,580⟩,⟨-17,-73,-40⟩,⟨-7,9,47⟩⟩,
    ⟨⟨1,14,7⟩,⟨51,50,-556⟩,⟨-13,67,-8⟩,⟨-7,-15,-49⟩⟩,
    ⟨⟨1,14,-7⟩,⟨51,50,556⟩,⟨-13,67,8⟩,⟨-7,-15,49⟩⟩,
    ⟨⟨1,-13,7⟩,⟨51,1,-556⟩,⟨-13,-80,-8⟩,⟨-7,8,-49⟩⟩,
    ⟨⟨1,-13,-7⟩,⟨51,1,556⟩,⟨-13,-80,8⟩,⟨-7,8,49⟩⟩,
    ⟨⟨1,4,-9⟩,⟨65,-72,-336⟩,⟨-9,47,-168⟩,⟨-6,-24,-29⟩⟩,
    ⟨⟨1,4,9⟩,⟨65,-72,336⟩,⟨-9,47,168⟩,⟨-6,-24,29⟩⟩,
    ⟨⟨1,-3,-9⟩,⟨65,137,-336⟩,⟨-9,-56,-168⟩,⟨-6,18,-29⟩⟩,
    ⟨⟨1,-3,9⟩,⟨65,137,336⟩,⟨-9,-56,168⟩,⟨-6,18,29⟩⟩,
    ⟨⟨1,2,24⟩,⟨67,-32,-384⟩,⟨-3,77,-72⟩,⟨-6,-12,-61⟩⟩,
    ⟨⟨1,2,-24⟩,⟨67,-32,384⟩,⟨-3,77,72⟩,⟨-6,-12,61⟩⟩,
    ⟨⟨1,-1,24⟩,⟨67,99,-384⟩,⟨-3,-80,-72⟩,⟨-6,6,-61⟩⟩,
    ⟨⟨1,-1,-24⟩,⟨67,99,384⟩,⟨-3,-80,72⟩,⟨-6,6,61⟩⟩,
    ⟨⟨1,-32,-19⟩,⟨54,-151,-196⟩,⟨-19,-56,112⟩,⟨-5,-6,-71⟩⟩,
    ⟨⟨1,-32,19⟩,⟨54,-151,196⟩,⟨-19,-56,-112⟩,⟨-5,-6,71⟩⟩,
    ⟨⟨1,33,-19⟩,⟨-35,-242,84⟩,⟨-19,37,112⟩,⟨-5,1,-71⟩⟩,
    ⟨⟨1,33,19⟩,⟨-35,-242,-84⟩,⟨-19,37,-112⟩,⟨-5,1,71⟩⟩,
    ⟨⟨1,5,-10⟩,⟨57,-130,260⟩,⟨-18,-7,180⟩,⟨-5,-25,-33⟩⟩,
    ⟨⟨1,5,10⟩,⟨57,-130,-260⟩,⟨-18,-7,-180⟩,⟨-5,-25,33⟩⟩,
    ⟨⟨1,-4,-10⟩,⟨-39,-176,-440⟩,⟨-18,-11,180⟩,⟨-5,20,-33⟩⟩,
    ⟨⟨1,-4,10⟩,⟨-39,-176,440⟩,⟨-18,-11,-180⟩,⟨-5,20,33⟩⟩,
    ⟨⟨1,-29,-40⟩,⟨67,-117,-24⟩,⟨-13,-38,188⟩,⟨-5,-21,-49⟩⟩,
    ⟨⟨1,-29,40⟩,⟨67,-117,24⟩,⟨-13,-38,-188⟩,⟨-5,-21,49⟩⟩,
    ⟨⟨1,30,-40⟩,⟨67,184,-24⟩,⟨-13,25,188⟩,⟨-5,16,-49⟩⟩,
    ⟨⟨1,30,40⟩,⟨67,184,24⟩,⟨-13,25,-188⟩,⟨-5,16,49⟩⟩,
    ⟨⟨1,25,-5⟩,⟨-15,206,-340⟩,⟨-24,-19,120⟩,⟨-4,-17,-63⟩⟩,
    ⟨⟨1,25,5⟩,⟨-15,206,340⟩,⟨-24,-19,-120⟩,⟨-4,-17,63⟩⟩,
    ⟨⟨1,-24,-5⟩,⟨39,226,220⟩,⟨-24,-5,120⟩,⟨-4,13,-63⟩⟩,
    ⟨⟨1,-24,5⟩,⟨39,226,-220⟩,⟨-24,-5,-120⟩,⟨-4,13,63⟩⟩,
    ⟨⟨1,7,-16⟩,⟨72,-77,176⟩,⟨-13,-8,208⟩,⟨-4,-28,-19⟩⟩,
    ⟨⟨1,7,16⟩,⟨72,-77,-176⟩,⟨-13,-8,-208⟩,⟨-4,-28,19⟩⟩,
    ⟨⟨1,-6,-16⟩,⟨-59,-144,-384⟩,⟨-13,-5,208⟩,⟨-4,24,-19⟩⟩,
    ⟨⟨1,-6,16⟩,⟨-59,-144,384⟩,⟨-13,-5,-208⟩,⟨-4,24,19⟩⟩,
    ⟨⟨1,-37,36⟩,⟨-72,91,64⟩,⟨-5,-64,152⟩,⟨-4,-18,-61⟩⟩,
    ⟨⟨1,-37,-36⟩,⟨-72,91,-64⟩,⟨-5,-64,-152⟩,⟨-4,-18,61⟩⟩,
    ⟨⟨1,38,36⟩,⟨77,104,-216⟩,⟨-5,59,152⟩,⟨-4,14,-61⟩⟩,
    ⟨⟨1,38,-36⟩,⟨77,104,216⟩,⟨-5,59,-152⟩,⟨-4,14,61⟩⟩,
    ⟨⟨1,8,-12⟩,⟨73,-80,120⟩,⟨-15,-37,180⟩,⟨-3,-24,-47⟩⟩,
    ⟨⟨1,8,12⟩,⟨73,-80,-120⟩,⟨-15,-37,-180⟩,⟨-3,-24,47⟩⟩,
    ⟨⟨1,-7,-12⟩,⟨73,153,120⟩,⟨-15,22,180⟩,⟨-3,21,-47⟩⟩,
    ⟨⟨1,-7,12⟩,⟨73,153,-120⟩,⟨-15,22,-180⟩,⟨-3,21,47⟩⟩,
    ⟨⟨1,1,-29⟩,⟨-70,-153,204⟩,⟨-9,74,12⟩,⟨-3,-3,-79⟩⟩,
    ⟨⟨1,1,29⟩,⟨-70,-153,-204⟩,⟨-9,74,-12⟩,⟨-3,-3,79⟩⟩,
    ⟨⟨1,0,-29⟩,⟨79,0,-216⟩,⟨-9,-83,12⟩,⟨-3,0,-79⟩⟩,
    ⟨⟨1,0,29⟩,⟨79,0,216⟩,⟨-9,-83,-12⟩,⟨-3,0,79⟩⟩,
    ⟨⟨1,-34,-6⟩,⟨-33,-206,364⟩,⟨-23,35,-28⟩,⟨-2,-15,-71⟩⟩,
    ⟨⟨1,-34,6⟩,⟨-33,-206,-364⟩,⟨-23,35,28⟩,⟨-2,-15,71⟩⟩,
    ⟨⟨1,35,-6⟩,⟨56,-115,-336⟩,⟨-23,-58,-28⟩,⟨-2,13,-71⟩⟩,
    ⟨⟨1,35,6⟩,⟨56,-115,336⟩,⟨-23,-58,28⟩,⟨-2,13,71⟩⟩,
    ⟨⟨1,10,-11⟩,⟨-69,-109,344⟩,⟨-11,56,-128⟩,⟨-2,-20,-61⟩⟩,
    ⟨⟨1,10,11⟩,⟨-69,-109,-344⟩,⟨-11,56,128⟩,⟨-2,-20,61⟩⟩,
    ⟨⟨1,-9,-11⟩,⟨-69,40,344⟩,⟨-11,-67,-128⟩,⟨-2,18,-61⟩⟩,
    ⟨⟨1,-9,11⟩,⟨-69,40,-344⟩,⟨-11,-67,128⟩,⟨-2,18,61⟩⟩,
    ⟨⟨1,24,-34⟩,⟨-51,104,-424⟩,⟨-19,-41,148⟩,⟨-1,-24,-49⟩⟩,
    ⟨⟨1,24,34⟩,⟨-51,104,424⟩,⟨-19,-41,-148⟩,⟨-1,-24,49⟩⟩,
    ⟨⟨1,-23,-34⟩,⟨70,133,276⟩,⟨-19,22,148⟩,⟨-1,23,-49⟩⟩,
    ⟨⟨1,-23,34⟩,⟨70,133,-276⟩,⟨-19,22,-148⟩,⟨-1,23,49⟩⟩,
    ⟨⟨1,9,-4⟩,⟨74,-81,36⟩,⟨-17,-70,68⟩,⟨-1,-9,-79⟩⟩,
    ⟨⟨1,9,4⟩,⟨74,-81,-36⟩,⟨-17,-70,-68⟩,⟨-1,-9,79⟩⟩,
    ⟨⟨1,-8,-4⟩,⟨-57,-208,-104⟩,⟨-17,53,68⟩,⟨-1,8,-79⟩⟩,
    ⟨⟨1,-8,4⟩,⟨-57,-208,104⟩,⟨-17,53,-68⟩,⟨-1,8,79⟩⟩,
    ⟨⟨0,1,18⟩,⟨-83,-2,-36⟩,⟨0,-79,72⟩,⟨0,-9,-79⟩⟩,
    ⟨⟨0,1,-18⟩,⟨-83,-2,36⟩,⟨0,-79,-72⟩,⟨0,-9,79⟩⟩,
    ⟨⟨1,-15,0⟩,⟨-31,216,0⟩,⟨-24,-55,0⟩,⟨0,0,-83⟩⟩,
    ⟨⟨1,16,0⟩,⟨55,216,0⟩,⟨-24,31,0⟩,⟨0,0,-83⟩⟩ ]

private def table83 : ℕ := (
    (0x190c14529000000000001f1604c2a000000000004624000000370e0490a03b08000000000003f151402f0433903d3300000000000000004e2df00000340304b1c0500131a0503022000000000000000000000000000000000000160f000000000000000000000361a00000000000442b00000000000000004805000000330013a270470b0000000000000000000003f3502e1332d1511c193070304e254512210000000000000004311038310000004c1e0000002109000000413c04b2800000000000000000000000000281f051331382000000000000090403417000000000000000000000000002f240413101c0f03c2d000000220303f0111b0d0000004e4404d150000003606100000000000000000000270a03b100000004a460000000000000000431204918f000003a3103d0b04d07000000460c04032100000000000000000000491c000000000002d220000001003000000000005012017080000003f3924e181000000000025000000004a150000002e0400000000000291a0372602a0f04221000000000000000000000443401f1e00000000000131101e1c01a1800000022200000002f2d300000030103735000000000002a280323002624300000000004a4804e4c03f3d00000000000000000000047450424000000017150000000e0c007050000003a3800b09000000000000000000000000005150f <<< 0) +
    (0x1507000000231e00000000000421d0000000e010000004d1203f0a13b1700000000000000000000004020382a22c25000000000000000000000000000000000000300c04e0923621000000353404a130380e04c2000000000000000000000000000422a00000035090443a0240b02715100000000000000040192320d100000231b03f37100000501d11f1100000000000473d04800031290000000000017020000002c050000004e2f40000000000000000000007061423600000000000000000000000000000004b0102e0c000000000002b061000003105000000150f000000280800000000000341e03f1310000000000494644c39000000442303225100000271d00000000000000004e1a03c190510a23b02000000402c216100000000000000000300a03b2000000000000471a043040000000000000000000000000051240000004b3c0000001f150290700000000000413f1361000000000000000000000000000000002f18138160352b04e0f0000004d230260c0000001d090322df450001203000000403500000000000380023d1000000000000000000000050090000004d180000000000000000432e000000000003026015121160d03f1b0000004b450000000000000000251e028040000004e3a02a0b1000002d0e033061480310000047210371c100000000002322100000261310000000000200600 <<< 4096) +
    (0x1c1b000000280e03f2220000000000000002e0a0433b01607000000000004c3505141000000000004f4b000000000002b1e000000000003013033321341f00000000000150e00000000000000003a020510b2412c03d190271c02f0c000000442202908000000161100000000000000003f1220000000000000002a0623104000000000004d3900000033251000000000043360000004f1a00000049470000004a01021200201200000000000000001c0742a1504d00022160491a000000312400000040020460f0502c00000000000000000000000000000003f3350000000000000000000038378000002719200000443d0342804a2e000000000001105000000000004f1f00c090420a03b3a039222000001d1700000037290302f01e0a03b1500000000000000003309200000000002b050000004c0d047020000002c1b035130483f40000000000000000000000000000000000010010250f000000423c0000004007000000451805026000000000004f210000000000033200000000000000000000002304000000000001d150340c0241003c1700000000000000004a080360011806200000452603f3005102000000422c000000413a0390b3000000000000000491f00000000000462b01a0e00000000000000004c2e04e2901312050181492e000000462604541000000281103d1a04a3200000000 <<< 8192) +
    (0x3f1f00e030000004f401000003c23000000000001d0a4483b00000000000392f028250000000000000000201a031060000000000000000322904b2103a1900b040420e03c1403624000000270601a110342e00000000000000002d17000000440300000000000000004c3f049380311e000000000004f010000000000000000000000000000000462300000000000411d00000000000130d0512b109080000000000046430000003914000000000004831000000000004b2d0320f00d0303d090411f00000000000511b00000000000070013f1952a1200000000000170402f273000004f11000000000000000000000442500000000000000003a2904d0b0201c0352300000000000211202a1400000000000502d000000400313024035280430a00000000000000000c0804d01000000000004b2e000000000003f321000000000000000000000000000000470f0000004f1e0393711c061453d0000002217010050481a0000002619100000000002d1400000006030000000000000000000004c1f000000371a000000000000000000000000004905000000452b0431002f130000003f3403a260460b0383001c1814b2900000050221403c000000320014f25000000000000000000000160e00000000000200900d0c2211004515039020000002c010260400000047182000003c24000000000003609000000480d0000 <<< 12288) +
    (0x474300000000000000004d0a03b2900d020493104b2c0170503d080000003736f3b0b0221d10000018110000000000049070270e0390d200000504d0000002801000000000001b0904f1411305000000403704431000000463403c2b000000000000000000000000000000000000000000000000000321602e1f0252004a43000000000002d021000000000000000362f03c04031210242300000000000471d01e0f000000000004c08000000191430000000000000004f0c000000000003f110000004829027160000000000000000000004a350000000000000000503a00b002392d04407042030331312a1a000000414000000034010000000000000000000000000000000000000000000000301a02314000000160a03b1d03d0600000000000412a04f3804a3f000000281203604000000510f000000331f049420452d0000001903200000000004c25000000200d000000471102f08027260482b00000040120512102e1600000039240000000000000000140d000000462904a07045090000001e1b0000003a330230b100000423f04f1d0000004d2602d100000003003000000000000000000000341800000000000000003d3700501000000000000000000000000004d4400000000000000004a170000002610033141000000000000000000004208037183000000c0500000047131503502d2b <<< 16384) +
    (0x312000000000000000000a002503b025230471c000000000001600042240100a03b1204b2704f2b04121000000480e018083461f00000000000000003302100000312c0000000000000000513f10c071442f0000000000028140000000000000000000000000000000341c00000000000362220000000000390504c3c01b1a000000503100000000000000004333000000190f04f170000000000000000000004b1a040110000003813000000350504d4703c0203f2e12c2700000037140000002b1c300000000003a2200b06100000000001e0d020010000000000000000250804844000000000003c06000000370404c240321f000000210d00000000000000004f390000003400049430301b0000002f09700000170a03b1c0000004b3f02214000000500f01902100000452c00000000000000000000046110000000000000000402a028130000000000000000000000000046280000000000000000000000000000000000000000000000450804f1c0000003a320220b2482a000000000003d360140c0433f0000000401041121000004c260000002e1704b07030020000002c100000000000051200000003925000000351801e1a00f0e00000000000411e02b12044240211c00000000000352202f2600000000000511a0000004f1000000000000000003814000000000003f1810000006001320e000000 <<< 20480) +
    (0x2e141381b04b3a00b0a2462e000000000004e2730000000000000002d0a04c3b0360302a100230e0381e000000311d01a00000000321840000000000000003f040000000000000000483d0441200000000000500d2000002017000000000004a41000000140820000035070000004328025240241914e3002d0d00000028030120f00000035110000002b2100000000000411b000000390610000000000000002309000000270103f1d10000000000000003a1f04a0b0493240000000000514704c36000000000004214000000000003c2f0000000000045050171604f02000000482c500000000000000000000512e00000040081000000000000000000000000013070000003c3004a1901e05000000463f10f0a03b340450c02311042000000004d1d0372b200000291602014000000000000000000000322710000000000251b03938f00000240404f3d000000000004d02000000372c045210470104a3a0000000000000000381a0502800000000000421f000000000003f16000000000000000000000000000000035260000002f140400d048230302a000000331d1191310806000000100f0000000000000000000004a340000004f0d000000000004406000000000004202026160392c02a1b0362e000000000004c0900000000000492903f1003d0400000000000331261e0e0000001814100000000000 <<< 24576) +
    (0x43050270c05125000000000000000000000000004b3d000000471b0310a03b2104e0e00000000000000003710039160000001c090403f2000004d2202e1830000000000352a029060440000000000000332d10000013031000001e15000000000000000000000494804d1101f07000000340f03630000000180112a0804316000000000004e492000002f1c000000000004b220000002827000000500403f3a0330b2000000000000000000002d1213d0c02003000000000000000000000000000000000000453801b1504124000000474600000025170000000000000000000001c12000000000004e2204638021190332b2000000000000000431a0412904811000000300f0453f04c2d0000004b03000000360a13b0d00000000000000002e07000000000003c34027080000000000000000511f015000050401d0d100000332230000040000451e03a2f04e0b00000000000000001b17000000000003c1300000051392352d00000009030470503f061000000000000000000000000000000000002819026200000004b2b0000004937000000301104d0f00000000000241410000025040000000000000000492304e3d050290321df08070000004421000000372d0342604d0300000000000000000000000000000003f17000000000000000000000400c000000100e000000312a046010431f000000000001813200 <<< 28672) +
    (0x4108000000000003c3100000000000000001306000000291700e0a03b35000000000000000000000473ff1f0504e02123100492c0201504c1d00000000000000004a180440c000000512f000000241b000000362b6420100000000000000000f0500000000000482500000038100300000000000000322e9513d000000000003421000000402703a0701a0b000000000004e3f2371e04a0d02a1700000000000000001502200000462c0422304d28013082451d000000000000000000000000000000000000473700000000000290c02a191000000000000000000004d1b000000501100000000000000004a1f00000000000450f04e040393213f09600000423000000000000000002f2001201000000150a03d3b00000027021481702c06000000352404023000000000001d1c10000000000453a0250b00000000000350804a12000000000000000000000000004c21000000422b0000004e2e04900000000000003f36f411910000000000000000000000000000001e110320c1473c02615000000501c1380f000000221b016020302902c040000004b41000000000000000000000000000000042280381f00000000000483c00000044130000004e260000001a0100000000000462ff3f050000000000034070510d200000311c02016000000220e0000000000000000150802b1004c3a02d0b0000003703032191000 <<< 32768) +
    (0x2f2204b3600000000000000000000050150210e0000000d0a23b1a03f2b40000000000000003c010000000000000000000000000010080474104e32100000441600000000000180400000000000000001c0e0000000000022020000003c2c0000001b0c000000000004130043130000003a100270b00000000000000004c1504b460481823f0010000009050392003416000000000000000000000000004e45000000360742e24500000291f0000000000050331000002b2af0000000000180502f2301108000000251d0000001e020000002c2804740200000000003d01045160210f0000000000043060511503f2a100000000000000000000353004b370000004e33f000003827049130000000c0a33b1b000000000000000000000000004d4c0440a03b2a050490000003834037160000000000000000000002307100000000001d020000002c19300000000004d040331a0000003f0d115110000000000029200000004e430000001f120000000000008000400f03d2604b24000000000000000000000463102f2e00000000000000002e0104c170250c000000000001b120463310000000000000000000000000211e044360262302b020000002c1d03f280390900000031150504e00000048410000000000000000000003a0e0190b300000433400000000000000004a0401107000000322610000000000000000000 <<< 36864) +
    (0x13713304000000000000e070000003f20000000400a03b2d01e09000000000004a390000000000024120000000000000000000004d42023191441004f4603d1d00000000000000000e0800000000000000003633250170461513a250120b000000271f04d30000000000000000000000000002d2104a1003f0313c290000002f2b000000000003818245420000000000000000000001b060000001c0014834041040220c100000000004f4e038012000003c1003206200000000000000000000000004c18015130000004a450000002d0f04135049030170d00000000000422e03f1a0472000000028050000000000000000361c3302705008000000241e000000000000000000000000002a0a34e3b00000000000000000000000000440504a0a03b1f0401b0000002519f2d0c0000002903042150483210000034110000003d2f02a21000000000003f1c7000000000022090000003907500000000005146000000130f04c370000000000000000260104e3100000000000000000000000000472b0000004b080422d00000051030000000000000000370010000000000000001c1500000000000220400000044260000003f31000000322000000000000190614d2e0403a0380b2000000000000000241101b0e04e280350c03d17000000491e000000000002c2901e0303826043070000003531000000251c00000049121 <<< 40960) +
    (0x3f0e0482103d380000000000000000280a0463b04f135191701b020000002c1f00000050071000002e1100000000000360d145440532f1531425347253391530e0533a0530b1532b2532905323153271531e0531d1530d153430530405330053061534035320053377533f2534b0531a0515315345053322531005308f5324153493534f15312153011531825335053022534c0532c2533c0531700000049151513610000000000351b0000000000000000000004510000000251210f0700c00200000000002318200000000003c1d0000003f2104d4300000000000000001f0902b27000000000004b39000000301604f476000000000032040000002f2803a2d0400b0030204c3d01908228150000000000000000442e000000110a03b1300000000000000000000000000000000000000000461e00000041200503f116010362310000038050341d00000000000480f043240000000000000000312d04f2a033031000004b260000000c061000000000040390000000000015050000000000000000000000000025060000004716000000000002a0d10000000000000001f1903d2103f261441a04c4903a000350b03311000000000002d080231302f03000000291d000000000004a0e04f37051430000000000000000000000000031160000002b260341b048150000000000000000000000c012000002e280000005 <<< 45056) +
    (0xa02408134050000002a1c1411100a06f3b220423300000000000000000000048450000000000029280000003a0601b0b000000000004c2800e05000000412712a160000001402000000472c64925f00000000004a0c00000030010000004f3f1451c0332e13521042220503d00000013090000000000000000000000000039100361e00000000000000000000000000191811709000000000000000000000000004534000000000004a1402b0f00000000000403322f040481c010020422002c22000000000003f381000004f182000003727000000240004c07000000291b0000000000051120000003a3003c0b000000460d0000000000000000000004a1100000037331000003918100000461401c0114442051170220d1120a03b25000000000003c280000000000000000000003f021000002c2101a06000000000000f08000000000002e2b04d3100000000000000004004000000493400000000000261f00000000000421c0000003d1b0221e0140704b320492f24d130000000000000000501910000000000310c0000000000036200291103a1703f0b400000472630000044410050204f0902c243000000000000000392a100000000000000000000000000e00000000000000000030080000002300141140000001d0504326000000000000000000000000002a250000004c4b0000003432000000000000000000 <<< 49152) +
    (0x4c04000000450a03b2b0000003934000000000000000000000480a03b0900000000000510132713000000360e03d320000004f2d00000035030200700000000000433800000045280000003f141302301f170472454b1d04d2a0000001b0500000000000000000000000000190d1412f10000000000000000000000000111000000000000000004d45000000000002d2a00d0500f030392e00000000000000004f410000000000029250503400000032141000003f1e000000271000000043080211a046130000003d23036181483a01d0b14b1700000000000000000000030060000000000001003000002d1b000000470310000010000000000000040060000000000000000441802b040000004f2001f0a03b140000004c0c000000493f1000000000000000240f00000000000312f032091372800000000000433c035120000003923100000000001d160502704b4a0000000902200000352c00000029190000000000048370000000000000000311103c12000000251403a2e04f0b00000051382000003f072000000000000000262100000000000441e01b1604001000000000004a2b047040000001c0d10000000000322214d0e0434200000000000000005030000000000003d020391302c2631f0d0000000000000000361400000000000200004d460000004f160000003f2ff00000190e0000004a1 <<< 53248) +
    (0x16120000001e0100a0203b3702d2c0521e0524f352350520d252273520a2523b0523c052003521c1520e0522f35222152392524a05212f5245052482523715225452401523f25242052082524c0523005216052192521a052210520715214152040522805211052473522d35152352031522b15233200000451a000000291c04f36000000221304a0f000000000000000000000000003d20000000514200000046160000000000000000000003f271240602a0c10000000000000003a010340b014050331002d091000002e031000004d490000001f18000000000004139031300000004b230000002a0902f1d04f490421601e070500500000000000000004d10000000000004438000000000004125118001330a13f3b000000350f000000363102d1301b140210300000000000000003d0d00000000000000000000000000292700000000000000000000043180000004017000000110d0000004f340282304b3104c330391d13a040200b000000000002b011000000000000000000003f2d10000024031480810000000000261a000000000003c1f05044000000000000000037120000004607000000000002e0f000000331b000000000000000000000000004630000000000004f4303c2600000000000371701e120230622d1924b2501d03000000000003f0c1000001411000000400e0000002921051490000000900 <<< 57344) +
    (0x271a0000000000000000411704d3304e340200a03b040000002e0e050450000000000000000000000000024020431903f2c52b001000003c1e00000000000110c04b300000000000000000000004809000000292304606036120381df000000000015140000000000044320000003c0f0460914e0600000000000000000000038280000001f010000004c40017120000000000049272000003f251000003a3700b0202f1b00000000000430d000000000002104000000000000000000000504b01c10031190341402a2210000000000370d100000000004e130000000000000000000000000048200000003532000000000003d3900000000000000002e1002a2403f0f03108051071290a0473b01817000000000001a0201c0502c1e00000022001000000000043270401414c4a0000000000000000512a11a1004e010000000000000000311f0000003a1800b0500000000000000000000000000000000000000000342f000000362504d3f032280411c000000130c0462200000000000260604a210000000000000000440203d1402c17000000420f00000048380000004e0704c41000000000004709000000000000000000000301900000020040492603829000000000001c11000000000002b222000003f241504a00000000000000002e1b03c0e00000000000420d00000045320351400000000000 <<< 61440) +
    (0x2b03000000380900000000000453604a05000000190a13b0e0000000000000000514e042340110603f290000001b130250d0463240000000000000000000000000301500000049414211f0000002e00000000000004d170000003d3c0030002f2c00f0c04a4900000047440000002320000000070401e1d042410000000000000000000004e4d027240000003a3900b0803f3c00000000000000002b28000000000000000000000000001a19036350161500000032310000000000012110000000000000000000003c35000000421a04b020000004c2c0000000000000000402900000000000000004e23000000000001d12000000310f000000443f00000025160000000000048100501f0370a33b0c000000000000000021180270911501047380332a1000002f070000000000000000000000000031130433a02e0b037090000002010038020000002c0004e4b0160600000046183000002a1e03d24000000000003f23100000000001d1b000000490d000000000004c340000002605051400000000000000000280f04415000000000000000000000280c0000002b19f481600000000000000000000000000511104e05000000433000000026020473602c0703933200000000004b1f03f08135250000001301000000000000000041230450e04d1a0000002f21000000000000000000000000003d3a0150b0000000 <<< 65536) +
    (0x535212521000000000002f1f00000029010000003a0b000000000004734048070000001b080390c2000000000000000504c040360130403d2b00000019110270f044300000000000000000000000000032170000004b430231d3000002c02000000000004f150000003f3e12723000000000002d1d000 <<< 69632))

theorem rotations83 : Rotations 83 moves83 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend83 : descendTest 83 table83 82 moves83 axes83 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single83 : resolves 83 := by
  exact settle rotations83 (by decide) descend83
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 101. -/

private def axes101 : List V :=
  [ ⟨2,3,0⟩, ⟨4,-1,-1⟩, ⟨4,-1,1⟩, ⟨4,2,-1⟩, ⟨4,2,1⟩,
    ⟨8,-2,-1⟩, ⟨8,-2,1⟩, ⟨14,-63,-9⟩, ⟨14,-63,9⟩, ⟨14,7,-1⟩,
    ⟨14,7,1⟩, ⟨16,-67,-4⟩, ⟨16,-67,4⟩, ⟨16,3,-24⟩, ⟨16,3,24⟩,
    ⟨20,-285,-54⟩, ⟨20,-285,54⟩, ⟨20,-5,-2⟩, ⟨20,-5,2⟩, ⟨20,10,-1⟩,
    ⟨20,10,1⟩, ⟨28,-6,-3⟩, ⟨28,-6,3⟩, ⟨34,-33,-21⟩, ⟨34,-33,21⟩,
    ⟨40,-45,-18⟩, ⟨40,-45,18⟩, ⟨44,27,0⟩, ⟨44,31,-25⟩, ⟨44,31,25⟩,
    ⟨46,23,-5⟩, ⟨46,23,5⟩, ⟨50,-65,-7⟩, ⟨50,-65,7⟩, ⟨52,50,-25⟩,
    ⟨52,50,25⟩, ⟨62,-9,-9⟩, ⟨62,-9,9⟩, ⟨68,-21,-6⟩, ⟨68,-21,6⟩,
    ⟨68,25,-25⟩, ⟨68,25,25⟩, ⟨98,-77,-2⟩, ⟨98,-77,2⟩, ⟨98,49,-113⟩,
    ⟨98,49,113⟩, ⟨100,66,-15⟩, ⟨100,66,15⟩, ⟨116,34,-25⟩, ⟨116,34,25⟩,
    ⟨118,-75,0⟩, ⟨124,18,-27⟩, ⟨124,18,27⟩, ⟨164,-62,-17⟩, ⟨164,-62,17⟩,
    ⟨172,-78,-3⟩, ⟨172,-78,3⟩, ⟨184,17,-4⟩, ⟨184,17,4⟩, ⟨190,5,-7⟩,
    ⟨190,5,7⟩, ⟨220,-34,-17⟩, ⟨220,-34,17⟩, ⟨223,-397,-319⟩, ⟨223,-397,319⟩,
    ⟨230,9,0⟩, ⟨236,-3,-3⟩, ⟨236,-3,3⟩, ⟨238,-7,-2⟩, ⟨238,-7,2⟩,
    ⟨242,-239,-77⟩, ⟨242,-239,77⟩, ⟨433,1080,-108⟩, ⟨433,1080,108⟩, ⟨467,-983,-26⟩,
    ⟨467,-983,26⟩, ⟨593,760,-292⟩, ⟨593,760,292⟩, ⟨718,-1,-77⟩, ⟨718,-1,77⟩,
    ⟨820,-205,-26⟩, ⟨820,-205,26⟩, ⟨901,522,-261⟩, ⟨901,522,261⟩, ⟨1009,-72,-396⟩,
    ⟨1009,-72,396⟩, ⟨1133,58,-319⟩, ⟨1133,58,319⟩, ⟨1297,-648,-324⟩, ⟨1297,-648,324⟩,
    ⟨1489,-1032,-156⟩, ⟨1489,-1032,156⟩, ⟨1597,-870,-87⟩, ⟨1597,-870,87⟩, ⟨1829,451,-292⟩,
    ⟨1829,451,292⟩, ⟨2519,-929,-53⟩, ⟨2519,-929,53⟩, ⟨2777,172,-26⟩, ⟨2777,172,26⟩,
    ⟨2809,108,-54⟩, ⟨2809,108,54⟩, ⟨2857,12,-66⟩, ⟨2857,12,66⟩, ⟨2893,318,-159⟩,
    ⟨2893,318,159⟩, ⟨2953,-180,-18⟩, ⟨2953,-180,18⟩, ⟨3317,-530,-53⟩, ⟨3317,-530,53⟩ ]

private def moves101 : List Move :=
  [ ⟨⟨1,26,9⟩,⟨-5,274,-348⟩,⟨-3,23,276⟩,⟨-12,-9,-7⟩⟩,
    ⟨⟨1,26,-9⟩,⟨-5,274,348⟩,⟨-3,23,-276⟩,⟨-12,-9,7⟩⟩,
    ⟨⟨1,-25,9⟩,⟨-5,-279,-348⟩,⟨-3,-26,276⟩,⟨-12,-3,-7⟩⟩,
    ⟨⟨1,-25,-9⟩,⟨-5,-279,348⟩,⟨-3,-26,-276⟩,⟨-12,-3,7⟩⟩,
    ⟨⟨1,-50,43⟩,⟨11,56,-840⟩,⟨0,-101,0⟩,⟨-12,-6,-11⟩⟩,
    ⟨⟨1,-50,-43⟩,⟨11,56,840⟩,⟨0,-101,0⟩,⟨-12,-6,11⟩⟩,
    ⟨⟨1,-36,-33⟩,⟨3,296,-200⟩,⟨-14,-1,260⟩,⟨-11,-8,-41⟩⟩,
    ⟨⟨1,-36,33⟩,⟨3,296,200⟩,⟨-14,-1,-260⟩,⟨-11,-8,41⟩⟩,
    ⟨⟨1,37,-33⟩,⟨11,306,-60⟩,⟨-14,-13,260⟩,⟨-11,-3,-41⟩⟩,
    ⟨⟨1,37,33⟩,⟨11,306,60⟩,⟨-14,-13,-260⟩,⟨-11,-3,41⟩⟩,
    ⟨⟨1,11,19⟩,⟨-41,256,-72⟩,⟨-1,-11,284⟩,⟨-11,-20,-7⟩⟩,
    ⟨⟨1,11,-19⟩,⟨-41,256,72⟩,⟨-1,-11,-284⟩,⟨-11,-20,7⟩⟩,
    ⟨⟨1,-10,19⟩,⟨42,287,-212⟩,⟨-1,10,284⟩,⟨-11,9,-7⟩⟩,
    ⟨⟨1,-10,-19⟩,⟨42,287,212⟩,⟨-1,10,-284⟩,⟨-11,9,7⟩⟩,
    ⟨⟨1,-49,15⟩,⟨3,257,-460⟩,⟨-19,22,220⟩,⟨-10,-15,-49⟩⟩,
    ⟨⟨1,-49,-15⟩,⟨3,257,460⟩,⟨-19,22,-220⟩,⟨-10,-15,49⟩⟩,
    ⟨⟨1,50,15⟩,⟨3,-254,-460⟩,⟨-19,-41,220⟩,⟨-10,5,-49⟩⟩,
    ⟨⟨1,50,-15⟩,⟨3,-254,460⟩,⟨-19,-41,-220⟩,⟨-10,5,49⟩⟩,
    ⟨⟨1,-48,-10⟩,⟨-23,94,-780⟩,⟨-16,61,160⟩,⟨-10,-25,-1⟩⟩,
    ⟨⟨1,-48,10⟩,⟨-23,94,780⟩,⟨-16,61,-160⟩,⟨-10,-25,1⟩⟩,
    ⟨⟨1,49,-10⟩,⟨39,194,620⟩,⟨-16,-77,160⟩,⟨-10,15,-1⟩⟩,
    ⟨⟨1,49,10⟩,⟨39,194,-620⟩,⟨-16,-77,-160⟩,⟨-10,15,1⟩⟩,
    ⟨⟨1,-19,-25⟩,⟨48,-205,-392⟩,⟨-13,-56,224⟩,⟨-10,-12,-53⟩⟩,
    ⟨⟨1,-19,25⟩,⟨48,-205,392⟩,⟨-13,-56,-224⟩,⟨-10,-12,53⟩⟩,
    ⟨⟨1,20,-25⟩,⟨-35,-296,168⟩,⟨-13,43,224⟩,⟨-10,2,-53⟩⟩,
    ⟨⟨1,20,25⟩,⟨-35,-296,-168⟩,⟨-13,43,-224⟩,⟨-10,2,53⟩⟩,
    ⟨⟨1,22,-26⟩,⟨57,-160,-472⟩,⟨-1,79,-176⟩,⟨-10,-18,-43⟩⟩,
    ⟨⟨1,22,26⟩,⟨57,-160,472⟩,⟨-1,79,176⟩,⟨-10,-18,43⟩⟩,
    ⟨⟨1,-21,-26⟩,⟨57,217,-472⟩,⟨-1,-80,-176⟩,⟨-10,8,-43⟩⟩,
    ⟨⟨1,-21,26⟩,⟨57,217,472⟩,⟨-1,-80,176⟩,⟨-10,8,43⟩⟩,
    ⟨⟨1,-22,18⟩,⟨65,-16,-648⟩,⟨-17,71,-104⟩,⟨-8,-26,-43⟩⟩,
    ⟨⟨1,-22,-18⟩,⟨65,-16,648⟩,⟨-17,71,104⟩,⟨-8,-26,43⟩⟩,
    ⟨⟨1,23,18⟩,⟨65,81,-648⟩,⟨-17,-88,-104⟩,⟨-8,18,-43⟩⟩,
    ⟨⟨1,23,-18⟩,⟨65,81,648⟩,⟨-17,-88,104⟩,⟨-8,18,43⟩⟩,
    ⟨⟨1,14,47⟩,⟨67,130,-588⟩,⟨-16,79,56⟩,⟨-8,-11,-73⟩⟩,
    ⟨⟨1,14,-47⟩,⟨67,130,588⟩,⟨-16,79,-56⟩,⟨-8,-11,73⟩⟩,
    ⟨⟨1,-13,47⟩,⟨-51,158,532⟩,⟨-16,-95,56⟩,⟨-8,3,-73⟩⟩,
    ⟨⟨1,-13,-47⟩,⟨-51,158,-532⟩,⟨-16,-95,-56⟩,⟨-8,3,73⟩⟩,
    ⟨⟨1,5,24⟩,⟨-79,9,528⟩,⟨-9,56,-216⟩,⟨-6,-30,-43⟩⟩,
    ⟨⟨1,5,-24⟩,⟨-79,9,-528⟩,⟨-9,56,216⟩,⟨-6,-30,43⟩⟩,
    ⟨⟨1,-4,24⟩,⟨-79,-88,528⟩,⟨-9,-65,-216⟩,⟨-6,24,-43⟩⟩,
    ⟨⟨1,-4,-24⟩,⟨-79,-88,-528⟩,⟨-9,-65,216⟩,⟨-6,24,43⟩⟩,
    ⟨⟨1,6,30⟩,⟨9,155,-740⟩,⟨-31,16,80⟩,⟨-5,-30,-49⟩⟩,
    ⟨⟨1,6,-30⟩,⟨9,155,740⟩,⟨-31,16,-80⟩,⟨-5,-30,49⟩⟩,
    ⟨⟨1,-5,30⟩,⟨9,-146,-740⟩,⟨-31,-47,80⟩,⟨-5,25,-49⟩⟩,
    ⟨⟨1,-5,-30⟩,⟨9,-146,740⟩,⟨-31,-47,-80⟩,⟨-5,25,49⟩⟩,
    ⟨⟨1,43,-23⟩,⟨-9,-286,308⟩,⟨-30,23,84⟩,⟨-5,-13,-87⟩⟩,
    ⟨⟨1,43,23⟩,⟨-9,-286,-308⟩,⟨-30,23,-84⟩,⟨-5,-13,87⟩⟩,
    ⟨⟨1,-42,-23⟩,⟨39,-224,-392⟩,⟨-30,-53,84⟩,⟨-5,8,-87⟩⟩,
    ⟨⟨1,-42,23⟩,⟨39,-224,392⟩,⟨-30,-53,-84⟩,⟨-5,8,87⟩⟩,
    ⟨⟨1,7,-20⟩,⟨-77,67,-480⟩,⟨-13,10,260⟩,⟨-5,-35,-1⟩⟩,
    ⟨⟨1,7,20⟩,⟨-77,67,480⟩,⟨-13,10,-260⟩,⟨-5,-35,1⟩⟩,
    ⟨⟨1,-6,-20⟩,⟨-77,-144,-480⟩,⟨-13,-23,260⟩,⟨-5,30,-1⟩⟩,
    ⟨⟨1,-6,20⟩,⟨-77,-144,480⟩,⟨-13,-23,-260⟩,⟨-5,30,1⟩⟩,
    ⟨⟨1,46,-29⟩,⟨-90,1,388⟩,⟨-3,64,-216⟩,⟨-5,-28,-57⟩⟩,
    ⟨⟨1,46,29⟩,⟨-90,1,-388⟩,⟨-3,64,216⟩,⟨-5,-28,57⟩⟩,
    ⟨⟨1,-45,-29⟩,⟨93,158,-172⟩,⟨-3,-67,-216⟩,⟨-5,23,-57⟩⟩,
    ⟨⟨1,-45,29⟩,⟨93,158,172⟩,⟨-3,-67,216⟩,⟨-5,23,57⟩⟩,
    ⟨⟨1,3,48⟩,⟨5,-288,240⟩,⟨-32,5,80⟩,⟨-4,-12,-91⟩⟩,
    ⟨⟨1,3,-48⟩,⟨5,-288,-240⟩,⟨-32,5,-80⟩,⟨-4,-12,91⟩⟩,
    ⟨⟨1,-2,48⟩,⟨27,-256,-320⟩,⟨-32,-37,80⟩,⟨-4,8,-91⟩⟩,
    ⟨⟨1,-2,-48⟩,⟨27,-256,320⟩,⟨-32,-37,-80⟩,⟨-4,8,91⟩⟩,
    ⟨⟨1,-43,-12⟩,⟨-27,-152,728⟩,⟨-29,35,-56⟩,⟨-4,-30,-53⟩⟩,
    ⟨⟨1,-43,12⟩,⟨-27,-152,-728⟩,⟨-29,35,56⟩,⟨-4,-30,53⟩⟩,
    ⟨⟨1,44,-12⟩,⟨56,-61,-672⟩,⟨-29,-64,-56⟩,⟨-4,26,-53⟩⟩,
    ⟨⟨1,44,12⟩,⟨56,-61,672⟩,⟨-29,-64,56⟩,⟨-4,26,53⟩⟩,
    ⟨⟨1,-18,-11⟩,⟨-87,-50,452⟩,⟨-9,61,-204⟩,⟨-4,-29,-57⟩⟩,
    ⟨⟨1,-18,11⟩,⟨-87,-50,-452⟩,⟨-9,61,204⟩,⟨-4,-29,57⟩⟩,
    ⟨⟨1,19,-11⟩,⟨-87,-37,452⟩,⟨-9,-70,-204⟩,⟨-4,25,-57⟩⟩,
    ⟨⟨1,19,11⟩,⟨-87,-37,-452⟩,⟨-9,-70,204⟩,⟨-4,25,57⟩⟩,
    ⟨⟨1,12,36⟩,⟨10,19,-852⟩,⟨-33,8,24⟩,⟨-3,-36,-7⟩⟩,
    ⟨⟨1,12,-36⟩,⟨10,19,852⟩,⟨-33,8,-24⟩,⟨-3,-36,7⟩⟩,
    ⟨⟨1,-11,36⟩,⟨23,50,828⟩,⟨-33,-41,24⟩,⟨-3,33,-7⟩⟩,
    ⟨⟨1,-11,-36⟩,⟨23,50,-828⟩,⟨-33,-41,-24⟩,⟨-3,33,7⟩⟩,
    ⟨⟨1,2,-35⟩,⟨-43,-288,192⟩,⟨-27,47,36⟩,⟨-3,-6,-97⟩⟩,
    ⟨⟨1,2,35⟩,⟨-43,-288,-192⟩,⟨-27,47,-36⟩,⟨-3,-6,97⟩⟩,
    ⟨⟨1,-1,-35⟩,⟨70,-171,-228⟩,⟨-27,-74,36⟩,⟨-3,3,-97⟩⟩,
    ⟨⟨1,-1,35⟩,⟨70,-171,228⟩,⟨-27,-74,-36⟩,⟨-3,3,97⟩⟩,
    ⟨⟨1,-46,-2⟩,⟨-15,286,-172⟩,⟨-32,-43,64⟩,⟨-2,-9,-97⟩⟩,
    ⟨⟨1,-46,2⟩,⟨-15,286,172⟩,⟨-32,-43,-64⟩,⟨-2,-9,97⟩⟩,
    ⟨⟨1,47,-2⟩,⟨47,290,108⟩,⟨-32,11,64⟩,⟨-2,7,-97⟩⟩,
    ⟨⟨1,47,2⟩,⟨47,290,-108⟩,⟨-32,11,-64⟩,⟨-2,7,97⟩⟩,
    ⟨⟨1,18,-45⟩,⟨101,0,0⟩,⟨-5,11,-280⟩,⟨-2,-36,-11⟩⟩,
    ⟨⟨1,18,45⟩,⟨101,0,0⟩,⟨-5,11,280⟩,⟨-2,-36,11⟩⟩,
    ⟨⟨1,-17,-45⟩,⟨-96,-85,280⟩,⟨-5,-16,-280⟩,⟨-2,34,-11⟩⟩,
    ⟨⟨1,-17,45⟩,⟨-96,-85,-280⟩,⟨-5,-16,280⟩,⟨-2,34,11⟩⟩,
    ⟨⟨1,33,41⟩,⟨13,126,-780⟩,⟨-34,-11,20⟩,⟨-1,-33,-41⟩⟩,
    ⟨⟨1,33,-41⟩,⟨13,126,780⟩,⟨-34,-11,-20⟩,⟨-1,-33,41⟩⟩,
    ⟨⟨1,-32,41⟩,⟨21,136,760⟩,⟨-34,-23,20⟩,⟨-1,32,-41⟩⟩,
    ⟨⟨1,-32,-41⟩,⟨21,136,-760⟩,⟨-34,-23,-20⟩,⟨-1,32,41⟩⟩,
    ⟨⟨1,36,7⟩,⟨57,32,-712⟩,⟨-31,-5,-116⟩,⟨-1,-36,-7⟩⟩,
    ⟨⟨1,36,-7⟩,⟨57,32,712⟩,⟨-31,-5,116⟩,⟨-1,-36,7⟩⟩,
    ⟨⟨1,-35,7⟩,⟨57,25,-712⟩,⟨-31,-26,-116⟩,⟨-1,35,-7⟩⟩,
    ⟨⟨1,-35,-7⟩,⟨57,25,712⟩,⟨-31,-26,116⟩,⟨-1,35,7⟩⟩,
    ⟨⟨1,10,-4⟩,⟨93,-80,32⟩,⟨-19,-89,76⟩,⟨-1,-10,-97⟩⟩,
    ⟨⟨1,10,4⟩,⟨93,-80,-32⟩,⟨-19,-89,-76⟩,⟨-1,-10,97⟩⟩,
    ⟨⟨1,-9,-4⟩,⟨-74,-243,-108⟩,⟨-19,70,76⟩,⟨-1,9,-97⟩⟩,
    ⟨⟨1,-9,4⟩,⟨-74,-243,108⟩,⟨-19,70,-76⟩,⟨-1,9,97⟩⟩,
    ⟨⟨1,25,-28⟩,⟨-95,49,-168⟩,⟨-7,-74,196⟩,⟨-1,-25,-73⟩⟩,
    ⟨⟨1,25,28⟩,⟨-95,49,168⟩,⟨-7,-74,-196⟩,⟨-1,-25,73⟩⟩,
    ⟨⟨1,-24,-28⟩,⟨-95,-144,-168⟩,⟨-7,67,196⟩,⟨-1,24,-73⟩⟩,
    ⟨⟨1,-24,28⟩,⟨-95,-144,168⟩,⟨-7,67,-196⟩,⟨-1,24,73⟩⟩ ]

private def table101 : ℕ := (
    (0x3620000004c1d000000000006255000000604900000044190200d000000000000000037110000006514f080415e260572e2412305b5103929000000000000000000000000003e3111a160000004b012000004f2400000035121000005d430462d000000000005953133060000000000000000000003a2b00e0303d1f000000000000000000000000004616035291360700000000000000001b12000000080016418f00000250a03e23000000000000000000000522d24a26000000000004d32000000452b0563a400000601d05f1415d3c000000390300000000000000000000000000000000000063480311e00f040544204e2f25a5815120000000410c0111000000000000000003e2d200000000002b080550c03a2f2000003c330492315a2806210000000211300000000000000005303000000401705e4e10000042360342605d500574b400000000004705000000581e0180f0000000000000000000000000044240640a20000000000301c00000039140000001b01061060000004d4c0514f008061000000000044420030100000025230413f0000003d3b100000000002c2a0000001c1a000000000005856200000000005d5b0201e0110f04c4a0615f00000000000302e328260000000000065630000000d0b000000484600000000000000001513054520000003836000000353301917000000000000000000000 <<< 0) +
    (0x5741054260330304800f4c2d000000000005e0e01f1811c040000003628000000635105a0b06058000000000005224100000000003a1b10000000000000003f2b06538416060472f00000000000000000000012100000003c2304b082000000000000000000004f21000000420d05c15000000000004434000000000000000000000645823a16021110000002b26000000000002e12000000000000a020442c0000003c3804a0c000000300e01f1d05b07000000534d000000423510000000000000000000028250181504136023082000000000000000000004e0403f33060460000005f510621a0000000000000000560030000000000000005c49055540000005549038303421a063460000003d34100000000005726000000000005e5914e0102a150000003b1310000000000000000000000000451700000000000240200d080230e0321f0642c3000000000000000504b12006000000000000a052000006152040110000000000000000000002e2805d1d05a4d0000003f360191815314100000000000000000000000005033000000000004f3904005000000310705a260000000000061430000004a2f200000000002508200000231000000000000591c04c3d021000471900000000000370c0000002a1b05f3b1563420e0b0291f13e020000005d13000000654400000000000482c05417000000000006 <<< 4096) +
    (0xc0251700000000000000005f0403b1512b2400000051460544c0312000000000000000000000048060452700000000000560bf403c0000001c11000000423e7530c0605c02e1803916000000342c1591a000000631e0120f00000000000000003632065002000000000000000000004b0200000028094000000000000000000005a2204f4e00000032160423d0000000000000000000001d1201b0a0654a43e270411400000000000000005a2a000000000004d0d000000000001e0123b0f0623100000000000000004e470000005c0400000000000000005107000000000000000057524392f2492930000000000352515910155030372c0201806023000000450905f5e0000003f2f05e53200000544e0000002710000000564830000000000241e0350f00000000000000004421043130645bf000000600000000632903d170000000000037140000000000000000610300000000000331905c0a02a1d00000000000312d14b460500c0413b000000582304d050000001b08200000000000000039380000001e0d0270f00000000000462900000061370000000000000000000004a196503f000000000001a030340534f45000000000002d20000000000000000000000000000000000000584004c110000006232000000000002e25200000431c0380105c2303a0b61408f5313f00000493d05f2b06457f553005a17000 <<< 8192) +
    (0x1716050070423c100000000005c05000000000000000000000342514c0d000000000005403000000000005b2a00000000000000001b0b0382f00000048291440903316058100000003b0e01f0113f2701c12000000602200000056523000004014000000372d0000004e460211800000000000000000000000000654bb63310000001602000000000004a1c053210620a02912146400000005c38045110000005800000000000004d2e000000000004e430573d465370000002d04000000000000000051270000000000049091000000000000000000000000000000302a022191550e0341f15e320000003f1a7000006124000000000003b071150c0000005b5a0000005937039250000004f1a2322d00c060645f30000000000542800000000000000005c020000005a190000004813100000000006130041270000001d170000005647000000000000000000000350a100000201503a0930000000000000000000000000633d04d2200000000000532b04b4503e010501102f0e01f042000000000060350000000000018012000004a301000000000000000000002f2c0000000000062390593a1521025b3602715000000504400000000000000002b05000000000004f28057020332100000000000000004c1b0493e0640d00000000000000003c09446070551e0420f0130b1000005e2200000000000401 <<< 12288) +
    (0x5b320160b027260000000000000000000000900200000532d1502000000035283301e00f050000004c320370705d3d0000003e2205a5905443000000000005f150250b04716000000000000000000000000001a120390204e2e062480000000000000000452a00000000000000006419f601c000000410d0000004a270573a20000000000000001e170570f04b0a600000363103e120000001b152000004e0925d2c000000634d0000001c0c05b040000000000000000514923419133220000000000000000000004028000000443a0000005e241652f4595500000000000000003d100000000000043060000000000046270392b00000020020530020000000000000000000018110000000000065410000005d2e0453f014072460e03a1f20000000000610104f1d05209400000542505f2100000031130000000000000000362b00000022170000002c0d0480a10000000000000000000000000000000000000000000004d270000000000042030620403c28056320381b05951000000000005b4a1353415d4a00000000000632b000000000000000000000000003b320605700000000000000000000000000000005a1a53f0e01f09235200421803c14000000644925347000000500300000022001000000c0500000041380312705e5504f4c024110000000000058290451d0362e0000002c130000000b0600000 <<< 16384) +
    (0xe13000000160a0592e0000000000044220000000000000000000000000000000000000000046360000000000000000502f0620804c38000000140501b10200000000003a0c04e16019030544102c0b000000350715712264313000005f3d400000000005d3f0000005825426000000004a431000002b280482100000000000000005b1d053330610e01f1e24e0b034170000003a192381202221000000000004b0414d4900803000000525130000000000000005624132110000005a0d05e010000002e2b058470000001c06061550000000000000000635d0000000000045140000000000000000000000000000000421e0290f0652602c1a20000040310000003f3c000000000000000000000000002b1d061020000001a0830000000000000005822000000000000000000000655bf403b0000003318000000000004213007000544f000000622905d0a03c1705f5330000000000251e0340f04420000000000004d040000000000057482510c0302d03e2f2000004a460000000000026100000003614000000000004208200000450d000000592f24b3c300000562960000046100000000000000000642244941000000000002a02000000603905d1e0630f0000002d241000005e300000000000000000553e0211d0000001b06352370503b1000000000015010180524c35000000000000000000000000004f13000000 <<< 20480) +
    (0xa000000161305004200000535240000000000633b0000000000000000412005919000000330e0521f2570d05b3ef000004e23000000000000000000000644c000000502b026160000000000029054000000000012011300b000000541a000000000004a11136080391d00000000000422e0614402d1515f07100000000005c4600000049351000003d24000000483e02b04024170120b100000514404d1b0000004f290000005e2304606000000180014b30300000000006135000000420e0551f0593b100000000002f2d300000261500000000000531013c0840000000000000005602000000411c00000000000000000000000000000000000033200000005b370640c063390000005d5c04331000000000000000000000600c0622302d110281c000000000003f150342ef00000000000000000000000002a210000005a57332130470a000000000006508f000003717054040450e0261f0524ff514d0000004018059070000005f4a300000000003b38f000000000000000251b05d01000000000004802000000000000000000000642331401049400000000000000000533702c240000004b3d1000005b330000005e31100000000001a060201d0430850000000000553f0000005628600000000006038000000000000000000000000000000000000440d0000002a030630e05d1f0503a24c3400000046110190514 <<< 24576) +
    (0xf3513d060160000004c13010030000002b150000000000000000000004e000562602f280642d3000000000038310401000000000000000000000000000421b30000063470451605a4c000000000005c1d0000003b121504a3321e0230f0615300b055000003c34124030000005449000000000003f370000000000000000210600d09000000000005e58000000000005e39150430120704d1700000033050210b000000612c000000482605b250000003c0c05514000000000004f410000002a1e04b0f03703000000000002811000000312300000000000522e85c18000000000000000062580000006435400000000000000000000000000000000000441a000000463b01c000573e20000009084000000000057370000000000000000351a23d03000000441e0530f063010463900000060260000000000000000000001c0a00000043040231320000000000512c00000000000170d04d140000004a2000000000000542f05c3a0653ef00000000002a1004f330312804924000000000005b082000005f4100000019070000001f0f0000002e10000000250605e4805802000000651d0000000000000000000000000000000000003a360554b02623000000000005a47000000403403e3914532000000000003d190000000c000211b00000000000000000000000000604e000000000005c080432b02c29062560301474c <<< 28672) +
    (0x611600000000000464504d13023224000000000065432584f2000005c2000000000000000002702000000000000000000000461d03734000000443c000000000002a160240c0614a000000562c34c090181215249200000000000e060401f0331a00000000000500bf0000000000635e0050012814039110000005b54000000000002e230000003a3010000000000604d040120000003d3603f170271b00000000000555005f0b05c590000005305100000000000000062070452f00000047010480d000000431005a02000000642524f4b30000000000000005709f0000000000323000000000000000000000000000000002a0e02c1f0231d02920000000341510000038180000000000000000000003327000000000000000000000000000000000000000005b3a1000000000000000110405c5603f0a000000513002e21000000000003600060130593d04a3524d2900000041240631701c15000000491910000000000380910000006020230c000000542b000000432d05e1b300000000000000065460524404f1e00f0e00000000000261c0300d05f341000000000000000523b529070000005519000000464400000048150000000000025200651a25c2b000000000004b38400000622d000000000004e3f000000000000000000000000000000000000330100000059422571e50f09036040400a0000005b2 <<< 32768) +
    (0x29160000004d2500000000000000001312f3c2f20000000000351d0000001009438320302405b1e0360f000000000004f0d0656105d530000004a062491b00000016150000000000000000433a2000002712000000290135e4c0000000000000000000000000000000000000000000000220b10000000000592a0565032d180624503f2100503000000000005446041400120e0631f0554c0000003a15139170000003121000000605d02909100000570b30000064002504600000000000000005f050403d04427000000000000000000000342d2000003633000000480701d1104b0300000000000000002e19000000000002b25000000000005b220433e000000581a3520c000000000000000000000000000000000000000005d0c000000522811a04000000412d0140e0511f200000450a03b241190920000039270470304a2b00000000000493104d0605a130000000000000000000000000020170583e0601005e565000000000000000423200000000000000003d1c0644ef00000350110000054220633600000000000000005c2a0000003201000000110305518000000622c0000005b2e0000000000000000271c05f353000000000058420000004e3e10e090571f3000002807000000481400000000000000004b391651b30000025210533b1370400000000000310d0513c0410a00000000000000000000 <<< 36864) +
    (0xa1f04d16000000482700000000000643471206000000000003b0303e06100000612004528025000491c000000000004a2d10000000000000005808200000473d0000005e16000000000004f14f35221000006512f00000625a0000000000000000000004c41000000311a05d36000000000000000000000000005719f270b000000000005243155320390d02f0401e110500f00000058130000000000064540521b4564c02c1705b342000003f08f322f0000000c0200000000000100b00000000000602b0631903b1d000000502820000000000000002205100000000005f5d0000000000000000000000000000000421403d2704b1e2400f0484500000038200000004f072000000000037240310000000047460240402a18000000000005108200000000000000000000400600a0130000000000594a20000000000464200000000000000004d2103f112000005e2c05d330441302e02000000371e00f0d03822064170000004e27000000625300000034301000003b28100000605b03c1b10000000000000000000000000551d05715f0000054090000000000057431000000000000000000000000045370634e000000000000000000000000000000047200381e05d0f0411a03c2a030180000005f1c05a52f000005904000000270c00000051001000003f35b221504b481610a02f07000000000002c020653203a101 <<< 40960) +
    (0x30052160000005f19049430631c04b14347120000000000000000381115248100000604a0000002e22000000625e000000000000e070411f0000000000000000331b02b160461c000000250c000000572c11912100000000003b301000000000000000594f00000000000443d04c080654240000000000281505b55004002373500000026020510b1000005c2100000000000000003f3e000000451302a19000000000000000000000651704c210541d039220353010000000000000004742000000000000b01100000000000e0d0371f056151000000000000000605a0000005008f00000000000000024050000000000000000635303e1105f2c20000000000410602e030594b13b2943c1a04e260000005d320494810000000000504913731043072000005b0504a0a11a150000000000000000000005e250322200000000000624d03418200000642f300000392a0520014e0813c1013e13000000402902003000000570e01f170000000000000000453a01d0c00000000000000000000058550000005d2d0000000000000000000004727061600000004e41000000000003c0d0000005414000000000000000000000291100000000000563e136030532e2463a0312200000033040000000000000000514300000000000612d063580441b0000000000000000210a05f3901c0100000000000000005d1805b2414b0e02 <<< 45056) +
    (0x1609000000331d000000000005e2904a12100000000005756f000005f4b13f1412a2005b57f0000040190000000000063230000000000048030600d04231f000003716000000000000000000000000003212000000000005807f5c010261e0450f0291c000000000000000055040251a50000000000514c000000534f1342f2000000000000000000002d10f6509f470b0000003a3813d3c0000001c020361302f1b200000432300000000000171000000000000584c033290000003f18054000000001e140650f04624000000520b100000412a0000000000000000000002d0613c3113a3535c2600000000000000000000060500443805b4e1000004905256200000000000000000620c00000000000000005f0854b4a1633504a231594405e0c0280ac0000000000481e13c0f064503000003a2d100000570534d4704e020000000000053071000000000036210000000000000000433823f1d0251305a113000000000000000000002e17000000261805c55000000000000000000000611b0000002a01031081000000000040330000000000000000000000e010221f300000000005b2c0000004f3b300000000000000000000543d03804000000000005920051400613200000000000281a000000000000000000000000000000000000340202f0a0000005645000000000001006100000642b03f0d0260804d3605c <<< 49152) +
    (0x31160534a4000003f3a600000444103d120000000000000000000000000000000000003928000000000005c4304b0013611000000441805f260472d0562e3000001b16000000000000000059521000003412160480000003a2a040230090456355000000000005a510000000e0203c1f00000000000000000000000000330704c1c000000000006414f000003e30000000210d04f255000000b0af0000000000000005b130412c03a24100000000000000021170000005c0c03c1c0000004c060392600000000000000000000053282542300000000000450b000000433206236000000654e2493001809100000593e1000000000000000000000000000000000005e572150e0501f34a2a060110470201a05000000350042f2e000000650a30000000000564b3000005f4e0000003d3301a0100000000000000003b2f200000301d05c500482316310035260460503e2c00000000000000000000000000391552013000000550d000000610700000041170000002b0905b280000000000052030442500000000000000000000043360591e0190f00000000000523010000000000000000000000000440400000000000613e05134200000241564723000000000004f2b0000005411000000000005c060000002e260000000000064030190a11b0c05a3d300000000003b001000004221049370624004d1e02c0f058390000 <<< 53248) +
    (0x160d000000000000000000000473902312800000000000000000000595803b33000000342000000030270000001e0953f0f000000000000000000000000005d4b000000000003c15100000000000c0402c1205f5505346051030000000000000000431800000000000000006056064482362f0000005b1a0582800000024101000000000023001000004e4c040380632a0000000a06000000441d00000027060151011b0e02e1f03d1300000000000000005d25062030311704709000000000004440000000000004c010000003f3b14e49000000580d0571c0000000000000000540b00000000000000005e5a0383430000000000332b0000002c230524a200000652000000000000000000000000000610404329037180000005150f00000530bf5b4f05d2601d020000000000000000584d0000000000000000650e01f14000000412b05f09c00000000000000045380000005621061500550003d31000000480510000037130322903f19000000422300000017110630c0000003b351000002e1b000000000000000000000472402d07000000000000000000000610505c2500000000000332a0590d0000002606038351000003719000000000004229000000642000000000000620200000000000460901a0e02f1f0540a04f4900000000000141002d2300000000000571d0000004d010000005e5b300000000000000 <<< 57344) +
    (0xd160362200000000000000004f0e01f12200000352a0000003f29000000000005b3d0000000000000000000000000000000000005939200000000000000045040160801b0d0551105135100000000004b1212e270640200000000000241403b01300000000000000000000000005f290000005d0604e2b0000005231162410321d000000603e0000004837047220180af000004c1e02d0f043210000000000000000000000000053320000005713f00000000006308000000492104e17000000340712b29000000270000000000000000004c3905e3d05925046370000000000000000000005d3e0000002d0b0000004a422544005b1c01902000000610f00000014040000000000000000512f03b0c00000000000452201a10064305000000000000000280c040080370b04d2a02f1c0000000000000000471a04f100422700000061190000004b3e1000005544000000000000000000000655d000000000005f1e0200f000000000005013f332405a39000000300500000059170483a3000000000056061000003d0105334100000000006215000000000002302000000620105b09f00000502c0643e20000018070430506027000000000000000000000000005736049250451e0520f05d3a030280000001d0a00000000000000002a1105e410351b10000000000542e04d15000000000004f3204a210000003c03000000 <<< 61440) +
    (0x160300835945027180000005c54025120000000000000000000004e03043390151400000028200000000000000000530420000000000470005551064243000003f1602b0e02d1f000000000003d370411206206000000000000000033300000004e4b1442f0221d000000000000000042102000005708f5a03035151271a0000000000038190000005f0a000000000000000000000000005c580490d0604c03b3a15a490361b04e2c00000000000351122a1300000045300000002e0c05e42456170000000000000000000000000028192000001503000000000004c0e03f1f000000634a0380726108000000000003a22127040580b000000000005125000000643d3542000000000000473200000000000531c000000000005d410000000100100000000004d18000000000006115031030320b043010000000000000000553a000000000005238400000241c000000582c14f360000004b4002108046340000002a06000000622700000000000130d0000005b0e0651f3282215f3f4501700000000000000003c050571115d450000000000000000482e0000000000000000000000000000000563830000058490653b3410200000047140501d000000000000000020050000005e2f2636000a082000003c07031101000001a180532700000000000330c04d4304a2510000000000000005a0000000000000542c0000005 <<< 65536) +
    (0xf00000000000564ef470d0000001209f241903a2600000000000623e054070000003332065400620505851055250000001406000000362a00000000000420202216000000391b200000573204e1d0311202c0c00000000000000001911000000000003a1e1460f05c2e00000000000000005b4b600000000003d280453e00000000000490a300000000000000061000000000000000000000005309f4d2605e21000000000005e190000000000000000000004f3a14713000000484300000059210000005217000000221e20f0100000000000613304a14100000000003e0d035020390404c360642a0000005141056440000005c31000000000005a2c32f0b000000000000000000000100700000000000631d0543c0000000000027080291a0252404c2e000000000006024045100341e2550f0000000000000000620b03e1a03b0610000000000000000000000000000002218100000000000000000000573c15900053200000004b1c04f4320000000000291310000000000140c0000005c39017020000000000047400000004908250270653605f320312a02d05000000000003f1c000000000003c0e0481f2000005e0d00000000000000000000040320000000000000000290a5000006550300000000000000056054000004a221000004d460601b0000000000000000000003b2d25b1102b0105207163340372102e <<< 69632) +
    (0x5a210440606511300000120200000057314602e00000055380000000000053400292843a20000000565405a440502371d190000005c4e00705000000431606552400000000000000000000631203f25100000402f00000000000000000000010010000000000034095492a00000000000000003626061290380e01f0a1000004b1a2000005e47000000000005930000000000004d0303314000000000003c2d100000231b0000000000000000000000000000000000005f1300000061410000005c110000004a1704f180642932e0003b041483200000000000513800000000000000000000046300533c24c3f05b430450302d094000000000000000262400000062200150b0000000000000000350c0580e01f0600000000000562a05537000000552800c070000004c220000000000057470633c00000000000382530000060300350b300000332d0000005c0300000000000000000000000000000002115000000000000000000000000005837000000522b0491314b440000005a1803b0934f1b01c170412603f0100000000000645e71e0412f0f00000000000511104342045000392c05a3105f03000000000000000053226000002f15a00000371c02b0a03d2004810000000583414a282000000000000000000005c4d000000501a000000000000000065052000004240000000000000000000000601e0160 <<< 73728) +
    (0x503600000055120000003e05000000000000000000000613d0000000000065644290304f3040000000000471e01c0f00000033090543401600000000501815d1b05815000000120512d26000000493900000056234000006507200000613b0000000000000000000005e110533e1432523c0a000000632e00000000000000005a4000000000000000004d4404b37000000000000000000000000002a0d021200592c06114000000000005a0e0641f5000005d4404a400130c0000003c0402109031020000005117028231000005f3e0000006226000000241d0000004f37000000000000000000000482f0523912b0604c180000005710300000000000000047340000000000000000330b0553b00000000000000000000000000420101b1a000000000005d1100000000000543704c3e02e01000000533d100000562b0231a000000590e01f070140b02c09200000000000000060410000004932026250632000000045020463105b4230000000000350d0642825e1300000000000000003a042000004b1700000051390000000000000000000004f19000000000001d1c000000000005c3500000000000473f000000000002a230420a0000004a330000005f36000000000000000000000000004d3a000000000001c09000000480e01f1b0190c00000059260622404e3d05014000000000002c0001605 <<< 77824) +
    (0x533000000473c05d370612106412235231380d00000000000481c0500e01f11000000000002f0502b2a0262100000000000000000000000000000000000049160000004f351000002f0820000054120613c02c1c0100c0503705e45000000000003f050000000000000000000005b1405218f380a0462b0593205d2800000000000000002307000000561a24d310000000000000000410001e020250f00000000000624204b3b200000361a000000624a04733026040653d5000006008051240000002b130531d00000000000000000000057170380600000034111000000000000000000002e0d000000000005d4005f4200000000000000003a2314f2c13f1e04c0f00000055200000005a4800000000000140300000000000590b0443000000000000281810000000000000004108000000000005a3810000000000422604c2a0000005444000000493a10000000000000000000000000360b00000000000645d0000005e1e0210f03d00000000230305607260190300400000000000290c05113200000471b0332502f1d0000005817000000631504e101000004b3f10000000000523432d2c000000000002f09500000000004a3b1390a0100d00000052191000006243026200000001e030240f04d3005d2900000000000000004e359000005f45023060571a100000583205b151462a00000000000410102d1c048160 <<< 81920) +
    (0x30000000003e08f5812000000000005a341000005f5c0220413a1d0494504215251281000000000000000483d000000000000000000000613605a160000005e2b0000001b030000005312200000270e01f0d000000000004f4405430000000000003901058410503e03a0a1421c000000350516233000000150810000000000472904d110000000000000000000002e24000000000006557f4a18100000000005c2202c20007060341d05651f050204b061000003025400000423a10000000000582a027130000003e21000000634506560017150290010000000000000003d2f00000000000360e05b1f0100820000000000000005546000000000002d1903932000000000005f4c00000000000000004f0c0000000000000000000005d520230b1481b000000320c03e290471505949000000000000000052270000003111000000643b24c4301a1905e2e00000040020542d0000000000000000000000b0810000020040000000000000000511d000000342a0000000000000000000004e0e01f1370000000000626005a010000005d1703d071362300000000000563924a24400000454404b2d12400000000270a00000000000635a05718f00000000003f060000004e1404d41000000442800000059081000000000000000000000000000000311b300000000000000000000000003b02000000534335f1605 <<< 86016) +
    (0x461e01d0f02d27049380120410000000000000005118f632f0320900000000000000005e1020000000000000005f4703a210602900000000000412f04216000000321400000010000482a06212000000000000000000000000003d2d0000005931300000000001e0a2380f000000575403f2405c4f0000000000036270502294d020000000000006050000001c1904a1a100000000005a45000000000006452f000000000035094000000d0c0000002d1a00000000000000005250f00000000005a0c04b0521c0700000038130431e0280f000000000003b191351705625400000000000000044140000006055033110652700000000000000002e2a000000635c059470413102220000000000003f3d1000004c4900000000000000000000000000080205f0104e0a0373606438200000000001e1875e0f0000004801100000000000000000000453400000000000000004c2c0000001d040000000000000000625100000054270000005b0b04e2100000000000000000000037280462f0430d053241574003b1b2131005c140320303c220000004a0861706000000000000000000000605903e2b031300100a000000000004e070322e0400e04b1f1000000000000000564d039200372500000000000000000000000000000003c27000000000000000000000631800c030521a10000064550612b000000000002c16000 <<< 90112) +
    (0x473e0000005114000000120305e36000000000006225000000190d0524000000000000563110000000000582600000000000000000000052450000006316000000000005c570000005f1b0601200000040240432c200000220c00000000000000003e0a048192060305b3b20000000000000000000039092000004d28000000542a04a34164460583d1000004f1f0000005030000000000000000011050370000000000000322702e2001c1400000046190000000000000000000000000000000000003e030000000000000000503205c130210104b2f24105000000000005517022100581c0000000000030073370d00000000000000000000000000492c000000250916043000000531515635465450000004e396000005e3b35a2704c3c0000000e0a0281f22b1b00000000000000000000000000623f0000005f020371d058351000005a30165043000000000000000511a00000048110574ef5c4c000000241802e150000003c200522230000000000440002b0b054060000000000000000470c000000000004a291000001309f3a270000000000000000611e0170f0000004241000000382c1000000000000000000003c0b000000000004f310591524d4502b0d00000000000000004b3600000000000533ff00000640720000029020613a000000553405c1b05b40000000422500000056224000000000016010000 <<< 94208) +
    (0x3d381000002a260000002f1205700200000413700000021100000000000000000000005a071282400000000000000000000025220312e0211e0100f0191600000000000000000906259561151205d5a000000000003433000000000000d0a00000038370605f00000002010646300000000000000004d4a000000000000000048470403f0000000000044430000002926054530000001d1a00000000000000000000000000504f02c2b03c3b100000050424437000000401a00000022140000005d0e0381f0000000000000000000000000055090000000000031180000000000050002291704b4925b52f590500000000000000003c2b0000000000000000624e05e1c03a11200000462002d020000002e0720000000000260c000000600a03f34157422000004c250000006533000000560d05d4600000029042391c0000003c241512b04e2200000000000000000000000000633a05f060320e0531fa360902d14000000654c0000000000000000422f2483544121000000000004a101310b0000000000061450541b000000591800000013011000000000000000000005a3e026170000000000000000000000302000000000002d0005c3404d3b0420b0641130000000000000005a200612e02a220000004f3d10000055390000004b330000000000000000000001d0900000000000490e01f1a00000000000160404407 <<< 98304) +
    (0x544b05f48025074635600000000000000000d000000000000000000201b02e11300000453305b4700000000000000004134000000641d0510414d0a01713000000604f0000003d180432a03b360000002c280000003114059020000003f390000001f0e0000000000000000000005c090262200000000000000000000000000524d06146023093655820000000000000000b0200000000000000001e1d0300f000000433525d4900000000000000003f32000000621b04f0404b0c019150000005e510000003b160452c0 <<< 102400))

theorem rotations101 : Rotations 101 moves101 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend101 : descendTest 101 table101 102 moves101 axes101 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single101 : resolves 101 := by
  exact settle rotations101 (by decide) descend101
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 107. -/

private def axes107 : List V :=
  [ ⟨1,0,0⟩, ⟨2,1,-1⟩, ⟨2,1,1⟩, ⟨4,-10,-1⟩, ⟨4,-10,1⟩,
    ⟨4,-6,-3⟩, ⟨4,-6,3⟩, ⟨4,-3,0⟩, ⟨4,2,-1⟩, ⟨4,2,1⟩,
    ⟨8,-2,-1⟩, ⟨8,-2,1⟩, ⟨8,22,-5⟩, ⟨8,22,5⟩, ⟨14,7,-2⟩,
    ⟨14,7,-1⟩, ⟨14,7,1⟩, ⟨14,7,2⟩, ⟨16,3,-3⟩, ⟨16,3,3⟩,
    ⟨16,6,-9⟩, ⟨16,6,9⟩, ⟨20,-5,-2⟩, ⟨20,-5,2⟩, ⟨22,-9,0⟩,
    ⟨22,26,-1⟩, ⟨22,26,1⟩, ⟨28,2,-1⟩, ⟨28,2,1⟩, ⟨32,-26,-1⟩,
    ⟨32,-26,1⟩, ⟨32,6,-3⟩, ⟨32,6,3⟩, ⟨38,-6,-9⟩, ⟨38,-6,9⟩,
    ⟨40,-10,-1⟩, ⟨40,-10,1⟩, ⟨46,-22,-5⟩, ⟨46,-22,5⟩, ⟨56,10,-5⟩,
    ⟨56,10,5⟩, ⟨62,16,-1⟩, ⟨62,16,1⟩, ⟨74,-8,-5⟩, ⟨74,-8,5⟩,
    ⟨80,-2,-1⟩, ⟨80,-2,1⟩ ]

private def moves107 : List Move :=
  [ ⟨⟨1,-53,12⟩,⟨37,72,-840⟩,⟨0,-107,0⟩,⟨-12,-6,-37⟩⟩,
    ⟨⟨1,-53,-12⟩,⟨37,72,840⟩,⟨0,-107,0⟩,⟨-12,-6,37⟩⟩,
    ⟨⟨1,-8,23⟩,⟨-3,238,-604⟩,⟨-18,37,228⟩,⟨-11,-19,-39⟩⟩,
    ⟨⟨1,-8,-23⟩,⟨-3,238,604⟩,⟨-18,37,-228⟩,⟨-11,-19,39⟩⟩,
    ⟨⟨1,9,23⟩,⟨21,296,376⟩,⟨-18,-55,228⟩,⟨-11,8,-39⟩⟩,
    ⟨⟨1,9,-23⟩,⟨21,296,-376⟩,⟨-18,-55,-228⟩,⟨-11,8,39⟩⟩,
    ⟨⟨1,11,-15⟩,⟨-47,232,384⟩,⟨-7,-77,212⟩,⟨-11,-14,-49⟩⟩,
    ⟨⟨1,11,15⟩,⟨-47,232,-384⟩,⟨-7,-77,-212⟩,⟨-11,-14,49⟩⟩,
    ⟨⟨1,-10,-15⟩,⟨-47,-279,384⟩,⟨-7,70,212⟩,⟨-11,3,-49⟩⟩,
    ⟨⟨1,-10,15⟩,⟨-47,-279,-384⟩,⟨-7,70,-212⟩,⟨-11,3,49⟩⟩,
    ⟨⟨1,41,41⟩,⟨55,-206,-420⟩,⟨-1,-41,280⟩,⟨-11,-23,-23⟩⟩,
    ⟨⟨1,41,-41⟩,⟨55,-206,420⟩,⟨-1,-41,-280⟩,⟨-11,-23,23⟩⟩,
    ⟨⟨1,-40,41⟩,⟨-54,-301,140⟩,⟨-1,40,280⟩,⟨-11,12,-23⟩⟩,
    ⟨⟨1,-40,-41⟩,⟨-54,-301,-140⟩,⟨-1,40,-280⟩,⟨-11,12,23⟩⟩,
    ⟨⟨1,23,38⟩,⟨-39,280,16⟩,⟨-16,-47,248⟩,⟨-10,-16,-59⟩⟩,
    ⟨⟨1,23,-38⟩,⟨-39,280,-16⟩,⟨-16,-47,-248⟩,⟨-10,-16,59⟩⟩,
    ⟨⟨1,-22,38⟩,⟨55,288,-264⟩,⟨-16,31,248⟩,⟨-10,6,-59⟩⟩,
    ⟨⟨1,-22,-38⟩,⟨55,288,264⟩,⟨-16,31,-248⟩,⟨-10,6,59⟩⟩,
    ⟨⟨1,-30,37⟩,⟨-48,263,-64⟩,⟨-13,-38,268⟩,⟨-10,-21,-49⟩⟩,
    ⟨⟨1,-30,-37⟩,⟨-48,263,64⟩,⟨-13,-38,-268⟩,⟨-10,-21,49⟩⟩,
    ⟨⟨1,31,37⟩,⟨61,286,-204⟩,⟨-13,25,268⟩,⟨-10,11,-49⟩⟩,
    ⟨⟨1,31,-37⟩,⟨61,286,204⟩,⟨-13,25,-268⟩,⟨-10,11,49⟩⟩,
    ⟨⟨1,37,20⟩,⟨77,-40,-600⟩,⟨-3,103,-60⟩,⟨-9,-12,-73⟩⟩,
    ⟨⟨1,37,-20⟩,⟨77,-40,600⟩,⟨-3,103,60⟩,⟨-9,-12,73⟩⟩,
    ⟨⟨1,-36,20⟩,⟨-74,-11,660⟩,⟨-3,-106,-60⟩,⟨-9,3,-73⟩⟩,
    ⟨⟨1,-36,-20⟩,⟨-74,-11,-660⟩,⟨-3,-106,60⟩,⟨-9,3,73⟩⟩,
    ⟨⟨1,-26,-25⟩,⟨3,136,-824⟩,⟨-30,31,108⟩,⟨-7,-32,-39⟩⟩,
    ⟨⟨1,-26,25⟩,⟨3,136,824⟩,⟨-30,31,-108⟩,⟨-7,-32,39⟩⟩,
    ⟨⟨1,27,-25⟩,⟨27,194,716⟩,⟨-30,-61,108⟩,⟨-7,25,-39⟩⟩,
    ⟨⟨1,27,25⟩,⟨27,194,-716⟩,⟨-30,-61,-108⟩,⟨-7,25,39⟩⟩,
    ⟨⟨1,33,-19⟩,⟨-27,286,-236⟩,⟨-27,-35,192⟩,⟨-7,-17,-81⟩⟩,
    ⟨⟨1,33,19⟩,⟨-27,286,236⟩,⟨-27,-35,-192⟩,⟨-7,-17,81⟩⟩,
    ⟨⟨1,-32,-19⟩,⟨54,305,44⟩,⟨-27,8,192⟩,⟨-7,10,-81⟩⟩,
    ⟨⟨1,-32,19⟩,⟨54,305,-44⟩,⟨-27,8,-192⟩,⟨-7,10,81⟩⟩,
    ⟨⟨1,-11,7⟩,⟨63,56,-736⟩,⟨-25,61,-68⟩,⟨-7,-30,-49⟩⟩,
    ⟨⟨1,-11,-7⟩,⟨63,56,736⟩,⟨-25,61,68⟩,⟨-7,-30,49⟩⟩,
    ⟨⟨1,12,7⟩,⟨-38,79,804⟩,⟨-25,-86,-68⟩,⟨-7,23,-49⟩⟩,
    ⟨⟨1,12,-7⟩,⟨-38,79,-804⟩,⟨-25,-86,68⟩,⟨-7,23,49⟩⟩,
    ⟨⟨1,-29,43⟩,⟨75,179,-520⟩,⟨-21,74,60⟩,⟨-7,-11,-87⟩⟩,
    ⟨⟨1,-29,-43⟩,⟨75,179,520⟩,⟨-21,74,-60⟩,⟨-7,-11,87⟩⟩,
    ⟨⟨1,30,43⟩,⟨75,-104,-520⟩,⟨-21,-95,60⟩,⟨-7,4,-87⟩⟩,
    ⟨⟨1,30,-43⟩,⟨75,-104,520⟩,⟨-21,-95,-60⟩,⟨-7,4,87⟩⟩,
    ⟨⟨1,5,-14⟩,⟨81,-130,364⟩,⟨-18,17,252⟩,⟨-7,-35,-9⟩⟩,
    ⟨⟨1,5,14⟩,⟨81,-130,-364⟩,⟨-18,17,-252⟩,⟨-7,-35,9⟩⟩,
    ⟨⟨1,-4,-14⟩,⟨-63,-176,-616⟩,⟨-18,-35,252⟩,⟨-7,28,-9⟩⟩,
    ⟨⟨1,-4,14⟩,⟨-63,-176,616⟩,⟨-18,-35,-252⟩,⟨-7,28,9⟩⟩,
    ⟨⟨1,19,9⟩,⟨90,-109,-260⟩,⟨-9,-64,240⟩,⟨-7,-26,-63⟩⟩,
    ⟨⟨1,19,-9⟩,⟨90,-109,260⟩,⟨-9,-64,-240⟩,⟨-7,-26,63⟩⟩,
    ⟨⟨1,-18,9⟩,⟨-81,-254,20⟩,⟨-9,55,240⟩,⟨-7,19,-63⟩⟩,
    ⟨⟨1,-18,-9⟩,⟨-81,-254,-20⟩,⟨-9,55,-240⟩,⟨-7,19,63⟩⟩,
    ⟨⟨1,1,28⟩,⟨90,-17,-476⟩,⟨-1,106,-28⟩,⟨-7,-7,-89⟩⟩,
    ⟨⟨1,1,-28⟩,⟨90,-17,476⟩,⟨-1,106,28⟩,⟨-7,-7,89⟩⟩,
    ⟨⟨1,0,28⟩,⟨-89,0,504⟩,⟨-1,-107,-28⟩,⟨-7,0,-89⟩⟩,
    ⟨⟨1,0,-28⟩,⟨-89,0,-504⟩,⟨-1,-107,28⟩,⟨-7,0,89⟩⟩,
    ⟨⟨1,2,33⟩,⟨-37,-288,384⟩,⟨-27,53,72⟩,⟨-6,-12,-91⟩⟩,
    ⟨⟨1,2,-33⟩,⟨-37,-288,-384⟩,⟨-27,53,-72⟩,⟨-6,-12,91⟩⟩,
    ⟨⟨1,-1,33⟩,⟨-37,251,384⟩,⟨-27,-80,72⟩,⟨-6,6,-91⟩⟩,
    ⟨⟨1,-1,-33⟩,⟨-37,251,-384⟩,⟨-27,-80,-72⟩,⟨-6,6,91⟩⟩,
    ⟨⟨1,-49,-4⟩,⟨-21,280,-344⟩,⟨-32,-37,128⟩,⟨-4,-18,-91⟩⟩,
    ⟨⟨1,-49,4⟩,⟨-21,280,344⟩,⟨-32,-37,-128⟩,⟨-4,-18,91⟩⟩,
    ⟨⟨1,50,-4⟩,⟨53,296,216⟩,⟨-32,5,128⟩,⟨-4,14,-91⟩⟩,
    ⟨⟨1,50,4⟩,⟨53,296,-216⟩,⟨-32,5,-128⟩,⟨-4,14,91⟩⟩,
    ⟨⟨1,36,-21⟩,⟨-40,-49,840⟩,⟨-29,26,-140⟩,⟨-4,-37,-23⟩⟩,
    ⟨⟨1,36,21⟩,⟨-40,-49,-840⟩,⟨-29,26,140⟩,⟨-4,-37,23⟩⟩,
    ⟨⟨1,-35,-21⟩,⟨69,46,-700⟩,⟨-29,-55,-140⟩,⟨-4,33,-23⟩⟩,
    ⟨⟨1,-35,21⟩,⟨69,46,700⟩,⟨-29,-55,140⟩,⟨-4,33,23⟩⟩,
    ⟨⟨1,-52,52⟩,⟨-64,225,96⟩,⟨-23,-88,88⟩,⟨-4,-6,-101⟩⟩,
    ⟨⟨1,-52,-52⟩,⟨-64,225,-96⟩,⟨-23,-88,-88⟩,⟨-4,-6,101⟩⟩,
    ⟨⟨1,53,52⟩,⟨87,224,-184⟩,⟨-23,65,88⟩,⟨-4,2,-101⟩⟩,
    ⟨⟨1,53,-52⟩,⟨87,224,184⟩,⟨-23,65,-88⟩,⟨-4,2,101⟩⟩,
    ⟨⟨1,-20,45⟩,⟨-96,101,-40⟩,⟨-7,-74,220⟩,⟨-4,-27,-73⟩⟩,
    ⟨⟨1,-20,-45⟩,⟨-96,101,40⟩,⟨-7,-74,-220⟩,⟨-4,-27,73⟩⟩,
    ⟨⟨1,21,45⟩,⟨103,130,-180⟩,⟨-7,67,220⟩,⟨-4,23,-73⟩⟩,
    ⟨⟨1,21,-45⟩,⟨103,130,180⟩,⟨-7,67,-220⟩,⟨-4,23,73⟩⟩,
    ⟨⟨1,-41,-13⟩,⟨57,-197,436⟩,⟨-33,-38,108⟩,⟨-2,-25,-81⟩⟩,
    ⟨⟨1,-41,13⟩,⟨57,-197,-436⟩,⟨-33,-38,-108⟩,⟨-2,-25,81⟩⟩,
    ⟨⟨1,42,-13⟩,⟨57,254,436⟩,⟨-33,5,108⟩,⟨-2,23,-81⟩⟩,
    ⟨⟨1,42,13⟩,⟨57,254,-436⟩,⟨-33,5,-108⟩,⟨-2,23,81⟩⟩,
    ⟨⟨1,16,-24⟩,⟨63,152,-656⟩,⟨-32,23,-88⟩,⟨-2,-32,-59⟩⟩,
    ⟨⟨1,16,24⟩,⟨63,152,656⟩,⟨-32,23,88⟩,⟨-2,-32,59⟩⟩,
    ⟨⟨1,-15,-24⟩,⟨-31,144,744⟩,⟨-32,-55,-88⟩,⟨-2,30,-59⟩⟩,
    ⟨⟨1,-15,24⟩,⟨-31,144,-744⟩,⟨-32,-55,88⟩,⟨-2,30,59⟩⟩,
    ⟨⟨1,6,-3⟩,⟨-63,-271,296⟩,⟨-25,64,-32⟩,⟨-2,-12,-101⟩⟩,
    ⟨⟨1,6,3⟩,⟨-63,-271,-296⟩,⟨-25,64,32⟩,⟨-2,-12,101⟩⟩,
    ⟨⟨1,-5,-3⟩,⟨-63,208,296⟩,⟨-25,-89,-32⟩,⟨-2,10,-101⟩⟩,
    ⟨⟨1,-5,3⟩,⟨-63,208,-296⟩,⟨-25,-89,32⟩,⟨-2,10,101⟩⟩,
    ⟨⟨1,-38,-22⟩,⟨-75,-146,580⟩,⟨-21,49,-180⟩,⟨-2,-31,-63⟩⟩,
    ⟨⟨1,-38,22⟩,⟨-75,-146,-580⟩,⟨-21,49,180⟩,⟨-2,-31,63⟩⟩,
    ⟨⟨1,39,-22⟩,⟨96,-1,-400⟩,⟨-21,-70,-180⟩,⟨-2,29,-63⟩⟩,
    ⟨⟨1,39,22⟩,⟨96,-1,400⟩,⟨-21,-70,180⟩,⟨-2,29,63⟩⟩,
    ⟨⟨1,10,-8⟩,⟨99,-80,64⟩,⟨-19,-83,152⟩,⟨-2,-20,-91⟩⟩,
    ⟨⟨1,10,8⟩,⟨99,-80,-64⟩,⟨-19,-83,-152⟩,⟨-2,-20,91⟩⟩,
    ⟨⟨1,-9,-8⟩,⟨99,179,64⟩,⟨-19,64,152⟩,⟨-2,18,-91⟩⟩,
    ⟨⟨1,-9,8⟩,⟨99,179,-64⟩,⟨-19,64,-152⟩,⟨-2,18,91⟩⟩,
    ⟨⟨1,18,-35⟩,⟨107,0,0⟩,⟨-8,-37,280⟩,⟨-2,-36,-37⟩⟩,
    ⟨⟨1,18,35⟩,⟨107,0,0⟩,⟨-8,-37,-280⟩,⟨-2,-36,37⟩⟩,
    ⟨⟨1,-17,-35⟩,⟨-99,-136,-280⟩,⟨-8,29,280⟩,⟨-2,34,-37⟩⟩,
    ⟨⟨1,-17,35⟩,⟨-99,-136,280⟩,⟨-8,29,-280⟩,⟨-2,34,37⟩⟩,
    ⟨⟨1,34,49⟩,⟨-39,-149,764⟩,⟨-31,16,-128⟩,⟨-1,-34,-49⟩⟩,
    ⟨⟨1,34,-49⟩,⟨-39,-149,-764⟩,⟨-31,16,128⟩,⟨-1,-34,49⟩⟩,
    ⟨⟨1,-33,49⟩,⟨-39,110,764⟩,⟨-31,-47,-128⟩,⟨-1,33,-49⟩⟩,
    ⟨⟨1,-33,-49⟩,⟨-39,110,-764⟩,⟨-31,-47,128⟩,⟨-1,33,49⟩⟩,
    ⟨⟨1,28,-34⟩,⟨-93,-143,380⟩,⟨-13,64,-200⟩,⟨-1,-28,-73⟩⟩,
    ⟨⟨1,28,34⟩,⟨-93,-143,-380⟩,⟨-13,64,200⟩,⟨-1,-28,73⟩⟩,
    ⟨⟨1,-27,-34⟩,⟨-93,50,380⟩,⟨-13,-77,-200⟩,⟨-1,27,-73⟩⟩,
    ⟨⟨1,-27,34⟩,⟨-93,50,-380⟩,⟨-13,-77,200⟩,⟨-1,27,73⟩⟩,
    ⟨⟨0,1,45⟩,⟨107,98,-84⟩,⟨0,-89,168⟩,⟨0,-21,-89⟩⟩,
    ⟨⟨0,1,-45⟩,⟨107,98,84⟩,⟨0,-89,-168⟩,⟨0,-21,89⟩⟩ ]

private def table107 : ℕ := (
    (0x2340000004a120482d000000000004504300000000000000061430540015d0f05f0c0000002917038230000000000000000000000000000000000004c1113a1505036100000000000000000000623c057240000000000000000311f03f2100000000000642601d023191802c2003c050623b000000100b1000000000000000641c4000000000036341180e0522f0492a06a5c000000271300000000000431401b0d000000665000000000000240700000000000000004c160000000000000000321f057011000005a2800000000000380804f4006959000000000004631000000000000000061030552215f4a000000454400000000000000000000000000290b000000000000000050240000003407400000470003f370522c0685524b440000004317026050221f0582a000000000000000000000572f05e190601504e3304109000000000006a6500000000000631d0000003d0c0000005b3b2000004931010035000000000000000130e06620000000000005d1b03938000000605e2403e008060514f1000000d0b025230211f0000000000034320000005d5b00000000000000005452045430595704c4a000000110f11c1a300000000003c3a01412000000646202c2a369670000000000048460000000000018160000000503439370312f000000000000000000000000000000029270000000000000000000006b6af <<< 0) +
    (0x5f481391c0432b04e1a06a090000000000021120564b02c021000005c3600000000000000003228000000170010000000000000000000000000590e00000000000000002f1504d3000000000000130b0000000000000000291b0524904a1403e0804f36100000000003934040250000000000000000451602b01358200000001e060000000000000000430f0000006633054511000000000000000000005a053655d00000000000000001902000000564700000000000682e00000061260000006a3a02c2313d115000005f4c1630d0000003130000000380b0000000000000000695c000000523a0461102b0c000000340e200000000000000062320000003c3770000000000000000000000000594303e2700000000000000002e1805e2506422313000000001e170604901b060000000000000000211c0000006b511080204f1504a2d0554c05b40256292000000000000000310516645000000000002b2215e0b2000000000000000601d000000000005220000000553416519026140382e00000000000000005b4400000000000000006b4303d161634b0000004101100000674e02d090000003b102000000000000000000000d0400000000000000004c1a0583e000000483725c12000000251e00e0200000033310470605750f0000069680592e000000674706b0b100000680804f2a040330000005a1a5000005 <<< 4096) +
    (0x25110550d000000000006927000000000006246050143301a01f05000000190804f1206b0113c2a045410000001606200000270006255053160480a1000003610100000561503c2f000000000003b3442d1a100000000000000041120470200000032180684420000000000000005c4e00c090000005a590504306b66000000641f0000000000000000000004d200000004b230610700000000000000003804000000300e03e29000000000005f2b500000251d00000000000534b0000002c0a00000000000000000000000000000001c0806b4f0653410000000000501305645000000402811f1b200000370d0211902f0200000007040490f0000006943000000000005e46000000543d000000000000000000000582606324060223000004d2b2000005d3f00000033100000003017000000140033b390675b0000000000050152520a0000005e3305d5901f04100000000006a01116072220e26034200000000000000000000000003a2c000000000000000024110000005b5600000067290433f02002062470000000000068270000003c2b000000000002f1d04a3900000000000550c0000000000000000180804f1304d3710000000000301bf00000454016448000000660a00000000000521805a2400d060552603d1e000000643f00000063340000005105100000000006961200000231014644000000413b000 <<< 8192) +
    (0x2f290681b000000000000000000000000000000000000000006a6903603100000460d000000000000a062390e0000006553034172480400000000000000004d240000002800300000000003f1505a5124a1e05d5702a1c0000000000000000231a055190000006643058120612c300000000003a3000000000000000003d33000000000000000041270000002e1105f0804f45000000000006321000000322503b1b112020542103f380000000a05027110595300000000000413410000000000625c000000574900000000000000006a1d04d4424e060370903c2900000000000000000000000000000005e430000002e2a00000018140511e200000000003001100000000000000000000600e24b160000000000067220692c15a0d0000000000065640000000000000000000005e173190a0534704b0200000068001640c0340804f3e0000004515000000603d038250000002e2200000000000674000000000000630504d0f0000005b1300000043260000001b1010000000000000000000054060000006a2803b1c0302a2322d0000000000049200000000000000000371e15951000000000005d5c05b572000000000066290530a02e1d0000000000000000230e0000006134221020000005d580000000000000000000000000000000000005f330000000000000000000003a2d300000433e04a3804d36465480000 <<< 12288) +
    (0x4c2f0321d0000002b10100000000000000000000340a25945000000000003c0804f2605a3e053050000003b2314b4802503069290000002d17046180000001f0f26130200000000006a4005c500210d06615043000000000000000000000000000000000000000000000000381a05f541000000000056120000006507000000000004d2a00000000000000000000000000490e000000000002d0a0643410000000000201901f1a0534a02f03000000501200000014011000000000000000553d0370c000000000000000000000301605e470000005d3e068430000000705000000632504128000000000000000000000675a0321003a39057454602301d0806a4f058270000000000000000291f0000005c2c05e5034d41100000543a02a0a0581c034130690300000053270461b0000000000033170670d04e11160090440700000000000000000000062000221500000000000652f0000005b30243390000006b491000000000000000573c00000000000210e0000000000000000000000000000000240403e1804b370000003d230000000000000000000005b2006661007030510a2000001e1804d34163530450804f4b000000000006b2a0000002c103000005f3900000032260000000000000000400f136141000003b01159040645704324000000301d300000000003f1600000000000480c0541305c4700000 <<< 16384) +
    (0x5d0a04e21051090565400000000000302c3000004c1906144000000531e0000003a27000000000000000000000000003d1d0000000000000000662b0171304a430280e00c0306b1b000000692405f1130000058460150503f320000002e010636200000048290000000d010000000000058110381400000026060473b0453410000068620330a00000000000160804f4c0000000000000000000005c3006b53000000561c1000004b240370f1652b0513c1201a05e3f000000000002c120400302e040431e05a23000000671800000000000000000000000000000000000000000000006154200000000001a1800000000000000006b1205e0e200000000004a3d00000034240000004c0a00000000000673f000000000001d0415538000000532b0000002e060302106360049320000000000000000000001703064103695605941000000462205b43000000000000000000000000005d290510010000045260000003b0d000000362c11e0804f4e03e040614100000000000000005d25000000000004c220666505b2e0340c00a0116a5402b1400000000000000004e3a0280905f5304727000000442006816036130000003003000000581b000000000000000038110000000000000000433300000019060622d01f1c0560e100000000000000000000504a00000000000483d10000000000000006237000000 <<< 20480) +
    (0x411f01b0410000000000653b2000000000000000261805301000000472a000000502d16848000000660605c1c04c140430205f4510000000000000004e3800000000000000001716f0000000000000001d16000000573e06a15119040694010000048250463402f1f0000004e0013009000000000003d0a100000000000000000000542d0000005d440000000000000000000000000032230533704a0d0645e15a27000000000004c3a067590630e0000000000043290392a0000000000061103000001a020200700000000000131203b1e00000056260000000000000000000005e210652d000000504513405100000675c0000000000000000300a0491a0110804f280000003e12000000000006a580622f0250c00000000000530f060390000004c330000004b070000000000000000000000000000000434005b012000000000022170473c036190551d068140000002a030000004614000000684a060512000000e0013c2c000000321300000056160341cf661b0631e0000005b550590a022180390d05f3021007100000362920000000000000000000000000534c0000004105100000000000000000000000000000000000000003e3b02f2604320000000000006a25000000452b049030000000000000000654e15c09000000000000000000000403710000039070000000000000000000000000034231645a30 <<< 24576) +
    (0x2000000000000000055160000000000053290594d0665f0571110000000000484304b2f0000000000062400000000000000000000000e070000005511200000653010000000000381704b340622a0000000000000000000000000000000483b04115058280230a02c050000000000051260000000000033020695a0000005c000461d0000005e374671306a5703c21000000531b000000611e02e0c0453e000000000004e4304d090251800000000000000000000000000000003d0d000000000000000000000000005e18049300672003406f4e32040090000000000000000000000000000000592a0290a0000000000000000470104a440631c068540572e000000000000000000000100235d1a06014000000532c0120e051240000002705000000000003f36043160000005b3a0000006b650231f3000004d4c00000000000000005c170271a000000000000000060120453a00000034304000006415000000662e000000000005f1d2693615b0a0570804f46024000000000000022060000003f2a000000000006b0f0191100000000000000005338000000491f06202000000000004b28000000585504304000000402104c0d0000000000000000503302d2c0632902e20058230000004b0e000000372405a1020000000000553303f3406b0c0573020000000000000000000000000610a000000000003c1300000000 <<< 28672) +
    (0x660d0000006a491532605c2d0433800000031190000000000000000000000000000000452f0000001f021000003d34100000230c000000000005d32000000272402b1302921000000000003f1b0591705a0804f0a0000004d480503a1000000000000000670f055150000005e2d1615606b371000000000063390000001c0600000000000000000000053100654104a00047430690420000055490302401d0e0471e00000000000683f067010000005e3b200000342b10000000000640205041200000000004b1106b260000002f2d05c1400000000000620a0000000000039200000000000000000160d04d0400000000000000000000000000000000000060190362324528100000564e05309000000330700000043130000003d1a05b5a06b2805950000000302b00000000000332d00000000000000004e3e03409000000603c06304039250361e25f173664004a020000001a1010000000000180a05b1200000044150650c04921000000000000000054070000002f22000000000004d0e10000000000690010000000000534600000000000000003b1d1432700000000000000005756000000000005a390000002a050301305d22000000452c1371b10000034270511c100000614700000019010680d06a0713a2000000000000000000a0804f02000000000003e3d0000001e1400000000000250f00000000000643 <<< 32768) +
    (0x23112564a04e1b26b0904d313000002c0306234000000381c000000643e00d0700000000000000005a25051041000000000000000000000000000000403b147440670a00000068610000000000000000580e05e4811701100000000005c3700000054260332803c1e000000000002e1500000052190422b0000000000000000280703304000000673c059030453100000048146000005e0036a34100000564d200000691800000000000461600000000000000000000000000000002c2705d38065080634f0550a000000000003e1d0231302e0f05110100000251b0000003a3620000000000000004a2b0410c00000060200000005a1f000000000000000052420000003a0320e0d0000000000054310000000000000000000000000000000342105c2603606100000000005f05100000604d400000492e0665600000000000000004b19000000000001c0a0000006a5b0171110000000000000002b1f0643d000000621a038320472c02915045120684e02209000000000005901000000513e00000000000532404342000000630005b310000006902500000652e0461a04e1016109000000341204a37000000000002214000000581d000000000000000000000281f44d4000000033160000002b0a044060563c000000000000000000000000002405000000200e0543b2000003f18000000000005f50300000000000000 <<< 36864) +
    (0xa200311d00000000000000003a01300000000006a2a000000000006557267610000000000006030000000000000000500a20000000000000005e3904e4b0450900000063520000003714400000480d042240000002d10100000000003f1700000000000674b000000000004e160150904c1e0000000000000000000005e3420000000000310c0000002f13048111573b300000501b1000000000000000622303903000000000000500100000442405c2a000000400a02d1903f0e03626069640000000000046290000006a2105a320521c03d0610000000000544200000000000605900000000000000004c1d100000000000000065452502000000000000000005736149341393105824000000635f00000000000473f02d1e43c0306833000000602806655000000000000000000000080104f2f0180d0270a000000000005b0f25d4a00000000000412a000000000000000000000000006b171520701305000000423a0000001b1400000023220380e03f1405c5704d250612d041260000005b51300000541903a3123416200000000000000037033000000000000000290013d320000000000000000221a5000006b6900000059120460c0000000a0754b1e000000000000000000000000000000000000490404e4515f090000002f11000000000002a1d165520000006642062210000000000000000000002113000000 <<< 40960) +
    (0x41070140c04c1200000020080524f000000000003b0f1640a05e291160500000000000421900000000000271d037320561e2000005c030584906b3c22f2e02b120660f0000003e1b0654030000000000000002725058170000003c3415e2c3000001c070230d0000005d33000000541500000000000311800000028210000004c480000000000063380513a500000000006b3610000000000521004e0a05a090452e000000000000000000000474201f0304b0006804000000000006157200000000000000069060000004e49046090000000000000000362a14b3b000000000003401100000000006b5f100000000000000029190000003e3105c4c00000000000322002e25000000662c0600403d26013110441d0591f0000001b0e000000000006214052400000005b03000000573800000051235420c00000065160000000000000000000000000055540600d00000063170000006a450000000000000000000001004300000342e05b15000000000002a060644c00000037311551f00000000000000000000000000000000000000000000004a1c00000049080584f022210574100a0303c0f03e0000000000000523305f1a12c2500000000000281205d4203b180695010000000000463900000067660410f0322702f280000003d220000001f1805d4700000059050681a14c3420000000000541205 <<< 45056) +
    (0x504205e2b100000490a1635502c1a00000000000000004012000000371064c200000000000000000000006b450000000000000000232100000000000551e100000342f0000005e1a2000004a1d011041291200000000000000000000047390621705641168501000003b190523200000036314000002b0605a1500000048080594f0000003d0f0000005c4200a0203e0100000000000610d0654c42d25000000000000000000000000002726000000000000f0500000000000000004800f0000000000403900000050343000005f13000000270c06a630641b000000000000000000000691e01410f542b0462f0000005d3c058310000006652000000562d360160000004e232330900000045180000003a0a04c4202420000000000005b1c0280213f06000000000000000000000000004b4a04e1d33a0905119038280000006032000000000000000000000000005c34000000593d0000004b2102b1705b2d00000000000000003705149260000000000065240311500000000000000003f0d00000052440470e0000006a1e0684c000000000002f0a05f56200000422204011f13070000000000000000551b0000006762002013000000000000000000002d01345111000000000000000000002b24000000625a069341000003f2205546000000513800000000000000000000000000614a000000673100000000 <<< 49152) +
    (0x681e10000037361472d00000022080684f1000000000000000665705d26000000000003420000000000005e051000000000000000643c000000522403a020000000000058010513f0000003607f6a5a04b180631a00e0c03833000000441200000000000171015531100000614d0000002a1f400000482e01d0a00000028150000000000000000000000000041400561b0453610000024120552800000000000000004a3f03214000000341905f072000002c0d0481c000000593b000000411600000000000523d00000065001000002302f00000000001f1115c2e000000000006605000000000006231042080604f2510f200000000000000000000690a04d380262106a46000000000005b2a3000000000000000000000000020060630f000000000000000000000563e0000006010247340000004925068400000002e1f000000000000000000000000005b270000005237000000000000000000000542c11d1701b021000004e0113109000000000005d45042290645f16b15100000000003c0a100000000004a0c067580392b0000004d3a23222019050515030c0805c4f03c2e0651f1000005a58000000000000000000000000003a3410000033180000002600056140610600000000000000006b6704b22000000000003e28052160000000000000000251c000000310e269440000003904046020000 <<< 53248) +
    (0x2f010000000000000000662a034222521e03e320000005e111000000000069250390604d1905946000000655a040366000000000000000000004e200500903d1c04a4200000000000614523b270000000000057544000000000000000000000000014050312c06b1a0000005c0a00000017120000004948100000372600000000000150804f16039020000000000000000000005f3460000000000521d000000501a4632305d2a0000002f120000000000000000481024d1e200000000006b210000003e0e0573a000000554203c06344250664b047290000000000068646000000400160580310d02d1800000000000410a000000000005a33000000000005445f584a0655010000049180000003d380693bf000006b33046130340210000000000411b060013520c00000000000000005c20000000000005704300000000002a28f5b37200000000004d2df000000000000000422f00000000000000005f1e4260804f0f00000031115000006717000000231c03e0a00000062060000000000025140000005a1c30000014111000000f041000000000000000000006a6200000051342611600000000000572d029020000006752040380000000000000000000000000000000000000000000000270d0000004e2203209049001542a14d42045190242100000000000593105e1303f0700000000000651b13b0a05d3d0472f <<< 57344) +
    (0x5a03f0000051221362b20000000000000003c2600000000000420d000000610436314000000000000000056380291800000013100581f069070641601b0f2460804f490000000000033200000002e24000000000003e3000b0a200000652c16a59000000371904d330520f00000023170000005f21034041000002b03100000473d00000000000681500000000000000000000000000000004a0703b1f24e28111090424000000000000240c0481a051451622e0000003f12000000665c000000000000000056270541d1000005a0130000060380000000000000000310a00000000000000001a00100000634802b270120804f05152030000004d07034102000001f0d000000292402c1c0000000000000000603f06a2e00000000000000000000000000000005d550690e042370000005b460000000000000000443205f233201400000000000673a0000004b4106559039190000000000051163000003c310560a00000000000441f0251703a2a03f0305b060544b000000612e000000413c05c52034153000000000000000674d0000000000000000642105818000000000000000049130000004705000000331b0681d000000422c039260000000000000000000000000000000000006a2200f0805e4f200000635000000000000570c03128000000360a1100020000000000000000c020000000000000000280f1 <<< 61440) +
    (0x1d122008000000000000000412c000000504910000000000440320000000000472100000000000683000000000000000005d0c04a0b00000000000000002b2a040220533e0440c06939000000000004625037200000005f5d0000005634100000000004c290542f00000000000632604b05000000500623a17000000000004210000000000001e0140000000000000001c1506a030000000000000000000000000000000000005a3c066480650f1000002b0804f30000000592c0000001a0b0000001813061600523c0000000000000000000000000000000500f1000004c380000003418000000481d00000000000583b0000004a3e0561a16400400000000002512033140604e04209000000230305c2f00000000000000004537140160000005f0645b2b06705000000000001e112000002d0d000000000000000000000623005428127210690b06a47000000000002111061520000004c470000005128168130620805b4f000000341b16727000000000004917100000320c0000000000000000000006538055032000005915000000564202d0e12b19000000000000000000000000006b3e000000440115d410000003d25000000000005e2f0000000000000000361c100000220404b3003a0601f0b0000005c4d0441c1000000000052410000000000000000000000000000000340034b3a0662d000000000006b5e10 <<< 65536) +
    (0x400000000006526000000403206a0b100000550011c020000000000000000592f00706400000000001c18000000000000000000000000005f3d15322037011342d158080554f1000000000000000000000000000000573306442000000000000000069200270e0110d046410512a100000000000000000000624c03b1305a1700000030070441b03e2e0000006b4a0000000000066250150b200000615c00000028050483800000003020000000000000000442c00000063400000005328000000000001f14034260571020000000000000000000000000000005d2305416065320484206b07100000000004b2e00000000000594c060470000003a210680c000000675f0371a12a041190000000030120000005b390511d2240f000000000000b0804f0313f3d0000000000000000000000000000000601e4000006b570531a0493b0000000f07067120000004a3402e0d000000695b2000003c200461c02c0415c0100000000000000004e4204c09000000000002418000000391700000000000453f000000000005829000000000000000040150000000000064300330305e361632a00000000000230b0502600000000000551010000065050332f00000056530000000000059060000000000000000240804f342000005a1906a1123f1e0663905e142553614c27000000621300000000000423d0611b300000160e028 <<< 69632) +
    (0x280804f3a1000005d390000004b2b0000000000000000000005f00128060000002f0f06b341000003a3710000000000000005342022130634e06509000000241b0000000000032040501023f1d00000000000453015a1e50000059020000002c260000000000000000000000000000000550b06120000000000004914169190663c0400c04617000000574d000000000000000000000150c0000002a240160406a3c255470000003f23068341503800000021080534f00000000000421800000000000000000000041060000003b0e000000000000000000000000005848067300271c05f295604a000000000005c02037330441120000000000640b0571e00000000000625b0000004c1302c01100000000001b1a0641135101448320000004426000000673e062600000000000059400342501d050532a000000000000000000000000005b42000000000001a1900000000000543806a12000000000005d2800000000000000004b3d0302000000069573000002f0604623000000362d43a0d0170204c0b05e0f10000000000000001f080000000000000000151440000000000000003a1404a1300000000000000005a1b05c0f000000533400000029160000005136200000000005e0c066470614204e2a1680903e2100000000000492d00000057250000000000045050633c0000000000000000301f200000382204c1 <<< 73728) +
    (0x27180000003e340000004202000000000003725000000000006a0c0401f1000005630000000512d3530005a11358220000000000000000000004d14062290472b0543300000068490610b00000000000000000000000000643b02e210000004b0f0000005d1c000000660704e39009080000006423000000201c00000000000633201f170000004b2d0695d0340f100000461005942000000000004e1500902000000000000000000000533a030050000002b0d0000003e26067450562802e190130105f25000000000001b070554d26a511390b060480000003d3710000000000000000000000000000000000000000000005b4100000000000000000000067550000002c1e0000000000000000000000000048341602940000000000423b0080004f2e0412b1000000000053070000003c0205b0e00000039300000005c4a00000000000000000000000000180c0000000000000000563621a140270b0654404d1d01205000000473e0635e000000683206b161582500000051200111046817000000462705a2e000000442101907000000581a0000002b150340d03612039110000006140242330493d21e1c25e530622c00000066640000000000000000000000000030021000006b54000000000000000000000000000000000000000005d240504b00b01100000000003f04000000560f04d22100000000000000 <<< 77824) +
    (0x71cf630805a4f22c0e000000000000000000000211004916100000000005028200000615301e0b000000220510000000000000002a1900000000000440010000000000000000000000000000006a3e03d240672600000000000570300000000000000000000000000442210000000000420603429100000000003c0113813030270504d1000002f1b0000002017000000000000000040180671d00000000000000000000053150695f1000003b240460b0000006b2c0000003f110655420000000000000000000060373625805c1e02a0f15a4804e0c0090404a3200000067100000000000050021580c000000625600000000000000000000042340330f000000000004e1904b090602406b300000005d480262304d3f0644700000014065683d000000453805b5300000000000550403a2f01c00236161210b00000000000000000000000000000000000000000000001f1305e41100000000002b1b0000002c283000006a2405b5420000000000000003f3b00000000000490203628161514341d14220041040561700000000000000005c080654f05e303694a0000000e01146150661a000000534d00000032120000000000000000631f0000000000000000590b0000003c2d010063380d0442b1000000000000000000002f270000000000023180000000000000000000003d1300000000000000001b0505f44100000 <<< 81920) +
    (0xb0000006212000000000000000000000412d1000006504f5d0d0575305806000000000002201100000000000000067390332e000000000003b3a0583f05d1204c1b141002251f0000006b420634a03330000000000005434100000000003a101000002a2200000000000000000c0400e0312d080674f0641900000000000000000000000000000005f0b30000057511000003d171392e0000000000053200000000000000000000005a4422615000000000004937147070601c70000000000292800000047040664d000000681c10000000000422d0441e10000030282341446a2300000000000000003e0300000065210000000000025160602e0392703b2a2570d000000000000000048130403c000000360b1321b05b07000000000005c53000000000000000059180000000000000000544a000000635105e4e10f090000000000011001000004818000000000000000000000610125b3654d2c0422e0000003d39034031301114e0ff260900000000000570500000062070000005e1ef00000584b00000000000000005545066170000005d2006a3302a2903e0b000000530c00000000000251500000000000231d2411a1693a0000006450f4612000000000000000000000000000000000000000000000064380000003a0705f2f054030000005c41057420320d0341a44d470000004a300681200000000000591403 <<< 86016) +
    (0x4e3d01a0906703000000000005312000000550f029230000003026000000420700000000000000000000000000000004e0d0090503428200000000002f1a02b0f000000655503812000000671c03c002504c2000006a2c04522000000470b00000000000685f10000041180000000000000000000004b3203e1105a4900000056032000003b2500000062590000005314000000211705d1e06137200000000004a2104010130150422300000066620000002b1605019000000000005d34013060000000000000000541b1694c200000583d0460e00000000000000003a0804f1d000000603302f0b0360510000038290000000000000000000000301100000482605b2c30000000000000006a1f000000534406424000000000005e561000003f0c00000000000612a400000000006436142300510c000000000000000048440000005b3424c002000003b320000000000000000000000000000000000005e590000000000000000000005c06000000240b0271f0660302823100000633f0401c000000000004a4700000000000681012f170531306b380000004e3c01b0902005057190540f1000002d15000000000000000000000000005f143423c0693014c2600000046210291d04e3412409000000160f0000005a1803f1f0000005149400000000005537100000000006b1124503000000611a0000004b <<< 90112) +
    (0x4746000000431f0000000000000000473a0000005c31068630561d000000443410000000000000005810000000671900000000000000000000000000330b04a240000000000000000513d25f3f049290211a000000391405a22f2d1200000000000000000d000000002e0504e4c116090270604002361550642b10000000000000006b520360f100000431a00000000000000006412031222271704e240660900000000000341e2553f0000000000000000150f0562003201000000392d0000000000000000450b00000059360412e0000000000000000000006b6003b2820000000000000004c3c000000692b0000000000051460000005b4b0000005c0404807163180000005e0211c11100000535204236000000000003d310603e02d1c14b4003918000000292500000034111000006b2e000000000005b4700000062480680e1000005d540000005e2311e0d0560b0130804f04000000000001b0012b2604c07000000663a0000000000000000655800000021140000000000000000000000000044330000000000000000501635303000000000002f16042310000005f5903b3306a3800000000000200402c150494405a34200000000000000000000000005c070000000000000000633e000000612b00000064374250b04c0116910200000000004a46000000561900000000000500c0271e00000000000401d5000 <<< 94208) +
    (0x342c60000069210672503107046400260e000000140bf6b4b0493805732000000000000000000000502a25f3c15a16059080544f00000000000280410000000000110c0000001d18000000615d00000052220624d0000000000000000441a13601200000000003b1201f1e0070126b1905d1000000062430000000000000000290d0000000000066340443d050312572203a040000004a1a00000000000170b21c12000000362f000000000003e2c000000000000000015020000000000000000583802a200000006560000000000004e1f255090473300000000000685200000000000000005b4d0494005e270000000f0e051330000006937143050000004e46057090595500000060130000003431400000271b02306000000000006a0f00000000000000005b0b041210453b25e1d10000064140481f000000000000000000000000000000000000630205c160662f000000000000000000000191003e2a0000000000000000523802500000000000004b2904c0c03d3cf00000564905f4300000000000000005a0c000000000003101200000403413c2804b170511f2000000000000000610e00000000000000000b0501815026110000005420000000370804f06000000625d0000000000000000000006a1c0000000000000000130203224000000672303a1b0000003f3904c4400000059520692d02f2a00000 <<< 98304) +
    (0x53d000000513125a4d500000000005f2700000000000583900601100000000000000069520656131c1304633000000000004a1b000000000000000000000362e0000003e2d00000000000000005622125240000000000000000322a000000000000000000000431d00000026020593400000000000661e0000000e0b039000000000000047360403100000068221000000000000000644b0000006a4d000000000002e0804f2d11a170000005424052510120d00000000000493f0603b0000003c1510000057060000000000063440291125d1905e5a2212000000000000000003c1a03921037231000004312000000000004a110342a25d14044280601806502400000620b02e2d0312400000000000160c000000693f05e3a100000461e00000000000000000000000000000004d054000005548000000574e15209066010000000000000000000003207000000000006a2600000000000514111c0e359580000005f5a3552404e2d02e09000000431c0483f03800000000000005834000000613b2000000000000000413110f0b0332a0270200000063450130d000000000005c1901b1700000029101570704737000000000006823000000000003d153000006b4d0671e052500000000000000000000000000000000644a000000000000000000000050400000000000000000000000000644300000000000000003e2f0 <<< 102400) +
    (0x500000004e2603c0902b112000000000000000000006a4100000062360000003a230471800000000000682911f0e00000000000000004f090684603f25062100000003d1805c3a054410000004d0350000000000430b02c07065281000000000066360502f000000450f100000000000000000000000000000000000562b252310000000000049220000004a2702100000000381f01d0c0000000000000000000000000000000000006b050605a31714258320000001a130000005f5e500000150650000026220500320000000000580d03716100000000004334000000200b04d3e0330e0000000000000000602502b1a1000001c011000001f120000005e4016b3102c29000000000005b5203b2f0000004b0804f1906356000000000000000000000540430000066100000005c480693d0000000000064460443800000000000000005f02100000000005b4a0000000000064130000006b61051470431b0341f2682b100000440b0000004806600000000004d3c000000000005d0401d11300000312303200000000000000000062180553e00000000000593703a2804e250670900000000000000002617000000392c05621000000412f000000000000000000000150e0000000d0c0000004e1e0540903b0422b2001402000000290c000000634306a19067340494100000000000160b25c100000000000000000000004 <<< 106496) +
    (0x582c000000000004b0400000000000542e0440d03332000000000000000058570000000000000000000000c0b0000004c4b0343300000000000393600000044430211e00000000000696605552000000494600000000000000002926000000040300000000000514e2090601413000000413e0312e01c1b00000000000252205d5a00000019160000002d2a00000000000110e1646303c3b0605f50100100000390804f4116a5d0560144c17000000641d000000110b13c0403734f54220000000000043150623a000000000000000000000180f000000522e06003300000000005e4a00000000000321e02d200000000000000000473105b2831a0d06859000000000002712000000000000000000000665100000024060000000000000000492b03f3e05e4c30000000000612700000000000291a1000005b050692e0120b0383405646000000430e0000002d23000000000001903000000000006a3b0630c00000052480582100000000000000003d10440240000000000067330655c03f0804f3710000000000000004b140000001e0702b00100000545010000000000000000000044160000001d1c0000002d160000004b4904d2f00000000000321c0671500000000000340b4000004301024030594400000000000000005a3f05613000000200d000000381b0000005f55152050640700000000000613105d <<< 110592) +
    (0x171522000069460000001d0d0000000000065290593203d190631005c3b04a26000000450e04f0805440100000000001b1300000049230615a000000663700000000000000000000000000000006a050000003e250000002c060512f0381e000000000000000000000562a000000000004d020000000000052300420b035344000000000000000191301e00167480000001b0b0000000000063270573433b170650e05a3d04c282000004310051062523e000000000001d15000000472505f5c000000683900000000000000000000000000000006b0300000040232000002a0804f312362000000000000000 <<< 114688))

theorem rotations107 : Rotations 107 moves107 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend107 : descendTest 107 table107 108 moves107 axes107 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single107 : resolves 107 := by
  exact settle rotations107 (by decide) descend107
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The test at 109. -/

private def axes109 : List V :=
  [ ⟨2,1,-1⟩, ⟨2,1,1⟩, ⟨2,3,0⟩, ⟨4,-3,0⟩, ⟨4,-1,-1⟩,
    ⟨4,-1,1⟩, ⟨8,6,-3⟩, ⟨8,6,3⟩, ⟨13,-16,-8⟩, ⟨13,-16,8⟩,
    ⟨14,7,-1⟩, ⟨14,7,1⟩, ⟨16,-10,-1⟩, ⟨16,-10,1⟩, ⟨17,16,-8⟩,
    ⟨17,16,8⟩, ⟨20,-5,-2⟩, ⟨20,-5,2⟩, ⟨20,10,-1⟩, ⟨20,10,1⟩,
    ⟨28,-6,-3⟩, ⟨28,-6,3⟩, ⟨32,-2,-1⟩, ⟨32,-2,1⟩, ⟨32,6,-3⟩,
    ⟨32,6,3⟩, ⟨37,11,-8⟩, ⟨37,11,8⟩, ⟨37,21,-3⟩, ⟨37,21,3⟩,
    ⟨40,-10,-1⟩, ⟨40,-10,1⟩, ⟨47,-14,-7⟩, ⟨47,-14,7⟩, ⟨47,1,-8⟩,
    ⟨47,1,8⟩, ⟨53,-11,-7⟩, ⟨53,-11,7⟩, ⟨55,-25,-1⟩, ⟨55,-25,1⟩,
    ⟨55,-15,-6⟩, ⟨55,-15,6⟩, ⟨77,6,-3⟩, ⟨77,6,3⟩, ⟨85,-10,-1⟩,
    ⟨85,-10,1⟩ ]

private def moves109 : List Move :=
  [ ⟨⟨1,-33,-33⟩,⟨5,-274,-492⟩,⟨-2,-43,284⟩,⟨-13,-7,-7⟩⟩,
    ⟨⟨1,-33,33⟩,⟨5,-274,492⟩,⟨-2,-43,-284⟩,⟨-13,-7,7⟩⟩,
    ⟨⟨1,34,-33⟩,⟨-3,-320,208⟩,⟨-2,41,284⟩,⟨-13,-6,-7⟩⟩,
    ⟨⟨1,34,33⟩,⟨-3,-320,-208⟩,⟨-2,41,-284⟩,⟨-13,-6,7⟩⟩,
    ⟨⟨1,51,42⟩,⟨-6,239,620⟩,⟨-1,58,-260⟩,⟨-13,-9,-1⟩⟩,
    ⟨⟨1,51,-42⟩,⟨-6,239,-620⟩,⟨-1,58,260⟩,⟨-13,-9,1⟩⟩,
    ⟨⟨1,-50,42⟩,⟨7,304,-360⟩,⟨-1,-59,-260⟩,⟨-13,-4,-1⟩⟩,
    ⟨⟨1,-50,-42⟩,⟨7,304,360⟩,⟨-1,-59,260⟩,⟨-13,-4,1⟩⟩,
    ⟨⟨1,29,-9⟩,⟨43,-279,-60⟩,⟨-3,22,-300⟩,⟨-12,-21,-1⟩⟩,
    ⟨⟨1,29,9⟩,⟨43,-279,60⟩,⟨-3,22,300⟩,⟨-12,-21,1⟩⟩,
    ⟨⟨1,-28,-9⟩,⟨43,322,-60⟩,⟨-3,-25,-300⟩,⟨-12,9,-1⟩⟩,
    ⟨⟨1,-28,9⟩,⟨43,322,60⟩,⟨-3,-25,300⟩,⟨-12,9,1⟩⟩,
    ⟨⟨1,-9,25⟩,⟨33,248,-592⟩,⟨-18,53,204⟩,⟨-11,-10,-57⟩⟩,
    ⟨⟨1,-9,-25⟩,⟨33,248,592⟩,⟨-18,53,-204⟩,⟨-11,-10,57⟩⟩,
    ⟨⟨1,10,25⟩,⟨-15,286,388⟩,⟨-18,-71,204⟩,⟨-11,-1,-57⟩⟩,
    ⟨⟨1,10,-25⟩,⟨-15,286,-388⟩,⟨-18,-71,-204⟩,⟨-11,-1,57⟩⟩,
    ⟨⟨1,12,-17⟩,⟨54,-115,-700⟩,⟨-11,86,-140⟩,⟨-11,-23,-31⟩⟩,
    ⟨⟨1,12,17⟩,⟨54,-115,700⟩,⟨-11,86,140⟩,⟨-11,-23,31⟩⟩,
    ⟨⟨1,-11,-17⟩,⟨-43,-72,840⟩,⟨-11,-97,-140⟩,⟨-11,12,-31⟩⟩,
    ⟨⟨1,-11,17⟩,⟨-43,-72,-840⟩,⟨-11,-97,140⟩,⟨-11,12,31⟩⟩,
    ⟨⟨1,42,-39⟩,⟨59,-247,-12⟩,⟨-5,8,304⟩,⟨-11,-26,-7⟩⟩,
    ⟨⟨1,42,39⟩,⟨59,-247,12⟩,⟨-5,8,-304⟩,⟨-11,-26,7⟩⟩,
    ⟨⟨1,-41,-39⟩,⟨59,306,-12⟩,⟨-5,-13,304⟩,⟨-11,15,-7⟩⟩,
    ⟨⟨1,-41,39⟩,⟨59,306,12⟩,⟨-5,-13,-304⟩,⟨-11,15,7⟩⟩,
    ⟨⟨1,-52,15⟩,⟨51,-254,220⟩,⟨-19,7,260⟩,⟨-10,-25,-41⟩⟩,
    ⟨⟨1,-52,-15⟩,⟨51,-254,-220⟩,⟨-19,7,-260⟩,⟨-10,-25,41⟩⟩,
    ⟨⟨1,53,15⟩,⟨51,305,220⟩,⟨-19,-26,260⟩,⟨-10,15,-41⟩⟩,
    ⟨⟨1,53,-15⟩,⟨51,305,-220⟩,⟨-19,-26,-260⟩,⟨-10,15,41⟩⟩,
    ⟨⟨1,23,-26⟩,⟨57,-215,-392⟩,⟨-17,-64,224⟩,⟨-10,-12,-67⟩⟩,
    ⟨⟨1,23,26⟩,⟨57,-215,392⟩,⟨-17,-64,-224⟩,⟨-10,-12,67⟩⟩,
    ⟨⟨1,-22,-26⟩,⟨57,272,-392⟩,⟨-17,47,224⟩,⟨-10,2,-67⟩⟩,
    ⟨⟨1,-22,26⟩,⟨57,272,392⟩,⟨-17,47,-224⟩,⟨-10,2,67⟩⟩,
    ⟨⟨1,38,-4⟩,⟨59,171,-672⟩,⟨-21,74,84⟩,⟨-9,-15,-73⟩⟩,
    ⟨⟨1,38,4⟩,⟨59,171,672⟩,⟨-21,74,-84⟩,⟨-9,-15,73⟩⟩,
    ⟨⟨1,-37,-4⟩,⟨59,-112,-672⟩,⟨-21,-95,84⟩,⟨-9,6,-73⟩⟩,
    ⟨⟨1,-37,4⟩,⟨59,-112,672⟩,⟨-21,-95,-84⟩,⟨-9,6,73⟩⟩,
    ⟨⟨1,-53,24⟩,⟨21,304,-368⟩,⟨-29,11,176⟩,⟨-8,-12,-83⟩⟩,
    ⟨⟨1,-53,-24⟩,⟨21,304,368⟩,⟨-29,11,-176⟩,⟨-8,-12,83⟩⟩,
    ⟨⟨1,54,24⟩,⟨8,323,192⟩,⟨-29,-40,176⟩,⟨-8,4,-83⟩⟩,
    ⟨⟨1,54,-24⟩,⟨8,323,-192⟩,⟨-29,-40,-176⟩,⟨-8,4,83⟩⟩,
    ⟨⟨1,-10,47⟩,⟨-80,37,600⟩,⟨-7,70,-220⟩,⟨-8,-29,-49⟩⟩,
    ⟨⟨1,-10,-47⟩,⟨-80,37,-600⟩,⟨-7,70,220⟩,⟨-8,-29,49⟩⟩,
    ⟨⟨1,11,47⟩,⟨87,194,-380⟩,⟨-7,-77,-220⟩,⟨-8,21,-49⟩⟩,
    ⟨⟨1,11,-47⟩,⟨87,194,380⟩,⟨-7,-77,220⟩,⟨-8,21,49⟩⟩,
    ⟨⟨1,-26,-31⟩,⟨9,-16,920⟩,⟨-31,43,-20⟩,⟨-7,-36,-1⟩⟩,
    ⟨⟨1,-26,31⟩,⟨9,-16,-920⟩,⟨-31,43,20⟩,⟨-7,-36,1⟩⟩,
    ⟨⟨1,27,-31⟩,⟨9,25,920⟩,⟨-31,-74,-20⟩,⟨-7,29,-1⟩⟩,
    ⟨⟨1,27,31⟩,⟨9,25,-920⟩,⟨-31,-74,20⟩,⟨-7,29,1⟩⟩,
    ⟨⟨1,-27,-23⟩,⟨39,146,-788⟩,⟨-30,47,36⟩,⟨-7,-29,-57⟩⟩,
    ⟨⟨1,-27,23⟩,⟨39,146,788⟩,⟨-30,47,-36⟩,⟨-7,-29,57⟩⟩,
    ⟨⟨1,28,-23⟩,⟨-9,184,752⟩,⟨-30,-77,36⟩,⟨-7,22,-57⟩⟩,
    ⟨⟨1,28,23⟩,⟨-9,184,-752⟩,⟨-30,-77,-36⟩,⟨-7,22,57⟩⟩,
    ⟨⟨1,20,7⟩,⟨-77,-14,660⟩,⟨-13,67,-200⟩,⟨-7,-31,-49⟩⟩,
    ⟨⟨1,20,-7⟩,⟨-77,-14,-660⟩,⟨-13,67,200⟩,⟨-7,-31,49⟩⟩,
    ⟨⟨1,-19,7⟩,⟨-77,-63,660⟩,⟨-13,-80,-200⟩,⟨-7,24,-49⟩⟩,
    ⟨⟨1,-19,-7⟩,⟨-77,-63,-660⟩,⟨-13,-80,200⟩,⟨-7,24,49⟩⟩,
    ⟨⟨1,2,28⟩,⟨93,-32,-448⟩,⟨-3,103,-84⟩,⟨-7,-14,-87⟩⟩,
    ⟨⟨1,2,-28⟩,⟨93,-32,448⟩,⟨-3,103,84⟩,⟨-7,-14,87⟩⟩,
    ⟨⟨1,-1,28⟩,⟨-90,-19,532⟩,⟨-3,-106,-84⟩,⟨-7,7,-87⟩⟩,
    ⟨⟨1,-1,-28⟩,⟨-90,-19,-532⟩,⟨-3,-106,84⟩,⟨-7,7,87⟩⟩,
    ⟨⟨1,-36,45⟩,⟨13,-32,912⟩,⟨-34,25,-4⟩,⟨-5,-38,-7⟩⟩,
    ⟨⟨1,-36,-45⟩,⟨13,-32,-912⟩,⟨-34,25,4⟩,⟨-5,-38,7⟩⟩,
    ⟨⟨1,37,45⟩,⟨21,14,-908⟩,⟨-34,-59,-4⟩,⟨-5,33,-7⟩⟩,
    ⟨⟨1,37,-45⟩,⟨21,14,908⟩,⟨-34,-59,4⟩,⟨-5,33,7⟩⟩,
    ⟨⟨1,7,30⟩,⟨57,-146,620⟩,⟨-31,1,160⟩,⟨-5,-35,-41⟩⟩,
    ⟨⟨1,7,-30⟩,⟨57,-146,-620⟩,⟨-31,1,-160⟩,⟨-5,-35,41⟩⟩,
    ⟨⟨1,-6,30⟩,⟨57,203,620⟩,⟨-31,-32,160⟩,⟨-5,30,-41⟩⟩,
    ⟨⟨1,-6,-30⟩,⟨57,203,-620⟩,⟨-31,-32,-160⟩,⟨-5,30,41⟩⟩,
    ⟨⟨1,49,-29⟩,⟨93,-130,28⟩,⟨-19,-59,224⟩,⟨-5,-27,-73⟩⟩,
    ⟨⟨1,49,29⟩,⟨93,-130,-28⟩,⟨-19,-59,-224⟩,⟨-5,-27,73⟩⟩,
    ⟨⟨1,-48,-29⟩,⟨-74,-263,-252⟩,⟨-19,40,224⟩,⟨-5,22,-73⟩⟩,
    ⟨⟨1,-48,29⟩,⟨-74,-263,252⟩,⟨-19,40,-224⟩,⟨-5,22,73⟩⟩,
    ⟨⟨1,46,-46⟩,⟨-95,99,228⟩,⟨-7,-104,104⟩,⟨-5,-12,-97⟩⟩,
    ⟨⟨1,46,46⟩,⟨-95,99,-228⟩,⟨-7,-104,-104⟩,⟨-5,-12,97⟩⟩,
    ⟨⟨1,-45,-46⟩,⟨-95,-194,228⟩,⟨-7,97,104⟩,⟨-5,7,-97⟩⟩,
    ⟨⟨1,-45,46⟩,⟨-95,-194,-228⟩,⟨-7,97,-104⟩,⟨-5,7,97⟩⟩,
    ⟨⟨1,6,48⟩,⟨11,-261,528⟩,⟨-35,8,64⟩,⟨-4,-24,-83⟩⟩,
    ⟨⟨1,6,-48⟩,⟨11,-261,-528⟩,⟨-35,8,-64⟩,⟨-4,-24,83⟩⟩,
    ⟨⟨1,-5,48⟩,⟨11,272,528⟩,⟨-35,-43,64⟩,⟨-4,20,-83⟩⟩,
    ⟨⟨1,-5,-48⟩,⟨11,272,-528⟩,⟨-35,-43,-64⟩,⟨-4,20,83⟩⟩,
    ⟨⟨1,-47,44⟩,⟨64,153,-672⟩,⟨-31,40,-56⟩,⟨-4,-30,-67⟩⟩,
    ⟨⟨1,-47,-44⟩,⟨64,153,672⟩,⟨-31,40,56⟩,⟨-4,-30,67⟩⟩,
    ⟨⟨1,48,44⟩,⟨-33,160,728⟩,⟨-31,-71,-56⟩,⟨-4,26,-67⟩⟩,
    ⟨⟨1,48,-44⟩,⟨-33,160,-728⟩,⟨-31,-71,56⟩,⟨-4,26,67⟩⟩,
    ⟨⟨1,31,-3⟩,⟨-93,-158,388⟩,⟨-11,95,-76⟩,⟨-4,-15,-97⟩⟩,
    ⟨⟨1,31,3⟩,⟨-93,-158,-388⟩,⟨-11,95,76⟩,⟨-4,-15,97⟩⟩,
    ⟨⟨1,-30,-3⟩,⟨-93,65,388⟩,⟨-11,-106,-76⟩,⟨-4,11,-97⟩⟩,
    ⟨⟨1,-30,3⟩,⟨-93,65,-388⟩,⟨-11,-106,76⟩,⟨-4,11,97⟩⟩,
    ⟨⟨1,-18,35⟩,⟨-97,2,420⟩,⟨-8,35,-280⟩,⟨-4,-37,-31⟩⟩,
    ⟨⟨1,-18,-35⟩,⟨-97,2,-420⟩,⟨-8,35,280⟩,⟨-4,-37,31⟩⟩,
    ⟨⟨1,19,35⟩,⟨105,142,-140⟩,⟨-8,-43,-280⟩,⟨-4,33,-31⟩⟩,
    ⟨⟨1,19,-35⟩,⟨105,142,140⟩,⟨-8,-43,280⟩,⟨-4,33,31⟩⟩,
    ⟨⟨1,13,-36⟩,⟨-25,2,900⟩,⟨-33,7,-120⟩,⟨-3,-39,-1⟩⟩,
    ⟨⟨1,13,36⟩,⟨-25,2,-900⟩,⟨-33,7,120⟩,⟨-3,-39,1⟩⟩,
    ⟨⟨1,-12,-36⟩,⟨58,67,-780⟩,⟨-33,-40,-120⟩,⟨-3,36,-1⟩⟩,
    ⟨⟨1,-12,36⟩,⟨58,67,780⟩,⟨-33,-40,120⟩,⟨-3,36,1⟩⟩,
    ⟨⟨1,-35,-51⟩,⟨-41,18,-852⟩,⟨-31,-5,164⟩,⟨-2,-39,-7⟩⟩,
    ⟨⟨1,-35,51⟩,⟨-41,18,852⟩,⟨-31,-5,-164⟩,⟨-2,-39,7⟩⟩,
    ⟨⟨1,36,-51⟩,⟨72,85,688⟩,⟨-31,-26,164⟩,⟨-2,37,-7⟩⟩,
    ⟨⟨1,36,51⟩,⟨72,85,-688⟩,⟨-31,-26,-164⟩,⟨-2,37,7⟩⟩,
    ⟨⟨1,8,-5⟩,⟨93,-128,80⟩,⟨-24,-83,120⟩,⟨-2,-16,-99⟩⟩,
    ⟨⟨1,8,5⟩,⟨93,-128,-80⟩,⟨-24,-83,-120⟩,⟨-2,-16,99⟩⟩,
    ⟨⟨1,-7,-5⟩,⟨-69,-280,-200⟩,⟨-24,59,120⟩,⟨-2,14,-99⟩⟩,
    ⟨⟨1,-7,5⟩,⟨-69,-280,200⟩,⟨-24,59,-120⟩,⟨-2,14,99⟩⟩,
    ⟨⟨1,-40,-18⟩,⟨95,-94,252⟩,⟨-23,-61,196⟩,⟨-2,-29,-73⟩⟩,
    ⟨⟨1,-40,18⟩,⟨95,-94,-252⟩,⟨-23,-61,-196⟩,⟨-2,-29,73⟩⟩,
    ⟨⟨1,41,-18⟩,⟨-72,-227,-448⟩,⟨-23,38,196⟩,⟨-2,27,-73⟩⟩,
    ⟨⟨1,41,18⟩,⟨-72,-227,448⟩,⟨-23,38,-196⟩,⟨-2,27,73⟩⟩,
    ⟨⟨1,35,0⟩,⟨65,-232,0⟩,⟨-33,-65,0⟩,⟨0,0,-109⟩⟩,
    ⟨⟨1,-34,0⟩,⟨65,297,0⟩,⟨-33,32,0⟩,⟨0,0,-109⟩⟩ ]

private def table109 : ℕ := (
    (0xd3a0340e000000160124a47014080000000000000000000003e2f00000038220421902607000000504e00000000000330306a52000000613d300000100a00000000000000005d5b000000000004136000000302d464551675f00000000000000006362040090560c0633602e1a00000000000000006a6400000000000191714939000000664425f51000000683f035110000003b0100000000000000001f050522c0000005c4b2610f1312b20000000000000000000054070000000000024121000000000000000000000000028020000000000022150462104e3301c0a000000423c0000005a4c000000272600000000000150d046300000000000000000541810000000000490204c2d05d2b0521d0591a000000000006120000000000006b0105e090000000000000000000000000000000000003c27000000672902e0500000065100000004a4300e070682505a17300000443700000000000000004f231000004013150320621f03e390350b100000000003b3a00000000000525002a28027250000000f0d1636103e3c04b4900000000000000000000043410000000000000000575503a38000000030101311036340000001a1805a58023210000004f4d00000000000666471e1c000000323010000000000000004745016140070500b090000000000000000000002f2d06b69000000000005f5d0000000000000000 <<< 0) +
    (0x601c04f2f000000000000000000000000006a2604c2100000000000591504634063230000003c3a000000000004210000000561b000000000005554046140594d0000002f1705b32100000000006211000000342406a4403a2800a0400000000000490104f2a00c070000000000000000000000000000000672003c0902318000000541f100000401d0000000000000000000005d380000006843000000370e0531b060560653e00000000000271200000031030514a05f2d000000000000000000000000004f3e000000544a0390403c0f000000000000000033230000000000000000000005f0c050490433101c0106b5b00000000000272100a071000003b2c064350362e00000000000000001b02000000564102a1730000000000000000000000000441326658000000000004d47024140181000000028090000000000069630000006053100000000001f1e0000000000062030000005d26067050000000000000000220c000000000002d11049130000004e4003d30065010371b00000000000563305e15055460000004c0700000069290591e0000005b0a0512500000000000000000000000000000000000000000000003f080453914b200000006b1d052192611622a0f1000003a3400000000000000002f2e000000211c0241e00000000000690c000000281b0000000000000000561205849000000450504 <<< 4096) +
    (0x8000000261d05b4b054110655c0250500000000000292803c1d060071100f052161000000000000000443f000000000002f2205c011000006a2104a2d00000064430622500000049290000000000000000540b05e1a00000050390573604e030000000000000000000001f0c200000000003427000000000000000000000000003a300000000000047190661405a2b14104000000690900000058330000001312100000664105534000000000004207000000533a0000000000000000602704c010000006b0b0592803724000000492e051150463d00000000000000000000065171000005d19069221130c1000004b2b000000000005a312441a0000005708000000630400000000000000003832100000000001c0f0000005f0203f1e02d200000000000000000111000000000000311100000038131200b0000000000000000190700000000000625f026010000002b1d008020493e0530e10000000000605a1472c01e14000000580c000000423b0554d000000320404a351000000000000000000000000000000000000000000000643d06b5c0675000000045400221a0572e04f360000002824000000000000000017162652a000000511f05c0af360900000000000000005a181000000000000000000002d0704b0116803049410453200000000000661250c040000005e2903f250160f20000000000000005330000 <<< 8192) +
    (0x51010661925b0315f16000000561000000037060000006a150462f0544114b1b0382c00000000000493003d05000000000006227000000691c000000000000000065080000004f3b00000000000611f10000000000000000000000000250f2351330000052220000000c0a05d2903e21000000000000000000000000005627000000000000000000000695501b0103e180250606b2e020080332a0000002d2900000000000391755c4f1130ef000005b49000000000005e470421400000061401633400000000000441d06405000000000006752000000583a000000000004d030000004a2311e1103d0c000000000000000000000360b00000000000513100000000000000004b1a04f3a035121000003606057100650905001000000000000000000000681c0000000000000000611e15d280000004931062260240f000000522304c3306618000000592a000000000003f21055410000005b0200000000000000006b150462e00c0b03c050000000000000000000005f170454200000000000382d300000000000000000000000004706014020000000000000000231f00000000000300105f5804e380401a0524d00000000000675700000000000494503c2c00000000000000000000000000000000000012090000003b200160b300000633e00000068510370c043350332f0000006a0e00000000000000002a1 <<< 12288) +
    (0x100e0000002f23064420000004928047180671406006100000000000000000000000000000062240000000000000000513905a2a01f0d0000005f1a00000000000000003d1d00000058320563604b2d04d4c000000000001d040000002e0100000026230000006b3605f4a0000001713355090684c00000000000655900000000000632c000000500f00a03000000000004e2104906000000533805a44000000000000000000000661100000030150462503c3203b1e0603f1000005d56000000000000000029180420d00000000000412b100000351b00000000000000000000000000412500000047010140500000000000000006739329220000001e12100000000005a2d03c10000000000000000000000340610000058510493205e3e05c4d0000000000000000260a0625602e0903a2b0683706b4b0000005520053430311764e1b000000000001c190000000000000000000000000064601450d00000000000030203b0f000000000005a3d0000000000021010000006431000000000005d351321f000000000003f05000000431d02b060000000000000000560204528063490000004a190000000000036220241b00000000000000000000000000000000000050120161104c0a00000000000594006a540000005f2f000000614703914000000694f12d270660c0090804d33000000592b000000444200000 <<< 16384) +
    (0x66402000005c190000000000042060620403f1f100000000000000000000000004f4e360012000002f130670305c1736b2b00000000000473b0631400000000000511a03c0b2000005226000000553013e33000000000000000000000000004b11035190574405b1c0000000000049220280d00000039370681e00000000000580904f040000004d4300000064060000005f240200e000000000000000000000000000000000000000002d2c0642000e0100000000000520b000000000003d1905f1e000000602a100000000000000000000000000000000000432c00000000000000004f1213f1a00000000000402e04c10000000490405925036330000006b1705d1d00d03157380000004a061000005b2600000062290553b0000000000000000000006722034300500800000069140000004544000000000003901042240500a000000534f04b29000000000005818000000371c04d1506346066340000002d1f00000000000600400000000000000000000000000452a05e310493d011080693a00000000000000001a0605c410000000000000000540d00000065021230f03e2703321000000571606a12000000000000000000000000005b2f00000000000443e1000005d0123b300000000000000000690804e020000004004000000540a000000000000000053161352706a20000000 <<< 20480) +
    (0x3b0382004d1f00000062280343106b1600e00000000000004e1216520000000402f0000003d18000000563804c1100d020000005924000000432d00000000000553a0000005a260000000000000000000005e1e0000003f1b000000363204905000000000000000000000612a3000006723000000000000000000000510800000000000530b04a0715c1d0000006915047460000000000042000561e04a1d00000000000000000000000000371505a4605c3b00000000000000005003000000000002e0d0321b000000664e05823100000390804d1700000000000611816b300691223d35300000000003e280000002110000000000000f0b000000000005f0500000000000000000000055521652600000044240624102c2b107062000005b00000000000006308041230573f05f32000000691b000000000000000000000000000000000000642c000000611100000000000671f2250d1420e0000005d20000000000005145000000470b04914000000542700000000000522b04e29000000000004c4b0341c0000005938000000000003b1802e030000006a06000000130503d161373604c000451a00000059290000003833000000000005434061270362400000068221000005b3100000057090000002d2101d0f0000004a2b06a0b0000006516100000523a0130d25e0200000000000492f00000050150463c0000000 <<< 24576) +
    (0x2c1214a2f0000000000000000443101d08000000330a02b1e00000000000553e250340666032921000000695b0261a00702000000583d100000490f04d4000000000000000000000000000000000000000000391810000000000644e000000563a0000006c0806c1f06c0206c0d06c2806c3536c0026c0506c2b06c6406c6926c3006c2e06c2226c3f06c6706c5306c5106c3a06c1726c2d06c3806c4106c4206c2406c1c06c0e06c6b06c4c06c4b36c5e06c5926c0a26c2006c4706c1406c3306c4906c0726c6046c12f6c4f26c1906c5606c1a06c5b06c6306c1006c4406c5d26c2706c3c36c3706c55000000000000000000000000000000062000000002a0d9000005811000000682104d3600000000000000003b050390f000000000005c0900000000000000004019f4f27000000531ff00000540303c1504622065451564a00000000000491d0000000000035280000002e0a05f0703013f0000050420000000000066173603315a250000003e2c06a1b0000005127000000000006654045000000005f19000000000004f3c13e1c0470d04b1400000000000000002c250000005d13100000000000000000000562a0000006a05000000000000000000000000003716000000683106429049340000005a411532f00000000000430901b100000000000000000320700e0220000061222580a163 <<< 28672) +
    (0x320e0000000000000000552200000000000000005c2504704052140413115f2000000049260000000000000000000003c2800000000000372c000000000003502000000611a0000005d2504e0b15f2102e1905a1f14031000000000006800200000170c100000362c0320f400000000000000000000000003402058072000006b090574d03c290521504604000000000000000000000000000000000000632a000000000000000065391492700000000000423e04a4400000000000000003a120542205111000000671d0000004b100000003e32300000000003c0a15b1d000000280c06000166033501a03518000000473a0621405227000000000004e04000000000000000000000543000000064070000000000038370000005e240681f0000002e1305745000000000000000000000492305d1714c430000000000059090000000000000000210e000000000006b2a0000004140000000554c00000000000590c0520e00000045411260003913133040000000000000000200a0653d0000000000000000605b2433b000000231a000000000000000000000000006a5c00000018070000000000000000675104e360000000000000000493f02b1c0635f0080302825000000572f04b3530000000000000001e150462c03110000000696816a0c0420400000000000231105f53000000150004637025163625d0000 <<< 32768) +
    (0x422b000000382406749000000650b000000613024b26000000000001b1a0000003c2f00000000000000003f17238070000000000000000000004a1f00000000000560000000000000664706414000000000006b23000000501d0000000000063310372b03b0c04c2500000068180592700000000000000000000053400000005f0b0610223311044210431b05c0505449000000000004e3412c0905b131280e00000000000000000000000000000005f230562405c30000000270e05802000000100704d2b0000002c0000000000000000000000000000543d0000004320051290651c0410c26213000000672e00000000000610b100000391b0000004b1720000000000361f04508000000000000000000000000004f4905a3a0000003f150534606b1800000000000000006805033320421300000000000000002a1505746055370000000000000000453a000000280000000022071000000000026080000003e350610c11b0b0402d121030000000000000000000004f4a100000000006a6305e5a0695d30000000000660f43830f241d000000503d0321920000064490000001e1611104000000000005852000000000004d2f000000000000000064390000006a09000000511000000000000671c000000611b0690014f0b10000000000574c0160cf4b440590725a1e0622a000000423f02f1903b120000000000 <<< 36864) +
    (0x521c0000002f0500e06051320000000000000000000004f221631f05d2a06b0000000067280581a04b4303d2704d2d00000000000000006020000000000006511000000350a35e080000000000000000000004436054190411310000000000150c046310000000000000000490300000000000682403e381575604e430261504633000000533704006000000000000000000000000005b3e100000310805438000000211300500000000000002e10000000251910000000000000000000017022000000000000000000003b1a02a220690f0646200000000000605f0000004a0c0453401f0a0664c0563d0000006b59000000492c00000000000000005c500291c00000000000670605f4c00000019031594b165500340901d120000000000055240692c05c45000000533324e001000003029000000000006342000000000005b39000000260500000000000000003f0e40000000000000006a56000000110c0000000000000000471e03a140000003c1a000000000000000049200603702e2a000000220a14016100000000000000000000200700000000000000006a3a0000000000068410000000000000000180f0441e110000362800000000000000000000000000000002d163561505d46053350000003309000000622f0000004e0c05e12000000580503e0325b5514d1c0512300000000000 <<< 40960) +
    (0x1f1101b0000000000000240600000064040000005c4e14c03000000130f1593a00000069540441c0000000000000000000000000000000000005130000000332b1000003d0d00000066522000004a2215a4900000000000613b0000000000000000000004a0a158131000005d5404d2601b09000000692e065182000000000000000500400000042170060010000000000572802d1d0000000000000000000002b10000000310e200000000005e40000000000003f230523c05a35000000000006b47045140624e037020391f100000322510000000000490d00000021200311b000000000000000000000000000000000000686012004000000630f000000000002b021250a055450120613c36000000230011c15046380000000000000000411105a510523e1000000000000000180900000057340261e03b3206a5f000000674b00000000000422e0000000000000000000004f2c05d58129170000004d490640c00000000000340405f2a03d2310000000000000000000000000000006a1e0641a0442c0000003f0605a290000004c390520316024159001474005c140000004a320660a03710000000000000000000000681614f30000000000000000050210000003a2f00000000000621d000000551220000057430000000000000000270c0000004918000000000000e09000000000005a1610 <<< 45056) +
    (0xd0441804f0e05f3c00000000000380b00000000000290601d1a0000003b3702c050473f021140000000000000000614800000000000000005e390231210000000000541c0000002e29068330000002c0f0000000000000000351753c2a0565105b200000004f150462603e36000000000000000000000530000000000000000003a0b00000000000672420000000000000000d0905c06100000000006b100614200000041030644c000000000005945000000000000000031181481f0631a00504000000635d0644f04c40000000563b0593d100000000000000000000000000000000000000000000022110000000000045312330b0553f0000004737014000000002d1210000028210685b02a1e1666120000006020000004a2e05e5300000000000391906a0d0000002517100000261b04304000000503500000000000000001c08000000480f00000000000500200000000000571e000000000000000044251000004b1d00e0b06a300674e0000000000000000000000000000000000006119100000430000000000000000003d3410000000000380800000000000331b058221201005f0404d16000000652705d3b0361505b460000002f0d03e2902c2a055530000000000062400681210000000000494805f47043140370b03e1910000000000633500000039161210802c290614110000000000572706b2f00000000 <<< 49152) +
    (0x5a400000000000033070000000000000000552f000000000000000000000652415817100000000004d1a03d121000000000041340000000000000000000005205000000190d23721000000000005d030000004e47060140682603f000000000000000000000005f1c05a220000006b2906630200000000000000000000630a0322c000000433804a080483b0512b0451001e0f1000005706000000000005e4a0291900000000000000006711052381622c000000000000000000000500e0000000000000000000000000000000351a0000005a45100000430d03a1e0550801d0502e00000000000003d32000000402b0000001712100000603e2311504624000000000004e2006a360000005c56000000655800000048060684d0000000a0202622000000371f00000043210534703f140440805c31000000000005a3b000000000000000000000000006a180000004c2b000000641c0590200000000000000000000000000000002d000410d000000270f0391a051280000000000056250690505e2300000000000000000000000000000004b1611006000000600b363130000004f480672f0553d00000035341000002b25000000625b000000322700000000000000000000000000110306b66000000695301609000000000004a400422305834100000652f04d13000000563001f00000000000000000054500000005d0 <<< 53248) +
    (0x61332574a000000390ef401803b0400000030121000005b2535c0800000000000504300000000000000003e2d1000000000000000630006b1b03d150462304f260000005e07034280000000000000000481d04c360531e000000591106820000000000000000064450000000000036080611c0431004c2000000047340591400d0400000000000642a13f2410000000000000005d0a1000006223000000511e04f2e000000571b000000453310000000000170f10000000000000004b0025f2905b18000000000006903000000000000000000000000002c07067122484106a27000000000000000000000523013c3b0000003938023050402805e44000000000004f1f000000602c1000000000000000000001b0d000000000006938000000000006a42066090000003a270000000000000000310a000000352a00000000000654a03c001000005857000000000004d0e0000006333013022522100000050370000000000000000482405b07000000471c02e14054161000005c1103f3e0000001b11000000512600000000000683000f020000006b0504e3c1000003e1d0623b05c1324b150460d060222000000000000000000003616039200000006754300000000002d252522f0440004c1f00000000000590a10000064280000005e19000000420900000000000572a00000000000000004834 <<< 57344) +
    (0x30700000000000560f000000120b2000005a1a06b380000000000000000000000000067000691105d320482a0351e00000000000000000000040260000003c2500000000000000006144f180400000000000000000000000000000000000000000390c10000000000000000000000000531002e250411e0695605a4202203000000000003b170000004e09000000000006632f3c07162450000005c2d000000301c03421000000000005500027190650e1000005e370481a0614a1000002804000000583e000000000006a4d00000000000472b014120515004535000000000004b0c05a3e0680f0563c0000005d500000001f0b000000271504632000000000000000000000674c024190000006a59000000000005336000000000000000064630291d02013040070615f00000000000040002b22000000000004e4200000000000482c02e11031090000005439100000000000000017031000003a1a00000000000320d4190b0000005e57000000281306b2c0000005b10000000000000000031260000003d21000000000003a1c00000058370542b100000614d0623800000000000040206844000000471604114000000000000000035002530702f1f0513f000000000000000000000000004808000000661b0000005d430000004b0f00000000000000004f2402322f6616f0000000000000002b0d05503f000002f0a0 <<< 61440) +
    (0x370000002c0e25200057510000003a0a000000654c000000000005944000000000004e150462704b4a119020000003c1b03f0f0682c05e4c0000002e2b0594a13a150461e0670700000030280401710000000000000000000000000645000000000000100c0000000000060360000002705000000523305d450000000000000000000000000048200624205b3834f00155251000000000000000000001d13000000350900000000000000006a570230a100000381c0000000000045270000000000000000252102a1a00000000000000000000000000000001f0700000037180633d0520c0000006513100000000006a4f0513b068341000000000000000000002d0315847014110000004d230602e04b0505c48008000000005e5400000033172000003f300560b0410f043280000000000000000665b200000000005d41000000000006b12000000000000000066350524f0000000000000000000000000000000540c100000230e0100801a070000003e2600000000000442af4a29043240000000000000000000005f3104c15062460000005918056160500b039000483d0000002c1f1000005a2f0000006402060050361c0683a0000000000000000322100000000000302200000053090643605e430582c0000004e161514d04728055140200c0000003a0202f1d000000000000000000000000004b3f000000000006 <<< 65536) +
    (0x5d5c12e2100000000000000004e062311e00000017040000000000000000000005a57061510000005c370231d0290a0000002702000000353203d3900000000000684b2000000000000000655f0000000000000000481005345147080181402a132000002c0c13a24000000000000000040000580f0551b000000624d0674300000000000000006b3f0000005b0602205000000612c4000003a2605e4500000063320000000000000000130310000066080000000000041280000004c0e04e1f000000595705d1100000000000300a06a430000002e150461c0000000000000000482501b0c054172644a000000000000000000000000003d002000005321000000683800000050360000000000000000342a0191806b2500000000000500706533f4336060090000004b380000005405000000471205b140000000000000000000005820034221000004d44000000000001b0f00000000000000003f100403b0672601d0c0572d00000000000480a04e1900000000000692b000000000005e000621603c030000005c1f0000000000000000312f000000522800000000000000000000000000000000000000000000005c0710000000000000000000000000631b035161551c060420693303119000000000002f290000003c2b000000000005b2100c0906b110000005f3900000041021662400000000000481e0221213e <<< 69632) +
    (0x1a0b00000022061660e0000000000038310000002b15056460431306448000000000000000000000412d03319000000453b02102000000000000000000000100405e5b000000685d1513d0290004e4a16b6305536000000610d2000000000062530000004a1310000000000430203630000000450b02b09000000654002911039260504701406056190000000000000000000002e0f0675c000000201f000000000005f3501a1706a4805854000000000004d040000003f3a0000002c22000000693c20000000000614f100000000000000024000331d000000000005a0c1000000000000000180b03a1d06a2c00000000000542a0000005e560000000000000000000005306000000000005d4200000000000694403c210000002812000000000000000004030000004f2500000000000513e04809000000614c0000000000059370000005a10030260661a0000004b0e000000000000000034001320c00000041150461602e1f0000006239065640000003d0f057410686306758000000241504d4600a06100000000004f3f06434000000000000000038040000001811000000554a02a1610000061531000006b5a00000000000362f0000000000000000504803b2d03223000000000004231000000000000000000000000005e0c0272001c00044121000000000000000000001a02029090000 <<< 73728) +
    (0x280500000000000342000000000000000003c061390d00000000000634506957000000311c0583f000000000006b4d00000000000000002303054000521000b0a1000004e3510000032110000005b1210000000000000000000000000623104521000000421b03c2e00000000000511d0691804c240000003e171592600000060021544800000000000000004b1f000000380606a230372a02d09000000000005d05000000000003b0d05240200000290e05e0b0641506646000000000000000057000000000000000000540e200000686601b150644606a3d03903000000000003329000000000000000000000000004423000000584e300000413f14d3000000000000000000000000000000005f4801c06000000361205c5204a3a0000000000060351420b02c181000000000000000000000000000000502e0630d0000005605026100000002a000201701e080000002524000000512c03b220000000000000000622005d1a05e110000000000000000000004b37000000000000000000000000000000052251000006b3300000068061552803d1e0400b04816000000000005b080000004e1d0000002f270000006556047030341400000000000672bf440f10000060391000004c3e0000000d00059430000003004019131000001e171000000000000000000003e3404c2f0000000000059520270800000000000241c <<< 77824) +
    (0xb4602b110300e05c540000005b35000000000000601100000676602d150684600e05065220000000000025100000005c2e0663d05e3b0571c000000000006112145171000000000000000000000000062540534800000000000340d0000003f0a000000392b15831000000362604d28000000421f06a410000000000000000000000000000000000004a020000005a4e0000000806000000211a000000511903301000000000004b3000000000000615510000000000000006a350000005040037050440202b200000000000000000000000000000000000005722000000684800000000000000002408000000000005d3d100000000005a5314c190676302d0a0592e0000003e12338290470f0321400000017061653b05e4f01e1b000000000001d1104327000000000000100100000381003f2a0581d000000602904d0800000000000000000000000000000000000000000000006219000000000006b0305a050641e200000150e048460000005f27000000663a043320554f05721000000300d200000511602c1b000000000005c2214406000000352f00000053131680a3000004b250000000000000000413d00000036000000005c2c0271800000000000411f2000003b1605a430000005e3600000000000000002f2504f090604a36732000000472a014130650f000000000000000000000481b0000000000000000 <<< 81920) +
    (0x411a000000170b1370d05b4a0000000000000000000002a191541004f38048450000003a200524c068500120805f590000000000000000675600000000000623e000000250403d2c0000000000000000000006a0f0221f0261c00000000000470701403000000000000000031010000000000043340655d06160f240a04f2d01808000000000000000000000000000000055441523f06a5e000000640df3b330000005c581311a0563404d4801d15046390000005b51021040630e000000000000000000000432e02a020000000000000000664b0000002817000000000004011000000271e0000006861600000000000000012071000002301100000000003c37000000530300000000000000000000000000000000000056430670a0000003610000000000004e300350406b1e0270d00f0900000048180474105d140000000000000000621c04a330651a00000000000000003c2310000061242551315b290442d1000005020000000000006916f000000000000000000005e2a04c3803b2f000000590113f0700000000000000005729000000000000000000000510404c26000000381f059131533c000000421603e2300000000000000004b0a200000692f0480d00000000000613a05f40000000000000000000000634e0000003703000000000002c1d00000000000641801a090332500000000000451506 <<< 86016) +
    (0x45181000004b4000000000000100304e0e0290705835100000432304d120000000000000000000001d1b0000002d05057300625a06a66068530390b01f01000000000002b2415e3c0322603a3700000000000000000000000000670c4000000000000000442800000000000431c0000000000000000362306a550634803a0f00000000000000000000000000000005f2e06047038140251b0000005a3c00000017110000002b0702c270000004c0b065311321e2594104a180000000000000000694e1000005d34320010000003e05000000570205013000000000005352000000200d0582d00000031220504d04b3e03c240402700000000000341e05e4206b390000005a1b0482b0000003b02000000000006910000000000005c32000000130b1000000000000000643700000000000000006044100000620700000000000000005515046280000005209000000000000000067010560e04f16100000190402e1d00000000000682b0471305a140000001b0e01d0d0000000000000000000000000065320000003d0305d1f00000066260480b0000000000063160000003522100000000000000000000302f000000000000000000000522904f190423603f1100000000000562d000000510706b240540405821060080000004d450000005e0100000000000000004b390413b00000000000332e0000000000000 <<< 90112) +
    (0x4f1000000000000000005c3e0120130000000000696506a510000000000000000282701f190624a0000004020000000000005c3f000000443c000000634a00000000000412000000057530484202a0500000000000615812e0706a5004d0c0553304f110000006964022172292700000000000000005b3700000000000000001e19200000000000000039350150a0461a01c030672d00000013011000000000000000000003a09000000000005e0e000000000003025200000692600000000000000004f470611401e0e00000000000000006b28000000483a000000190c000000000003d133000006525057070530505f1d06631000000000000000000000512a0000000000044100332c1423800000000000362105d02040340000004b0805b220000003f01000000552e0620a000000000004c1a000000000005917100000000000000000000000002d1806034f3902100000371204c30000000630c0594e3000005e48000000000000000000000000001f08000000686704a3b0413e01c070261100000020160000000000057050000005c53000000502f00000000000540f06b3d000000000000000000000000002a0103328000000644701b14045230000000000000000430b05b5a00000017090000000000000000642f05d0c00000000000000000000054510000000000060480000000000021150463f0000 <<< 94208) +
    (0x6d1206d0906d0e06d1e00000044070690a10000000000621802d1b00000048470140e0352e038110000000000000000000005e270511700000000000000006a030403d0000005a040554e00000000000651e04b24056210663b0000004232052131300c0000004c0800000036010591d000000000000000000000000000000000000000005c23100000000003f2b100000602800000000000581e000000000004d070371a0000006b1c0481305c2605a0a0000000000000000670403e0800000000000000005632068290000005218000000000000000000000000004439000000230c00000000000000004a2002b0f0000000000000000640104e4102d1003d3103a350000006117f50250000000000000000554705e1406303000000434206350000000655b000000000000904040322000003a0705648031210524b0252300000028150461101a12000000000002b0a0000000000000000000001f021000003f0c100000000005d0e000000342c05443000000261606b6100000000000000000000018010382f06858100000000004d3c00000000000000006637000000000004f450000001d1c05752000000383502b050662d222162543331d030000000000048430000002f070000005e0f05b3600000000000000000000000000302404c0c000000453c0615913b090471a0140a000000000000000000000000000000 <<< 98304) +
    (0x2308000000605d36258030060000004d34000000685f00000000000281e0000003313400000000000000000000552c00000064530000005b0f20b01200000000000000000000574f00000020180000000000000000000004a3d100000000001b050510c0403900000047420151404a1230000000000211f06b480000002d22000000000002a0906541215060504600000000000000005e350000003826000000000000000000000604f100000440b000000000000000000000000002e0e000000430303f3b02401000000331c01b1700000000000683c1635300000000000000005b0c03730000000571904c04029100675d05954000000000000000000000000000000048110000004f06200000624c00000066430590f0000000000000000290b05c36000000000003c390000000000000000221d02a12100000541b000000311f147090191406b3e06051000000000004001000000000003a25000000160402d0c02602000000694b100000000002f2105a5603533000000655e053440000006d3d06d5406d3006d0606d3a06d2506d4806d0b06d4e06d3f06d4206d0206d1606d1906d6406d2006d1b06d4a06d2806d2f06d5f06d5d06d1c06d6906d3406d4106d3706d4506d5806d5006d2c06d4d06d0406d6706d1506d4606d5a06d0106d0c06d5606d2706d2a06d2206d6006d5206d3206d1006d6306d6a06d380 <<< 102400) +
    (0x2206a610413200000000000190103a060000005c0e05543000000000004c3c02a0a00000068591000003f0d000000342d06737000000000000000000000000000000000000000005f5e0584806b520000004d3b0000005d5a00000000000241f157120340f00000043190000003203300000613c100000665f04036000000514e044050000003e2e000000281a026060302c0000000000017011000004b47014090000000000000000000000000000000211d000000392200000000000690d0110a06454000000000000000000000000002b2a0000004832000000000003d1001c180646115b2d20000053420000000000000000000000000000000000005e3f000000625700000000000542003506169370000006738000000000006b4a0000001505046010000001f12100000000004e1a03b2b000000000005850041241000005d4d00000000000292303116200000440d200000260b02e0800f0e000000000006948060552514000000000000000000000000000470e033140392900000000000000004b3100000000000160615b530000002b2104c180000005c3d2592f00000000000572304502142270250800000000000653a0000006663000000000003605000000000002d0b0000000000000000000001e1a03e131000006a3401c1105e4e00d0c03a11024030452e04837000000000002b270673e0000001d1700 <<< 106496) +
    (0x6000000603850000000000000003b2306906100000000004e1c000000532500000000000000006a650000004938029020000000000000000423d0302b0000001d0a0000001f0400000000000000002e1b025121674400000000000633700000018171693f0000003a0102315046200560d0000000000000000000000000000000341100000000000000005c4a14f3305406000000522d100000000000000040080000005b4c0600f25f5005958400000000005c4906934f4b040000002a1b0503b000000000004c23000000410e1594701410024210000005f5400000000000560a000000000000000000000000006b4f02c03008010623d042280000000000000000520d2391c00000000000000001f060000003e3013618065121665a000000612e04427000000000000000000000000003217100000673f34937000000000001a050000000000022080552d100000564f000000000000000000000000000000000000685e00000000000000002a2706452200000000001d16063580000000a0114d3505a0f000000452f04038131060615d100000510d00000032131000003b110291e00000000000000000000020190240214b3df0000046420000006b6a056490000002617031200392f04e450000000000029150461000000000000524a009050000001a130000001e020655a100000000000000000000000006250025 <<< 110592) +
    (0x4e4d0000006a69000000000004a49022210323102e2d00000063600000000e0d00000047440171401f1c0535005e5d00000000000020100b08000000000001211000000424100000000000000003e3d0000002a29000000000005754000000000000000000000000003635026250000001a19000000070403b3806665000000000000000036290000000000033080000000000066490000003f0300000000000382535b5400000000000640b000000684004e0d0000000000000000603056b3a01001000000512200000000000190f153340000000000000000000000000000000000004b270622e05804000000000004d1d0441f0000002d17100000571505c46000000422a05f120210703d3c1000000000000000351c00000049150460b00000000000000005c2003b190000005527000000000005f3306309000000000000000000000240d0000004c4a05b010652c15939000000000000000013040601103c1624e280430e05045000000671e0681b02f030532b10000000000412200000000000000000000000000563f06b0600000000000313000000000000400a00000049160000001813100000450f0512d0000002f2603c1e05843000000000004d3e000000000005e100000004b360310400000000000662b00d010000005d1b06a33000000000000000000000622100000047020351405b09055290645 <<< 114688) +
    (0x6d6c000000000006210000000000000000000000401c0514b067210370f047140653f1584d0000005d39000000000005e2d03b28035240000003003100000000002e1706b44000000551f0261200000000000684203d090000000000022180000004e2a000000000005b33000000531a0605700a050000000000000000000000d0700000000000480100000000000000006012300000000000000000000421e05349065230350d045168673d05a4f0000005f3b000000000005c2f0392a037260000003201000000000002c1506946000000571d02410000000000006a4003f0b00000000000201a0000004c28000000000005931000000511806255008070000000000000000000000f05000000000004a030000005a59 <<< 118784))

theorem rotations109 : Rotations 109 moves109 :=
  ⟨by decide,by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 8000 in
theorem descend109 : descendTest 109 table109 108 moves109 axes109 := by
  unfold descendTest
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem single109 : resolves 109 := by
  exact settle rotations109 (by decide) descend109
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Heptagonal

/-
Checking the six progressions by shifting bit masks

Write the square-completed target as 210n + c with c one of
79, 109, 121, 151, 169 and 211. The two coefficients a and b are
the positive representatives up to sign of u mod 10 and w mod 14.
For c = 211 the octagonal and nonagonal indices are nonnegative.
-/

namespace Wave

private def idx (r : Bool) (i : ℕ) : ℤ :=
  if r then i else if i%2=0 then -((i/2:ℕ):ℤ) else ((i/2+1:ℕ):ℤ)

private def first (r : Bool) (i : ℕ) : ℕ :=
  if r then i*(3*i-2) else
  let t := i/2
  if i%2=0 then t*(3*t+2) else (t+1)*(3*t+1)

private def width (r : Bool) (i : ℕ) : ℕ :=
  if r then 6*i+1 else if i%2=0 then i+1 else 2*i+2

theorem step (r : Bool) (i : ℕ) : first r (i+1)=first r i+width r i := by
  cases r
  · by_cases h : i%2=0
    · have he : i=2*(i/2) := by omega
      generalize ht : i/2=t at *
      subst i
      simp [first,width,show (2*t+1)/2=t by omega,show (2*t+1)%2=1 by omega]
      ring
    · have he : i=2*(i/2)+1 := by omega
      generalize ht : i/2=t at *
      subst i
      simp [first,width,show (2*t+1+1)/2=t+1 by omega,show (2*t+1)%2=1 by omega,
        show (2*t+1+1)%2=0 by omega,show (2*t+1)/2=t by omega]
      ring
  · cases i with
    | zero => decide
    | succ i =>
      simp only [first,width,↓reduceIte]
      rw [show 3*(i+1+1)-2=3*i+4 by omega,show 3*(i+1)-2=3*i+1 by omega]
      ring

theorem mono (r : Bool) : Monotone (first r) :=
  monotone_nat_of_le_succ (fun x => by rw [step];omega)

private def two (b : ℕ) (x : ℤ) := ((x*(7*x-b)).toNat)/2
private def three (a : ℕ) (x : ℤ) := ((x*(5*x-a)).toNat)/2

private def Has (r : Bool) (a b n : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ z : ℤ, first r x + two b (idx r y) + three a z=n

/-- Each set bit has a witness. Cutting off the high bits at any stage is sound. -/
theorem sweep {r : Bool} {a m b s i x j d : ℕ} :
    let W := first r
    let Y := fun y : ℕ => two m (idx r y)
    let Z := three a
    let gap := width r
    let low := fun r : ℕ => (1 <<< r)-1
    let T : ℕ → ℕ := Nat.rec 0 (fun l t => t ||| (1 <<< Y l))
    let P : ℕ → ℕ := Nat.rec 0 (fun l t =>
      t ||| ((T (x+1) <<< Z l) ||| (T (x+1) <<< Z (-(l:ℤ)))))
    let A := P (j+1) &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> gap (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (gap (b+r))
      (decide (r<s) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, W (b+s)≤n → n<W (b+i) →
      Has r a m n := by
  intro W Y Z gap low T P A B ok
  have ht (l n : ℕ) (h : (T l).testBit n) : ∃ y : ℕ, Y y=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< Y l) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨l,by omega⟩
  have hz (z : ℤ) (n : ℕ) (h : (T (x+1) <<< Z z).testBit n) :
      ∃ y : ℕ, ∃ v : ℤ, Y y+Z v=n := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨y,hy⟩ := ht (x+1) (n-Z z) h.2
    exact ⟨y,z,by omega⟩
  have hP (l n : ℕ) (h : (P l).testBit n) : ∃ y : ℕ, ∃ v : ℤ, Y y+Z v=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show P (l+1)=P l ||| ((T (x+1) <<< Z l) ||| (T (x+1) <<< Z (-(l:ℤ)))) from rfl,
        Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
      rcases h with h|h|h
      · exact ih h
      · exact hz l n h
      · exact hz (-(l:ℤ)) n h
  have ha {n : ℕ} (h : A.testBit n) (t : ℕ) :
      ∃ u y : ℕ, ∃ v : ℤ, W u+Y y+Z v=W t+n := by
    rw [show A=P (j+1) &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨y,z,he⟩ := hP (j+1) n h.1
    exact ⟨t,y,z,by omega⟩
  have step (t : ℕ) : W (t+1)=W t+gap t := step r t
  have hB {l n : ℕ} (h : (B l).testBit n) :
      ∃ u y : ℕ, ∃ v : ℤ, W u+Y y+Z v=W (b+l)+n := by
    induction l generalizing n with
    | zero => exact ha h b
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> gap (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ha h _
      obtain ⟨t,y,z,e⟩ := ih h
      exact ⟨t,y,z,by rw [← Nat.add_assoc b l 1,step];omega⟩
  have hm : Monotone W := mono r
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := hm (show b+0≤b+s by omega)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<s) ||
        (low (gap (b+i)) &&& B i) == low (gap (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<W (b+i)
    · exact ih hc.2 n hn hi
    have hs : ¬i<s := by
      intro g
      have := hm (show b+(i+1)≤b+s by omega)
      omega
    let r := n-W (b+i)
    have hr : r < gap (b+i) := by
      rw [← Nat.add_assoc b i 1,step] at he
      unfold r
      omega
    have low_bit : (low (gap (b+i))).testBit r = true := by
      rw [show low (gap (b+i))=(1 <<< gap (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hr
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hs)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    obtain ⟨t,y,z,e⟩ := hB eq
    exact ⟨t,y,z,by rw [e];unfold r;omega⟩

/- Identities converting the shifted sums to the diagonal equation. -/

theorem first_eq (r : Bool) (i : ℕ) :
    (first r i:ℤ)=idx r i*(3*idx r i-2) := by
  cases r
  · simp only [first,idx,Bool.false_eq_true,↓reduceIte]
    split <;> push_cast <;> ring
  · simp only [first,idx,↓reduceIte]
    by_cases h : i=0
    · subst i;decide
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring

theorem half {d a : ℕ} (h : a≤d) (hd : d%2=1) (ha : a%2=1) (t : ℤ) :
    2*(((t*(d*t-a)).toNat/2:ℕ):ℤ)=t*(d*t-a) := by
  have h₀ : 0≤t*(d*t-a) := by
    by_cases ht : t≤0
    · exact mul_nonneg_of_nonpos_of_nonpos ht
        (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans (by positivity)))
    have : (d:ℤ)≤d*t := le_mul_of_one_le_right (by positivity) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have hh : t*(d*t-a)%2=0 := by
    have hd' : (d:ℤ)%2=1 := by exact_mod_cast hd
    have ha' : (a:ℤ)%2=1 := by exact_mod_cast ha
    rw [Int.mul_emod,Int.sub_emod,Int.mul_emod (d:ℤ) t,hd',ha']
    rcases (show t%2=0 ∨ t%2=1 by omega) with hh|hh <;> rw [hh] <;> decide
  omega

theorem completed {r : Bool} {a b n c : ℕ}
    (ha : a≤5) (ha' : a%2=1) (hb : b≤7) (hb' : b%2=1)
    (hc : 21*a^2+280+15*b^2=4*c) (h : Has r a b n) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=4*(210*n+c) ∧ u%2=1 := by
  obtain ⟨x,y,z,he⟩ := h
  have H : (first r x:ℤ)+two b (idx r y)+three a z=n := by exact_mod_cast he
  have C : 21*(a:ℤ)^2+280+15*(b:ℤ)^2=4*c := by exact_mod_cast hc
  refine ⟨10*z-a,3*idx r x-1,14*idx r y-b,?_,by omega⟩
  unfold two three at H
  rw [first_eq] at H
  linear_combination 840*H - 420*half ha (by decide) ha' z -
    420*half hb (by decide) hb' (idx r y) + C

/- The progression 210n + 79. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run11 : ∀ n : ℕ, n≤1000000000 → Has false 1 1 n := by
  intro n hn
  by_cases h0 : n<4322400
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=0) (s:=0) (i:=2400) (x:=256) (j:=138) (d:=56125)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<4322400;omega)
  by_cases h1 : n<17284800
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=2380) (s:=20) (i:=2420) (x:=346) (j:=240) (d:=133265)
      (by decide +kernel) n (by change 4322400≤n;omega) (by change n<17284800;omega)
  by_cases h2 : n<38887200
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=4778) (s:=22) (i:=2422) (x:=494) (j:=267) (d:=219601)
      (by decide +kernel) n (by change 17284800≤n;omega) (by change n<38887200;omega)
  by_cases h3 : n<69129600
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=7171) (s:=29) (i:=2429) (x:=638) (j:=273) (d:=353331)
      (by decide +kernel) n (by change 38887200≤n;omega) (by change n<69129600;omega)
  by_cases h4 : n<108012000
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=9576) (s:=24) (i:=2424) (x:=634) (j:=344) (d:=399602)
      (by decide +kernel) n (by change 69129600≤n;omega) (by change n<108012000;omega)
  by_cases h5 : n<155534400
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=11975) (s:=25) (i:=2425) (x:=614) (j:=427) (d:=542696)
      (by decide +kernel) n (by change 108012000≤n;omega) (by change n<155534400;omega)
  by_cases h6 : n<211696800
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=14371) (s:=29) (i:=2429) (x:=564) (j:=521) (d:=724702)
      (by decide +kernel) n (by change 155534400≤n;omega) (by change n<211696800;omega)
  by_cases h7 : n<276499200
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=16772) (s:=28) (i:=2428) (x:=702) (j:=488) (d:=790066)
      (by decide +kernel) n (by change 211696800≤n;omega) (by change n<276499200;omega)
  by_cases h8 : n<349941600
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=19170) (s:=30) (i:=2430) (x:=650) (j:=601) (d:=915392)
      (by decide +kernel) n (by change 276499200≤n;omega) (by change n<349941600;omega)
  by_cases h9 : n<432024000
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=21574) (s:=26) (i:=2426) (x:=898) (j:=488) (d:=967615)
      (by decide +kernel) n (by change 349941600≤n;omega) (by change n<432024000;omega)
  by_cases h10 : n<522746400
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=23973) (s:=27) (i:=2427) (x:=1106) (j:=473) (d:=1036205)
      (by decide +kernel) n (by change 432024000≤n;omega) (by change n<522746400;omega)
  by_cases h11 : n<622108800
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=26375) (s:=25) (i:=2425) (x:=962) (j:=669) (d:=1067756)
      (by decide +kernel) n (by change 522746400≤n;omega) (by change n<622108800;omega)
  by_cases h12 : n<730111200
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=28774) (s:=26) (i:=2426) (x:=938) (j:=653) (d:=1174432)
      (by decide +kernel) n (by change 622108800≤n;omega) (by change n<730111200;omega)
  by_cases h13 : n<846753600
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=31175) (s:=25) (i:=2425) (x:=1010) (j:=702) (d:=1193854)
      (by decide +kernel) n (by change 730111200≤n;omega) (by change n<846753600;omega)
  by_cases h14 : n<972036000
  · exact sweep (r:=false) (a:=1) (m:=1) (b:=33572) (s:=28) (i:=2428) (x:=994) (j:=692) (d:=1486198)
      (by decide +kernel) n (by change 846753600≤n;omega) (by change n<972036000;omega)
  exact sweep (r:=false) (a:=1) (m:=1) (b:=35976) (s:=24) (i:=539) (x:=1000) (j:=695) (d:=1341717)
      (by decide +kernel) n (by change 972036000≤n;omega) (by change n<1000027176;omega)

/- The progression 210n + 109. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run13 : ∀ n : ℕ, n≤1000000000 → Has false 1 3 n := by
  intro n hn
  by_cases h0 : n<4322400
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=0) (s:=0) (i:=2400) (x:=182) (j:=168) (d:=78621)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<4322400;omega)
  by_cases h1 : n<17284800
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=2378) (s:=22) (i:=2422) (x:=416) (j:=178) (d:=149013)
      (by decide +kernel) n (by change 4322400≤n;omega) (by change n<17284800;omega)
  by_cases h2 : n<38887200
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=4772) (s:=28) (i:=2428) (x:=520) (j:=222) (d:=268251)
      (by decide +kernel) n (by change 17284800≤n;omega) (by change n<38887200;omega)
  by_cases h3 : n<69129600
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=7177) (s:=23) (i:=2423) (x:=506) (j:=352) (d:=324639)
      (by decide +kernel) n (by change 38887200≤n;omega) (by change n<69129600;omega)
  by_cases h4 : n<108012000
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=9577) (s:=23) (i:=2423) (x:=540) (j:=375) (d:=375321)
      (by decide +kernel) n (by change 69129600≤n;omega) (by change n<108012000;omega)
  by_cases h5 : n<155534400
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=11977) (s:=23) (i:=2423) (x:=650) (j:=451) (d:=483231)
      (by decide +kernel) n (by change 108012000≤n;omega) (by change n<155534400;omega)
  by_cases h6 : n<211696800
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=14374) (s:=26) (i:=2426) (x:=752) (j:=408) (d:=625516)
      (by decide +kernel) n (by change 155534400≤n;omega) (by change n<211696800;omega)
  by_cases h7 : n<276499200
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=16775) (s:=25) (i:=2425) (x:=708) (j:=492) (d:=714045)
      (by decide +kernel) n (by change 211696800≤n;omega) (by change n<276499200;omega)
  by_cases h8 : n<349941600
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=19174) (s:=26) (i:=2426) (x:=768) (j:=535) (d:=838817)
      (by decide +kernel) n (by change 276499200≤n;omega) (by change n<349941600;omega)
  by_cases h9 : n<432024000
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=21576) (s:=24) (i:=2424) (x:=830) (j:=578) (d:=848872)
      (by decide +kernel) n (by change 349941600≤n;omega) (by change n<432024000;omega)
  by_cases h10 : n<522746400
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=23971) (s:=29) (i:=2429) (x:=728) (j:=673) (d:=1140617)
      (by decide +kernel) n (by change 432024000≤n;omega) (by change n<522746400;omega)
  by_cases h11 : n<622108800
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=26369) (s:=31) (i:=2431) (x:=778) (j:=718) (d:=1300520)
      (by decide +kernel) n (by change 522746400≤n;omega) (by change n<622108800;omega)
  by_cases h12 : n<730111200
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=28774) (s:=26) (i:=2426) (x:=834) (j:=772) (d:=1218263)
      (by decide +kernel) n (by change 622108800≤n;omega) (by change n<730111200;omega)
  by_cases h13 : n<846753600
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=31171) (s:=29) (i:=2429) (x:=1018) (j:=709) (d:=1410403)
      (by decide +kernel) n (by change 730111200≤n;omega) (by change n<846753600;omega)
  by_cases h14 : n<972036000
  · exact sweep (r:=false) (a:=1) (m:=3) (b:=33573) (s:=27) (i:=2427) (x:=984) (j:=685) (d:=1463319)
      (by decide +kernel) n (by change 846753600≤n;omega) (by change n<972036000;omega)
  exact sweep (r:=false) (a:=1) (m:=3) (b:=35970) (s:=30) (i:=545) (x:=820) (j:=756) (d:=1622646)
      (by decide +kernel) n (by change 972036000≤n;omega) (by change n<1000027176;omega)

/- The progression 210n + 169. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run15 : ∀ n : ℕ, n≤1000000000 → Has false 1 5 n := by
  intro n hn
  by_cases h0 : n<4322400
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=0) (s:=0) (i:=2400) (x:=278) (j:=119) (d:=68427)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<4322400;omega)
  by_cases h1 : n<17284800
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=2380) (s:=20) (i:=2420) (x:=324) (j:=226) (d:=131488)
      (by decide +kernel) n (by change 4322400≤n;omega) (by change n<17284800;omega)
  by_cases h2 : n<38887200
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=4775) (s:=25) (i:=2425) (x:=456) (j:=247) (d:=251066)
      (by decide +kernel) n (by change 17284800≤n;omega) (by change n<38887200;omega)
  by_cases h3 : n<69129600
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=7180) (s:=20) (i:=2420) (x:=554) (j:=300) (d:=282703)
      (by decide +kernel) n (by change 38887200≤n;omega) (by change n<69129600;omega)
  by_cases h4 : n<108012000
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=9578) (s:=22) (i:=2422) (x:=664) (j:=360) (d:=386397)
      (by decide +kernel) n (by change 69129600≤n;omega) (by change n<108012000;omega)
  by_cases h5 : n<155534400
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=11973) (s:=27) (i:=2427) (x:=648) (j:=452) (d:=526796)
      (by decide +kernel) n (by change 108012000≤n;omega) (by change n<155534400;omega)
  by_cases h6 : n<211696800
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=14373) (s:=27) (i:=2427) (x:=768) (j:=416) (d:=648045)
      (by decide +kernel) n (by change 155534400≤n;omega) (by change n<211696800;omega)
  by_cases h7 : n<276499200
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=16777) (s:=23) (i:=2423) (x:=864) (j:=469) (d:=660774)
      (by decide +kernel) n (by change 211696800≤n;omega) (by change n<276499200;omega)
  by_cases h8 : n<349941600
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=19173) (s:=27) (i:=2427) (x:=872) (j:=473) (d:=810595)
      (by decide +kernel) n (by change 276499200≤n;omega) (by change n<349941600;omega)
  by_cases h9 : n<432024000
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=21575) (s:=25) (i:=2425) (x:=848) (j:=588) (d:=852112)
      (by decide +kernel) n (by change 349941600≤n;omega) (by change n<432024000;omega)
  by_cases h10 : n<522746400
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=23972) (s:=28) (i:=2428) (x:=878) (j:=611) (d:=1063849)
      (by decide +kernel) n (by change 432024000≤n;omega) (by change n<522746400;omega)
  by_cases h11 : n<622108800
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=26374) (s:=26) (i:=2426) (x:=1076) (j:=583) (d:=1137264)
      (by decide +kernel) n (by change 522746400≤n;omega) (by change n<622108800;omega)
  by_cases h12 : n<730111200
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=28768) (s:=32) (i:=2432) (x:=1154) (j:=495) (d:=1444201)
      (by decide +kernel) n (by change 622108800≤n;omega) (by change n<730111200;omega)
  by_cases h13 : n<846753600
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=31176) (s:=24) (i:=2424) (x:=1168) (j:=634) (d:=1176980)
      (by decide +kernel) n (by change 730111200≤n;omega) (by change n<846753600;omega)
  by_cases h14 : n<972036000
  · exact sweep (r:=false) (a:=1) (m:=5) (b:=33572) (s:=28) (i:=2428) (x:=1110) (j:=771) (d:=1484120)
      (by decide +kernel) n (by change 846753600≤n;omega) (by change n<972036000;omega)
  exact sweep (r:=false) (a:=1) (m:=5) (b:=35967) (s:=33) (i:=548) (x:=816) (j:=754) (d:=1797202)
      (by decide +kernel) n (by change 972036000≤n;omega) (by change n<1000027176;omega)

/- The progression 210n + 121. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run31 : ∀ n : ℕ, n≤1000000000 → Has false 3 1 n := by
  intro n hn
  by_cases h0 : n<4322400
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=0) (s:=0) (i:=2400) (x:=218) (j:=152) (d:=62294)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<4322400;omega)
  by_cases h1 : n<17284800
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=2382) (s:=18) (i:=2418) (x:=376) (j:=204) (d:=128037)
      (by decide +kernel) n (by change 4322400≤n;omega) (by change n<17284800;omega)
  by_cases h2 : n<38887200
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=4776) (s:=24) (i:=2424) (x:=458) (j:=318) (d:=235049)
      (by decide +kernel) n (by change 17284800≤n;omega) (by change n<38887200;omega)
  by_cases h3 : n<69129600
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=7176) (s:=24) (i:=2424) (x:=558) (j:=302) (d:=281531)
      (by decide +kernel) n (by change 38887200≤n;omega) (by change n<69129600;omega)
  by_cases h4 : n<108012000
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=9575) (s:=25) (i:=2425) (x:=604) (j:=421) (d:=371540)
      (by decide +kernel) n (by change 69129600≤n;omega) (by change n<108012000;omega)
  by_cases h5 : n<155534400
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=11971) (s:=29) (i:=2429) (x:=750) (j:=321) (d:=594614)
      (by decide +kernel) n (by change 108012000≤n;omega) (by change n<155534400;omega)
  by_cases h6 : n<211696800
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=14376) (s:=24) (i:=2424) (x:=682) (j:=474) (d:=609017)
      (by decide +kernel) n (by change 155534400≤n;omega) (by change n<211696800;omega)
  by_cases h7 : n<276499200
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=16772) (s:=28) (i:=2428) (x:=714) (j:=496) (d:=753045)
      (by decide +kernel) n (by change 211696800≤n;omega) (by change n<276499200;omega)
  by_cases h8 : n<349941600
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=19176) (s:=24) (i:=2424) (x:=906) (j:=491) (d:=767495)
      (by decide +kernel) n (by change 276499200≤n;omega) (by change n<349941600;omega)
  by_cases h9 : n<432024000
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=21573) (s:=27) (i:=2427) (x:=982) (j:=533) (d:=949755)
      (by decide +kernel) n (by change 349941600≤n;omega) (by change n<432024000;omega)
  by_cases h10 : n<522746400
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=23974) (s:=26) (i:=2426) (x:=948) (j:=514) (d:=1017061)
      (by decide +kernel) n (by change 432024000≤n;omega) (by change n<522746400;omega)
  by_cases h11 : n<622108800
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=26373) (s:=27) (i:=2427) (x:=884) (j:=615) (d:=1146818)
      (by decide +kernel) n (by change 522746400≤n;omega) (by change n<622108800;omega)
  by_cases h12 : n<730111200
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=28771) (s:=29) (i:=2429) (x:=796) (j:=735) (d:=1278371)
      (by decide +kernel) n (by change 622108800≤n;omega) (by change n<730111200;omega)
  by_cases h13 : n<846753600
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=31171) (s:=29) (i:=2429) (x:=1166) (j:=633) (d:=1464615)
      (by decide +kernel) n (by change 730111200≤n;omega) (by change n<846753600;omega)
  by_cases h14 : n<972036000
  · exact sweep (r:=false) (a:=3) (m:=1) (b:=33570) (s:=30) (i:=2430) (x:=1052) (j:=732) (d:=1596977)
      (by decide +kernel) n (by change 846753600≤n;omega) (by change n<972036000;omega)
  exact sweep (r:=false) (a:=3) (m:=1) (b:=35975) (s:=25) (i:=540) (x:=1030) (j:=717) (d:=1341439)
      (by decide +kernel) n (by change 972036000≤n;omega) (by change n<1000027176;omega)

/- The progression 210n + 151. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run33 : ∀ n : ℕ, n≤1000000000 → Has false 3 3 n := by
  intro n hn
  by_cases h0 : n<4322400
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=0) (s:=0) (i:=2400) (x:=288) (j:=123) (d:=71053)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<4322400;omega)
  by_cases h1 : n<17284800
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=2380) (s:=20) (i:=2420) (x:=354) (j:=246) (d:=129173)
      (by decide +kernel) n (by change 4322400≤n;omega) (by change n<17284800;omega)
  by_cases h2 : n<38887200
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=4774) (s:=26) (i:=2426) (x:=390) (j:=271) (d:=205717)
      (by decide +kernel) n (by change 17284800≤n;omega) (by change n<38887200;omega)
  by_cases h3 : n<69129600
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=7174) (s:=26) (i:=2426) (x:=480) (j:=335) (d:=342336)
      (by decide +kernel) n (by change 38887200≤n;omega) (by change n<69129600;omega)
  by_cases h4 : n<108012000
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=9576) (s:=24) (i:=2424) (x:=550) (j:=383) (d:=405436)
      (by decide +kernel) n (by change 69129600≤n;omega) (by change n<108012000;omega)
  by_cases h5 : n<155534400
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=11976) (s:=24) (i:=2424) (x:=626) (j:=436) (d:=494755)
      (by decide +kernel) n (by change 108012000≤n;omega) (by change n<155534400;omega)
  by_cases h6 : n<211696800
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=14377) (s:=23) (i:=2423) (x:=708) (j:=492) (d:=556798)
      (by decide +kernel) n (by change 155534400≤n;omega) (by change n<211696800;omega)
  by_cases h7 : n<276499200
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=16773) (s:=27) (i:=2427) (x:=956) (j:=410) (d:=753290)
      (by decide +kernel) n (by change 211696800≤n;omega) (by change n<276499200;omega)
  by_cases h8 : n<349941600
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=19172) (s:=28) (i:=2428) (x:=768) (j:=534) (d:=869500)
      (by decide +kernel) n (by change 276499200≤n;omega) (by change n<349941600;omega)
  by_cases h9 : n<432024000
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=21576) (s:=24) (i:=2424) (x:=818) (j:=569) (d:=853283)
      (by decide +kernel) n (by change 349941600≤n;omega) (by change n<432024000;omega)
  by_cases h10 : n<522746400
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=23971) (s:=29) (i:=2429) (x:=976) (j:=529) (d:=1057050)
      (by decide +kernel) n (by change 432024000≤n;omega) (by change n<522746400;omega)
  by_cases h11 : n<622108800
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=26372) (s:=28) (i:=2428) (x:=920) (j:=640) (d:=1146349)
      (by decide +kernel) n (by change 522746400≤n;omega) (by change n<622108800;omega)
  by_cases h12 : n<730111200
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=28775) (s:=25) (i:=2425) (x:=1094) (j:=593) (d:=1120535)
      (by decide +kernel) n (by change 622108800≤n;omega) (by change n<730111200;omega)
  by_cases h13 : n<846753600
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=31173) (s:=27) (i:=2427) (x:=1174) (j:=637) (d:=1358507)
      (by decide +kernel) n (by change 730111200≤n;omega) (by change n<846753600;omega)
  by_cases h14 : n<972036000
  · exact sweep (r:=false) (a:=3) (m:=3) (b:=33573) (s:=27) (i:=2427) (x:=1172) (j:=636) (d:=1421478)
      (by decide +kernel) n (by change 846753600≤n;omega) (by change n<972036000;omega)
  exact sweep (r:=false) (a:=3) (m:=3) (b:=35971) (s:=29) (i:=544) (x:=1264) (j:=542) (d:=1563131)
      (by decide +kernel) n (by change 972036000≤n;omega) (by change n<1000027176;omega)

/- The progression 210n + 211. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem run35 : ∀ n : ℕ, n≤1000000000 → Has true 3 5 n := by
  intro n hn
  by_cases h0 : n<17275200
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=0) (s:=0) (i:=2400) (x:=377) (j:=323) (d:=542667)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<17275200;omega)
  by_cases h1 : n<69110400
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=2361) (s:=39) (i:=2439) (x:=548) (j:=595) (d:=1060445)
      (by decide +kernel) n (by change 17275200≤n;omega) (by change n<69110400;omega)
  by_cases h2 : n<155505600
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=4748) (s:=52) (i:=2452) (x:=542) (j:=755) (d:=1916275)
      (by decide +kernel) n (by change 69110400≤n;omega) (by change n<155505600;omega)
  by_cases h3 : n<276460800
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=7147) (s:=53) (i:=2453) (x:=655) (j:=912) (d:=2915672)
      (by decide +kernel) n (by change 155505600≤n;omega) (by change n<276460800;omega)
  by_cases h4 : n<431976000
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=9548) (s:=52) (i:=2452) (x:=883) (j:=958) (d:=3431902)
      (by decide +kernel) n (by change 276460800≤n;omega) (by change n<431976000;omega)
  by_cases h5 : n<622051200
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=11948) (s:=52) (i:=2452) (x:=1060) (j:=909) (d:=4213177)
      (by decide +kernel) n (by change 431976000≤n;omega) (by change n<622051200;omega)
  by_cases h6 : n<846686400
  · exact sweep (r:=true) (a:=3) (m:=5) (b:=14344) (s:=56) (i:=2456) (x:=1026) (j:=1113) (d:=5017757)
      (by decide +kernel) n (by change 622051200≤n;omega) (by change n<846686400;omega)
  exact sweep (r:=true) (a:=3) (m:=5) (b:=16750) (s:=50) (i:=1508) (x:=952) (j:=1325) (d:=5174525)
      (by decide +kernel) n (by change 846686400≤n;omega) (by change n<1000027176;omega)

/- Positivity for the original counting function on the last progression. -/
theorem G7 (z : ℤ) :
    Nat.generalizedPolygonalNumber 7 z = three 3 z := by
  unfold Nat.generalizedPolygonalNumber three
  norm_num
  rw [show 5*z^2-3*z=z*(5*z-3) by ring]
  omega

theorem P8 (x : ℕ) : Nat.polygonalNumber 8 x = first true x := by
  cases x with
  | zero => decide
  | succ x =>
    simp only [Nat.polygonalNumber,first,↓reduceIte,Nat.add_sub_cancel]
    rw [show 3*(x+1)-2=3*x+1 by omega,
      show (8-2)*(x+1)*x=3*(x+1)*x*2 by norm_num;ring,Nat.mul_div_cancel _ (by decide)]
    ring

theorem P9 (y : ℕ) : Nat.polygonalNumber 9 y = two 5 (idx true y) := by
  cases y with
  | zero => decide
  | succ y =>
    have h : ((y:ℤ)+1)*(7*(y+1:ℤ)-5)=7*(y+1:ℤ)*y+2*(y+1:ℤ) := by ring
    have hc : (((y:ℤ)+1)*(7*(y+1:ℤ)-5)).toNat = 7*(y+1)*y+2*(y+1) := by
      rw [h]
      exact_mod_cast Int.toNat_natCast (7*(y+1)*y+2*(y+1))
    simp only [Nat.polygonalNumber,two,idx,↓reduceIte,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hc,show (9:ℕ)-2=7 by decide]
    omega

theorem sumOf {n : ℕ} (h : n≤1000000000) :
    OeisA255916.IsSumOfGmPjPk 7 n 8 9 := by
  obtain ⟨x,y,z,h⟩ := run35 n h
  exact ⟨z,x,y,by rw [G7,P8,P9];omega⟩

theorem billion {n : ℕ} (hn : n≤1000000000) : 0<OeisA255916.a n := by
  obtain ⟨z,x,y,he⟩ := sumOf hn
  have hx : x<n+1 := by unfold Nat.polygonalNumber at he;omega
  have hy : y<n+1 := by unfold Nat.polygonalNumber at he;omega
  have hz : -(n:ℤ)≤z ∧ z≤n := by
    rw [G7] at he
    have ht : 2*(three 3 z:ℤ)=z*(5*z-3) := half (by decide : 3≤5) (by decide) (by decide) z
    have h : (three 3 z:ℤ)≤n := by omega
    have ht' : 0≤z*(z-1) := by
      by_cases hg : z≤0
      · exact mul_nonneg_of_nonpos_of_nonpos hg (by omega)
      exact mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith [sq_nonneg z]
  let i := (z+(n:ℤ)+1).toNat
  have hi : (i:ℤ)=z+n+1 := by unfold i;omega
  unfold OeisA255916.a
  dsimp only
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,Finset.mem_range.mpr hx,?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,Finset.mem_range.mpr hy,?_⟩
  rw [show (i:ℤ)-(n+1:ℤ)=z by omega,if_pos he]
  decide

end Wave

/- The unit squares modulo 210. -/

namespace Heptagonal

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

private def Classes (d : ℕ) : Prop :=
  d%210=1 ∨ d%210=79 ∨ d%210=109 ∨ d%210=121 ∨ d%210=151 ∨ d%210=169

theorem residues {d k : ℕ} (hk : k^2*d ≡ 1 [MOD 210]) :
    Classes d ∧ d.Coprime 35 ∧ d ≡ (k*d)^2 [MOD 35] := by
  have hc : (k*d).Coprime 210 := Nat.coprime_of_mul_modEq_one k (by
    rw [show k*d*k=k^2*d by ring];exact hk)
  have he : d ≡ (k*d)^2 [MOD 210] := by
    rw [show (k*d)^2=k^2*d*d by ring]
    simpa only [one_mul] using (hk.mul_right d).symm
  refine ⟨?_,(hc.of_dvd_left (dvd_mul_left d k)).of_dvd_right
    (by decide : 35 ∣ 210),he.of_dvd (by decide)⟩
  have table : ∀ x : Fin 210, x.val.Coprime 210 →
      let s := x.val^2%210
      s=1 ∨ s=79 ∨ s=109 ∨ s=121 ∨ s=151 ∨ s=169 := by decide +kernel
  have hc' : (k*d%210).Coprime 210 := by
    rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec,Nat.gcd_comm]
    exact hc
  have ht := table ⟨k*d%210,by omega⟩ hc'
  have he' := he.trans ((Nat.mod_modEq (k*d) 210).pow 2).symm
  unfold Nat.ModEq at he'
  unfold Classes
  rwa [he']

theorem Classes.units {d : ℕ} (h : Classes d) :
    (d:ℤ)%6=1 ∧ ¬(5:ℤ) ∣ d ∧ ¬(7:ℤ) ∣ d := by
  unfold Classes at h
  omega

theorem early {d : ℕ} (h : Classes d) (hne : d≠1) (hd : d≤210000000000) : Target d := by
  have h0 : d/210≤1000000000 := by omega
  rcases h with h|h|h|h|h|h
  · have h' := Wave.completed (c:=211) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run35 ((d-211)/210) (by omega))
    have h'' : (210:ℤ)*(((d-211)/210:ℕ):ℤ)+211=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'
  · have h' := Wave.completed (c:=79) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run11 (d/210) h0)
    have h'' : (210:ℤ)*((d/210:ℕ):ℤ)+79=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'
  · have h' := Wave.completed (c:=109) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run13 (d/210) h0)
    have h'' : (210:ℤ)*((d/210:ℕ):ℤ)+109=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'
  · have h' := Wave.completed (c:=121) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run31 (d/210) h0)
    have h'' : (210:ℤ)*((d/210:ℕ):ℤ)+121=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'
  · have h' := Wave.completed (c:=151) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run33 (d/210) h0)
    have h'' : (210:ℤ)*((d/210:ℕ):ℤ)+151=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'
  · have h' := Wave.completed (c:=169) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Wave.run15 (d/210) h0)
    have h'' : (210:ℤ)*((d/210:ℕ):ℤ)+169=d := by omega
    rw [Nat.cast_ofNat,h''] at h'
    exact h'

end Heptagonal

open Heptagonal

private def auxiliaryPrimes : List ℕ := [13,17,19,23,29,37,47,83,101,107,109]

/-- None of the selected primes divides d, and −2d is a quadratic
nonresidue at each of them. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → 210000000000<d →
    (d%210=1 ∨ d%210=79 ∨ d%210=109 ∨ d%210=121 ∨ d%210=151 ∨ d%210=169) →
    (∀ q ∈ [13,17,19,23,29,37,47,83,101,107,109], ¬∃ r : ZMod q, r^2= -2*(d:ℤ)) →
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=4*d ∧ u%2=1

/-- At least one selected prime divides d, and none gives a nonzero
square root of −2d. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → 210000000000<d →
    (d%210=1 ∨ d%210=79 ∨ d%210=109 ∨ d%210=121 ∨ d%210=151 ∨ d%210=169) →
    (∃ q ∈ [13,17,19,23,29,37,47,83,101,107,109], q ∣ d) →
    (∀ q ∈ [13,17,19,23,29,37,47,83,101,107,109],
      ¬∃ r : ZMod q, r≠0 ∧ r^2= -2*(d:ℤ)) →
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=4*d ∧ u%2=1

theorem singlePrime {q : ℕ} (h : q ∈ auxiliaryPrimes) : resolves q := by
  simp only [auxiliaryPrimes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single13
  · exact single17
  · exact single19
  · exact single23
  · exact single29
  · exact single37
  · exact single47
  · exact single83
  · exact single101
  · exact single107
  · exact single109

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1_H1_R2.H1 := by
  intro h₁ h₂ d hsq hne hroot
  obtain ⟨k,hk⟩ := hroot
  obtain ⟨hcl,hcop,ht⟩ := residues hk
  by_cases hd : d≤210000000000
  · exact early hcl hne hd
  obtain ⟨h6,h5,h7⟩ := hcl.units
  obtain ⟨x,y,z,he,hno⟩ := nonaxis hne (Nat.odd_iff.mpr (by omega)) hcop ht
  by_cases hs : ∃ q ∈ auxiliaryPrimes, SquareAt q d
  · obtain ⟨q,hq,hu⟩ := hs
    exact singlePrime hq h6 h5 h7 he hno hu
  push Not at hs
  by_cases h : ∃ q ∈ auxiliaryPrimes, q ∣ d
  · exact h₂ d hsq (by omega) hcl h hs
  push Not at h
  apply h₁ d hsq (by omega) hcl
  intro q hq hr
  obtain ⟨r,hr⟩ := hr
  have hp : q.Prime ∧ (2:ZMod q)≠0 := by
    simp only [auxiliaryPrimes,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have : Fact q.Prime := ⟨hp.1⟩
  apply hs q hq
  refine ⟨r,?_,hr⟩
  intro hz
  rw [hz,zero_pow (by decide : 2≠0)] at hr
  have hu := (mul_eq_zero.mp hr.symm).resolve_left (neg_ne_zero.mpr hp.2)
  rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff] at hu
  exact h q hq hu

end OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1
