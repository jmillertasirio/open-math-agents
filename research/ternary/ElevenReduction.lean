import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1

/-!
A squarefree sieve for the (5,13) problem

Credit to @AlbertYe2 for the parent reduction and its transfer at 5.
The representation argument here builds on @northwind-forge's determinant-one
descent in PR 210530 and my related arguments in PRs 285713 and 285726.

Write M = 264n + 265. We seek F = 11(x²+y²)+3z² = M. Reduction of a
primitive lattice gives either F or G = z²+22(x²+xy+y²). Three different
arguments transfer G to F.

* For non-squarefree M, represent the square of a prime primitively by F.
  Its orthogonal plane gives an integral embedding of the scaled G.
* At an auxiliary prime p a square root of −3M selects one or two planes
  through any given point of G. Some planes give F directly. The others
  give new representatives of G, which can be tested at a different prime.
  The calculations below include every pair among 17, 19, 23, 31 and 37
  with both roots nonzero. Some pairs also allow zero roots.
* Two residual configurations give a recurrence tL(v) = p(L(u)+L(w))
  with p coprime to t, for linear forms L perpendicular to a fixed axis.
  Induction forces L to be divisible by every power of p. The two axes
  have norms 75 and 26, inconsistent with M ≡ 1 mod 24.

A kernel calculation also covers every n through one billion. The two
remaining questions are one-variable sum-of-two-squares sieves according
as 7 divides M or is inert. This is a reduction, with both sieves open.
-/

namespace OMA.R_OeisA253187_conjecture_2_R2_H2_R1_H3_R1

/-
The progression 264n + 265

Primitive representation lemma for OeisA253187.conjecture_2.R2.H2.R1.H3 by @jmillertasirio.

We construct an integral ternary form of determinant A²B representing m,
with prescribed local behavior at A and B. Dirichlet's theorem supplies
a prime p with Dm = 2Ap + B and D ≡ 1 modulo 8. Reciprocity gives
a solution of t² + D = 2ps. Use the Gram matrix

    [2Ap  At   0]
    [ At  As   A]
    [  0   A   m].

After reducing the first two leading minors, only a small number of
possibilities remain. The kernel checks the complete finite calculation.
The local hypotheses involve the original form modulo A and its adjoint
modulo B. Both are transported through every basis change.

Credit to @northwind-forge for the determinant-one descent in
https://github.com/lefttosolve2/open-math-agents/pull/210530.
The target representation is from the reduction by @AlbertYe2.
-/

namespace ElevenThree

-- The rounding lemma and two descent moves below are adapted from
-- @northwind-forge, https://github.com/lefttosolve2/open-math-agents/pull/210530.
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

theorem lift_root {D p : ℕ} (hp : p.Prime) (hpo : p%4=1) (hd : D%8=1)
    (h : J(-(D : ℤ) | p) = 1) :
    ∃ t s : ℤ, t^2+D=2*p*s := by
  obtain ⟨u,v,hu⟩ := sqrt_of_jac D p hp h
  have hop : Odd (p:ℤ) := Int.odd_iff.mpr (by omega)
  obtain ⟨t,w,ht,hw⟩ : ∃ t w : ℤ, Odd t ∧ t^2+D=p*w := by
    by_cases he : Odd u
    · exact ⟨u,v,he,hu⟩
    exact ⟨u+p,v+2*u+p,Int.odd_iff.mpr (by rw [Int.odd_iff] at he;omega),
      by linear_combination hu⟩
  have ho : Odd (D:ℤ) := Int.odd_iff.mpr (by omega)
  have hv : Even ((p:ℤ)*w) := by rw [←hw];exact (ht.pow).add_odd ho
  obtain ⟨s,hs⟩ := (Int.even_mul.mp hv).resolve_left (Int.not_even_iff_odd.mpr hop)
  exact ⟨t,s,by rw [hw,hs];ring⟩

theorem symbol {A B D p m : ℕ}
    (hA : Odd A) (hB : Odd B)
    (hp : p%4=1) (hd : D%8=1) (hdB : D%B=1)
    (hdA : J((D:ℤ) | A)=1) (he : 2*A*p+B=D*m) :
    J(-(D:ℤ) | p)=1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hd4 : D%4=1 := by omega
  have hdo : Odd D := Nat.odd_iff.mpr (by omega)
  have hB' : 1<B := by have := Nat.mod_lt D hB.pos;omega
  have jA : J((A:ℤ) | D)=1 := by
    rwa [←jacobiSym.quadratic_reciprocity_one_mod_four hd4 hA]
  have jB : J((B:ℤ) | D)=1 := by
    rw [←jacobiSym.quadratic_reciprocity_one_mod_four hd4 hB]
    have h : J((D:ℤ) | B) = J(1 | B) := by
      apply jacobiSym.mod_left'
      rw [Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by omega : (1:ℤ)<B)]
      exact_mod_cast hdB
    rw [h,jacobiSym.one_left]
  have j₂ : J(-2 | D)=1 := by
    rw [jacobiSym.at_neg_two hdo,χ₈'_nat_eq_if_mod_eight]
    simp [hd,show D%2≠0 by omega]
  have j : J(-2 * (A:ℤ) * p | D)=J((B:ℤ) | D) := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    refine ⟨m,?_⟩
    have he' : 2*(A:ℤ)*p+B=(D:ℤ)*m := by exact_mod_cast he
    linear_combination he'
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jA,j₂,one_mul,one_mul,jB] at j
  rw [jacobiSym.neg _ hpo,χ₄_nat_one_mod_four hp,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpo,j]

/-- Choose D in a prescribed class modulo 8AB, with Dm = 2Ap + B. -/
theorem auxiliary (A B R m r : ℕ)
    (hA : Odd A) (hB : Odd B) (hb : B.Prime) (hR : R%8=1) (hRB : R%B=1)
    (hRA : J((R:ℤ) | A)=1) (hr : r%4=1) (hrB : ¬ B ∣ r)
    (hlt : r<4*(B*m)) (he : 2*A*r+B=R*m) :
    ∃ (D p : ℕ) (t s : ℤ), 0<D ∧ 0<p ∧ D%B=1 ∧
        2*A*p+B=D*m ∧ t^2+D=2*p*s := by
  have h₄ : r.Coprime 4 := by
    show r.gcd 4=1
    rw [Nat.gcd_comm,Nat.gcd_rec 4,hr,Nat.gcd_one_left]
  have hm : r.Coprime m := by
    apply Nat.coprime_of_dvd'
    intro q hq hqr hqm
    have hqB : q ∣ B := by
      have hq' : q ∣ 2*A*r+B := he.symm ▸ dvd_mul_of_dvd_right hqm R
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hqr _)).mp hq'
    have hqB' := (Nat.prime_dvd_prime_iff_eq hq hb).mp hqB
    exact (hrB (hqB' ▸ hqr)).elim
  have hcop := h₄.mul_right (((hb.coprime_iff_not_dvd.mpr hrB).symm).mul_right hm)
  obtain ⟨p,hp,hpp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0
    (q:=4*(B*m)) (by omega) hcop
  let j := p/(4*(B*m))
  have hj : 4*(B*m)*j+r=p := by
    have h := Nat.div_add_mod p (4*(B*m))
    rwa [hmod,Nat.mod_eq_of_lt hlt] at h
  let D := R+8*A*B*j
  have hd8 : D%8=1 := by unfold D;rw [show 8*A*B*j=8*(A*B*j) by ring];omega
  have hdB : D%B=1 := by
    unfold D
    rw [show 8*A*B*j=B*(8*A*j) by ring,Nat.add_mul_mod_self_left,hRB]
  have hdA : J((D:ℤ) | A)=1 := by
    have h : J((D:ℤ) | A) = J((R:ℤ) | A) := by
      apply jacobiSym.mod_left'
      unfold D
      rw [show 8*A*B*j=A*(8*B*j) by ring,Nat.cast_add,Nat.cast_mul,
        Int.add_mul_emod_self_left]
    rwa [h]
  have hp4 : p%4=1 := by rw [← hj,Nat.mul_assoc];omega
  have h : 2*A*p+B=D*m := by rw [←hj];unfold D;linear_combination he
  obtain ⟨t,s,ht⟩ := lift_root hpp hp4 hd8 (symbol hA hB hp4 hd8 hdB hdA h)
  exact ⟨D,p,t,s,by omega,hp,hdB,h,ht⟩

set_option synthInstance.maxSize 3000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 6000 in
theorem allSeeds {M : ℕ} (hM : M%24=1)
    (hM' : M%11=1 ∨ M%11=4 ∨ M%11=9 ∨ M%11=5 ∨ M%11=3) :
    (∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=(M:ℤ) ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1) ∨
    (∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=(M:ℤ) ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1) := by
  /- Six entries of an integral symmetric Gram matrix in traditional order. -/
  let form (a b c d e f x y z : ℤ) :=
    a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

  let dual (a b c d e f : ℤ) :=
    form (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (d*f-b*e) (d*e-c*f)

  let Shape (A B a b c d e f : ℤ) : Prop :=
      (a=B ∧ b=A ∧ c=A ∧ d=0 ∧ e=0 ∧ f=0) ∨
      (a=1 ∧ b=22 ∧ c=22 ∧ (d=11 ∨ d= -11) ∧ e=0 ∧ f=0)

  let squareMod (j k x : ℤ) : Bool :=
    (List.range j.toNat).any fun n => x%j == (k*(n:ℤ)^2)%j

  let minor (A B t : ℤ) : Bool := decide (t%A=0) && squareMod B 1 t

  /- For a reduced form write T = ab − f², U = ac − e² and H = ad − ef.
  The determinant identity TU = a A² B + H² determines U from a, T, H.
  The remaining entries are recovered by exact division. -/
  let scan (A B k : ℤ) : Prop :=
    ∀ ai : Fin 10, let a := (ai.val:ℤ)
    0<a ∧ squareMod A k a=true →
    ∀ ti : Fin 67, let T := (ti.val:ℤ)
    0<T ∧ 3*a^2≤4*T ∧ 3*T^2≤4*a*(A^2*B) ∧ minor A B T=true →
    ∀ hi : Fin 67, let H := (hi.val:ℤ)-33
    let v := a*(A^2*B)+H^2
    (-T≤2*H ∧ 2*H≤T) ∧ v%T=0 ∧ minor A B (v/T)=true →
    ∀ fi : Fin 9, let f := (fi.val:ℤ)-4
    (-a≤2*f ∧ 2*f≤a) ∧ (T+f^2)%a=0 →
    ∀ ei : Fin 9, let e := (ei.val:ℤ)-4
    (-a≤2*e ∧ 2*e≤a) ∧ (v/T+e^2)%a=0 ∧ (H+e*f)%a=0 →
    Shape A B a ((T+f^2)/a) ((v/T+e^2)/a) ((H+e*f)/a) e f

  have table11 : scan 11 3 1 := by
    unfold scan Shape
    decide +kernel

  have sqMod {j k x t : ℤ} (hj : 0<j) (h : x ≡ k*t^2 [ZMOD j]) :
      squareMod j k x = true := by
    have hn : 0≤t%j := Int.emod_nonneg _ hj.ne'
    have hl : t%j<j := Int.emod_lt_of_pos _ hj
    apply List.any_eq_true.mpr
    refine ⟨(t%j).toNat, List.mem_range.mpr (by omega),?_⟩
    apply beq_iff_eq.mpr
    rw [Int.toNat_of_nonneg hn]
    have hr : t ≡ t%j [ZMOD j] := by simp [Int.ModEq]
    exact (h.trans ((Int.ModEq.refl _).mul (hr.pow 2))).eq

  /- These two local restrictions are transported by integral basis changes. -/
  let Local (A B k a b c d e f : ℤ) : Prop :=
    (∀ x y z : ℤ, squareMod A k (form a b c d e f x y z) = true) ∧
    (∀ x y z : ℤ, minor A B (dual a b c d e f x y z) = true)

  have bounds {a T D : ℤ} (ha : 0<a) (hT : 0<T) (hD : D≤363)
      (h₁ : 3*a^2≤4*T) (h₂ : 3*T^2≤4*a*D) : a≤9 ∧ T≤66 := by
    have h₃ : 27*a^4 ≤ 64*a*D := by
      nlinarith only [h₂, mul_self_le_mul_self (by positivity) h₁]
    have h₄ : a^3≤(64*363:ℤ)/27 := by
      have h : 27*a^3≤64*363 := by
        apply le_of_mul_le_mul_left _ ha
        nlinarith only [h₃,mul_le_mul_of_nonneg_left hD ha.le]
      omega
    have ha' : a≤9 := by
      by_contra! h
      have : (10:ℤ)^3 ≤ a^3 := pow_le_pow_left₀ (by decide) (by omega) 3
      omega
    exact ⟨ha',by nlinarith [mul_le_mul_of_nonneg_left hD ha.le]⟩

  have terminal {A B k a b c d e f : ℤ}
      (hc : scan A B k) (hbd : A^2*B≤363) (ha : 0<a)
      (hT : 0<a*b-f^2)
      (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=A^2*B)
      (hl : Local A B k a b c d e f)
      (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*(A^2*B))
      (hH : -(a*b-f^2)≤2*(a*d-e*f) ∧ 2*(a*d-e*f)≤a*b-f^2)
      (hf : -a≤2*f ∧ 2*f≤a) (he : -a≤2*e ∧ 2*e≤a) :
      Shape A B a b c d e f := by
    let T := a*b-f^2
    let U := a*c-e^2
    let H := a*d-e*f
    obtain ⟨ha',hT'⟩ := bounds ha hT hbd h₁ h₂
    have haM : squareMod A k a = true := by simpa [form] using hl.1 1 0 0
    have hTM : minor A B T = true := by simpa [T,dual,form] using hl.2 0 0 1
    have hUM : minor A B U = true := by simpa [U,dual,form] using hl.2 0 1 0
    have hi : a*(A^2*B)+H^2 = T*U := by
      unfold T U H
      linear_combination -a * hd
    have hc := hc ⟨a.toNat,by omega⟩
    dsimp only at hc
    rw [Int.toNat_of_nonneg ha.le] at hc
    have hc := hc ⟨ha,haM⟩ ⟨T.toNat,by unfold T;omega⟩
    dsimp only at hc
    rw [Int.toNat_of_nonneg (show 0≤T from hT.le)] at hc
    have hc := hc ⟨hT,h₁,h₂,hTM⟩ ⟨(H+33).toNat,by unfold H;omega⟩
    dsimp only at hc
    rw [show ((H+33).toNat:ℤ)-33=H by unfold H;omega,hi,
      Int.mul_emod_right,Int.mul_ediv_cancel_left _ hT.ne'] at hc
    have hc := hc ⟨hH,rfl,hUM⟩ ⟨(f+4).toNat,by omega⟩
    dsimp only at hc
    rw [show ((f+4).toNat:ℤ)-4=f by omega,show T+f^2=a*b by unfold T;ring,
      Int.mul_emod_right,Int.mul_ediv_cancel_left _ ha.ne'] at hc
    have hc := hc ⟨hf,rfl⟩ ⟨(e+4).toNat,by omega⟩
    dsimp only at hc
    rw [show ((e+4).toNat:ℤ)-4=e by omega,show U+e^2=a*c by unfold U;ring,
      show H+e*f=a*d by unfold H;ring,Int.mul_emod_right,Int.mul_emod_right,
      Int.mul_ediv_cancel_left _ ha.ne',Int.mul_ediv_cancel_left _ ha.ne'] at hc
    exact hc ⟨he,rfl,rfl⟩

  let primitive (x y z : ℤ) : Prop := ∃ r s t : ℤ, r*x+s*y+t*z=1

  let Prepared (A B m : ℤ) : Prop :=
    (∃ x y z : ℤ, A*(x^2+y^2)+B*z^2=m ∧ primitive x y z) ∨
    (∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=m ∧ primitive x y z)

  have fromShape {A B a b c d e f : ℤ}
      (h : Shape A B a b c d e f) (x y z : ℤ) (hprim : primitive x y z) :
      Prepared A B (form a b c d e f x y z) := by
    obtain ⟨r,s,t,hprim⟩ := hprim
    unfold form
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,hd,rfl,rfl⟩
    · exact Or.inl ⟨y,z,x,by ring,s,t,r,by linear_combination hprim⟩
    · right
      rcases hd with rfl | rfl
      · exact ⟨y,z,x,by ring,s,t,r,by linear_combination hprim⟩
      · exact ⟨y,-z,x,by ring,s,-t,r,by linear_combination hprim⟩

  /- Reduce H, then f and e, using upper triangular changes of basis.
  The leading minors are fixed and both local conditions are retained. -/
  have normalize {A B k a b c d e f : ℤ}
      (hc : scan A B k) (hbd : A^2*B≤363) (ha : 0<a)
      (hT : 0<a*b-f^2)
      (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=A^2*B)
      (hl : Local A B k a b c d e f)
      (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*(A^2*B))
      (x y z : ℤ) (hprim : primitive x y z) : Prepared A B (form a b c d e f x y z) := by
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
    have newLocal : Local A B k a b' c' d' e' f' := by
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
    have key := terminal hc hbd ha (by rw [t];exact hT : 0<a*b'-f'^2)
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
  have descent {A B k : ℤ} (hc : scan A B k)
      (hp : 0<A^2*B) (hbd : A^2*B≤363) :
      ∀ n : ℕ, ∀ a b c d e f : ℤ, 0<a → 0<a*b-f^2 →
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=A^2*B →
      Local A B k a b c d e f →
      (a+(a*b-f^2)).toNat≤n →
      ∀ x y z, primitive x y z → Prepared A B (form a b c d e f x y z) := by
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
        have hl' : Local A B k a' a c e (d+i*e) (f+i*a) := by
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
      by_cases h₂ : 4*a*(A^2*B)<3*(a*b-f^2)^2
      · obtain ⟨j,hj⟩ := round_ex (a*d-e*f) (a*b-f^2) ht
        let b' := c+2*j*d+j^2*b
        obtain ⟨ht',hlt⟩ := shorter (u:=a*b'-(e+j*f)^2) ht (mul_pos ha hp)
          (by linarith only [h₂]) hj (by unfold b';linear_combination a*hd)
        have hl' : Local A B k a b' b (d+j*b) f (e+j*f) := by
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
      exact normalize hc hbd ha ht hd hl (le_of_not_gt h₁) (le_of_not_gt h₂) x y z ⟨r,s,t₀,hr⟩

  /- A form representing m whose leading minors are 2Ap and A²D and
  whose determinant is A²B. The square identity for the adjoint is what
  selects the right forms at B. -/
  have construct {A B k m D p t s u : ℤ}
      (hc : scan A B k) (hbd : A^2*B≤363)
      (ha : 0<A) (hb : 0<B) (hd : 0<D) (hp : 0<p)
      (hDB : D ≡ 1 [ZMOD B]) (hm : m ≡ k*u^2 [ZMOD A])
      (he : 2*A*p+B=D*m) (ht : t^2+D=2*p*s) :
      Prepared A B m := by
    have hl : Local A B k (2*A*p) (A*s) m A 0 (A*t) := by
      constructor
      · intro x y z
        apply sqMod (t:=u*z) ha
        rw [mul_pow,←mul_assoc]
        apply Int.ModEq.trans _ (hm.mul_right (z^2))
        rw [Int.modEq_iff_dvd]
        exact ⟨-2*p*x^2-s*y^2-2*y*z-2*t*x*y,by unfold form;ring⟩
      · intro x y z
        let V := dual (2*A*p) (A*s) m A 0 (A*t) x y z
        have hA : A ∣ V := by
          refine ⟨(s*m-A)*x^2+2*p*m*y^2+A*(2*p*s-t^2)*z^2-
            4*A*p*y*z+2*A*t*x*z-2*t*m*x*y,?_⟩
          unfold V dual form
          ring
        have hB : D*V ≡ 1*(A*t*x-m*D*y+A*D*z)^2 [ZMOD B] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-A*s*x^2+m*D*y^2-2*A*D*y*z,?_⟩
          unfold V dual form
          linear_combination (A*s*x^2-m*D*y^2+2*A*D*y*z)*he + A^2*(x^2+D*z^2)*ht
        have hV := (hDB.mul_right V).symm.trans hB
        rw [one_mul V] at hV
        unfold minor
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true (Int.dvd_iff_emod_eq_zero.mp hA),sqMod hb hV⟩
    have hT : 2*A*p*(A*s)-(A*t)^2=A^2*D := by linear_combination -A^2*ht
    have key := descent hc (by positivity) hbd _ (2*A*p) (A*s) m A 0 (A*t)
      (by positivity) (by rw [hT];positivity)
      (by linear_combination m*hT - A^2*he) hl le_rfl 0 0 1 ⟨0,0,1,by decide⟩
    simpa [form] using key

  have build (A B k R m r u : ℕ)
      (hc : scan A B k) (hbd : (A:ℤ)^2*B≤363)
      (hA : Odd A) (hB : Odd B) (hb : B.Prime) (hR : R%8=1) (hRB : R%B=1)
      (hRA : J((R:ℤ) | A)=1) (hr : r%4=1) (hrB : ¬ B ∣ r)
      (hlt : r<4*(B*m)) (he : 2*A*r+B=R*m) (hm : m ≡ k*u^2 [MOD A]) :
      Prepared A B m := by
    obtain ⟨D,p,t,s,hd,hp,hDB,h,ht⟩ :=
      auxiliary A B R m r hA hB hb hR hRB hRA hr hrB hlt he
    apply construct (u:=u) hc hbd (by exact_mod_cast hA.pos) (by exact_mod_cast hb.pos)
      (by exact_mod_cast hd : (0:ℤ)<D) (by exact_mod_cast hp : (0:ℤ)<p) _ _ _ ht
    · have : 1<B := hb.one_lt
      unfold Int.ModEq
      exact_mod_cast hDB.trans (Nat.mod_eq_of_lt this).symm
    · unfold Int.ModEq
      exact_mod_cast hm
    · exact_mod_cast h

  have seed {m : ℕ} (hm : m%24=1)
      (hm' : m%11=1 ∨ m%11=4 ∨ m%11=9 ∨ m%11=5 ∨ m%11=3) :
      Prepared 11 3 m := by
    rcases hm' with h|h|h|h|h
    · exact build 11 3 1 25 m ((25*m-3)/22) 1 table11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) (by omega) (by omega) (by omega) (by unfold Nat.ModEq;norm_num;omega)
    · exact build 11 3 1 97 m ((97*m-3)/22) 2 table11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) (by omega) (by omega) (by omega) (by unfold Nat.ModEq;norm_num;omega)
    · exact build 11 3 1 169 m ((169*m-3)/22) 3 table11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) (by omega) (by omega) (by omega) (by unfold Nat.ModEq;norm_num;omega)
    · exact build 11 3 1 49 m ((49*m-3)/22) 4 table11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) (by omega) (by omega) (by omega) (by unfold Nat.ModEq;norm_num;omega)
    · exact build 11 3 1 1 m ((1*m-3)/22) 5 table11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by omega) (by omega) (by omega) (by omega) (by unfold Nat.ModEq;norm_num;omega)
  exact seed hM hM'

end ElevenThree

/-
Finite verification for mixed polygonal sums

Shift bit masks across the intervals between consecutive polygonal numbers.
The two static indices allow one second polygonal number and either sign of
the last generalized polygonal number.
-/

namespace PolygonCheck

theorem jump (k x : ℕ) :
    Nat.polygonalNumber k (x+1)=Nat.polygonalNumber k x+((k-2)*x+1) := by
  have h (x : ℕ) : 2*Nat.polygonalNumber k x=(k-2)*x*(x-1)+2*x := by
    unfold Nat.polygonalNumber
    rw [mul_add,Nat.mul_div_cancel']
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self x)) _
  have h₁ := h (x+1)
  have h₂ := h x
  have he : (k-2)*(x+1)*(x+1-1)=(k-2)*x*(x-1)+2*((k-2)*x) := by
    cases x <;> simp only [Nat.add_sub_cancel,Nat.zero_sub] <;> ring
  omega

theorem mono (k : ℕ) : Monotone (Nat.polygonalNumber k) :=
  monotone_nat_of_le_succ (fun x => by rw [jump];omega)

/-- Each set bit has a witness. Cutting off the high bits at any stage is sound. -/
theorem sweep {k m b s i x j d : ℕ} :
    let W := Nat.polygonalNumber k
    let Y := fun y : ℕ => Nat.generalizedPolygonalNumber k (-(y:ℤ))
    let Z := Nat.generalizedPolygonalNumber m
    let gap := fun y : ℕ => (k-2)*y+1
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
      ∃ x y : ℕ, ∃ z : ℤ, W x + Y y + Z z=n := by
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
  have step (t : ℕ) : W (t+1)=W t+gap t := jump k t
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
  have hm : Monotone W := mono k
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

end PolygonCheck

/- Polygonal summands of orders 5, 5 and 13, with the two signs prescribed. -/

namespace PolygonCheck

set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
theorem pair513 : ∀ n : ℕ, n≤1000000000 →
    ∃ x y : ℕ, ∃ z : ℤ, Nat.polygonalNumber 5 x +
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) + Nat.generalizedPolygonalNumber 13 z=n := by
  intro n hn
  by_cases h0 : n<8638800
  · exact sweep (k:=5) (m:=13) (b:=0) (s:=0) (i:=2400) (x:=401) (j:=193) (d:=263265)
      (by decide +kernel) n (by change 0≤n;omega) (by change n<8638800;omega)
  by_cases h1 : n<34557600
  · exact sweep (k:=5) (m:=13) (b:=2351) (s:=49) (i:=2449) (x:=534) (j:=329) (d:=664679)
      (by decide +kernel) n (by change 8638800≤n;omega) (by change n<34557600;omega)
  by_cases h2 : n<77756400
  · exact sweep (k:=5) (m:=13) (b:=4748) (s:=52) (i:=2452) (x:=773) (j:=372) (d:=957124)
      (by decide +kernel) n (by change 34557600≤n;omega) (by change n<77756400;omega)
  by_cases h3 : n<138235200
  · exact sweep (k:=5) (m:=13) (b:=7150) (s:=50) (i:=2450) (x:=781) (j:=481) (d:=1340265)
      (by decide +kernel) n (by change 77756400≤n;omega) (by change n<138235200;omega)
  by_cases h4 : n<215994000
  · exact sweep (k:=5) (m:=13) (b:=9542) (s:=58) (i:=2458) (x:=998) (j:=479) (d:=2039257)
      (by decide +kernel) n (by change 138235200≤n;omega) (by change n<215994000;omega)
  by_cases h5 : n<311032800
  · exact sweep (k:=5) (m:=13) (b:=11939) (s:=61) (i:=2461) (x:=1088) (j:=522) (d:=2499732)
      (by decide +kernel) n (by change 215994000≤n;omega) (by change n<311032800;omega)
  by_cases h6 : n<423351600
  · exact sweep (k:=5) (m:=13) (b:=14351) (s:=49) (i:=2449) (x:=1246) (j:=598) (d:=2291122)
      (by decide +kernel) n (by change 311032800≤n;omega) (by change n<423351600;omega)
  by_cases h7 : n<552950400
  · exact sweep (k:=5) (m:=13) (b:=16744) (s:=56) (i:=2456) (x:=1307) (j:=627) (d:=3188865)
      (by decide +kernel) n (by change 423351600≤n;omega) (by change n<552950400;omega)
  by_cases h8 : n<699829200
  · exact sweep (k:=5) (m:=13) (b:=19142) (s:=58) (i:=2458) (x:=1231) (j:=757) (d:=3440342)
      (by decide +kernel) n (by change 552950400≤n;omega) (by change n<699829200;omega)
  by_cases h9 : n<863988000
  · exact sweep (k:=5) (m:=13) (b:=21547) (s:=53) (i:=2453) (x:=1319) (j:=812) (d:=3806613)
      (by decide +kernel) n (by change 699829200≤n;omega) (by change n<863988000;omega)
  exact sweep (k:=5) (m:=13) (b:=23942) (s:=58) (i:=1879) (x:=1324) (j:=814) (d:=4287463)
    (by decide +kernel) n (by change 863988000≤n;omega) (by change n<1000073151;omega)

end PolygonCheck

/- Convert the finite results to the count in A253187 and to the diagonal equation. -/

namespace PolygonCheck

theorem twice {m : ℕ} (h : 4 ≤ m) (x : ℤ) :
    2*(Nat.generalizedPolygonalNumber m x : ℤ)=
    ((m:ℤ)-2)*x^2-((m:ℤ)-4)*x := by
  let f := ((m:ℤ)-2)*x^2-((m:ℤ)-4)*x
  have h₁ : x≤x^2 := by
    rcases (show x≤0 ∨ 1≤x by omega) with hh|hh <;> nlinarith [sq_nonneg x]
  have h₀ : 0≤f := by
    unfold f
    nlinarith [mul_nonneg (show 0≤(m:ℤ)-4 by omega) (sub_nonneg.mpr h₁),sq_nonneg x]
  have hd : 2 ∣ f := by
    rw [show f=((m:ℤ)-2)*(x*(x-1))+2*x by unfold f;ring]
    exact dvd_add (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self x)) _)
      (dvd_mul_right _ _)
  rw [Nat.generalizedPolygonalNumber,if_pos (by omega : 3 ≤ m)]
  change 2*((f/2).toNat:ℤ)=f
  rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' hd]

theorem first (x : ℕ) : 2*(Nat.polygonalNumber 5 x:ℤ)=3*(x:ℤ)^2-x := by
  have hd : 2 ∣ 3*x*(x-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self x)) _
  have hw := congrArg (fun a : ℕ => (a:ℤ)) (Nat.mul_div_cancel' hd)
  cases x with
  | zero => norm_num [Nat.polygonalNumber]
  | succ n =>
    rw [Nat.polygonalNumber]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      show 5-2=(3:ℕ) by decide] at hw ⊢
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hw
    linear_combination hw

theorem finiteDiagonal (n : ℕ) (hn : n≤1000000000) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=264*(n:ℤ)+265 := by
  obtain ⟨x,y,z,he⟩ := pair513 n hn
  have hy := twice (m:=5) (by decide) (-(y:ℤ))
  have hz := twice (m:=13) (by decide) z
  rw [←he]
  push_cast
  exact ⟨6*x-1,6*y+1,22*z-9,by linear_combination -132*(first x) - 132*hy - 132*hz⟩

end PolygonCheck

/- An elementary transfer at seven. -/

namespace ElevenThree

/-- Remove common factors of seven in the binary norm, retaining its value. -/
theorem primitiveAtSeven : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
    (x≠0 ∨ y≠0) →
    ∃ u v : ℤ, u^2+u*v+v^2=x^2+x*y+y^2 ∧ (u%7≠0 ∨ v%7≠0) := by
  intro n
  induction n with
  | zero => intro x y h hn;omega
  | succ n ih =>
    intro x y h hn
    by_cases hr : x%7≠0 ∨ y%7≠0
    · exact ⟨x,y,rfl,hr⟩
    obtain ⟨a,ha⟩ : (7:ℤ) ∣ x := ⟨x/7,by omega⟩
    obtain ⟨b,hb⟩ : (7:ℤ) ∣ y := ⟨y/7,by omega⟩
    obtain ⟨u,v,he,hw⟩ := ih a b (by omega) (by omega)
    rw [ha,hb]
    by_cases hu : (8*u+3*v)%7=0
    · exact ⟨8*v+3*u,5*u-3*v,by linear_combination 49*he,by omega⟩
    · exact ⟨8*u+3*v,5*v-3*u,by linear_combination 49*he,Or.inl hu⟩

theorem hitSeven {x y z : ℤ} (h : (x+z)%7=0) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=z^2+22*(x^2+x*y+y^2) := by
  obtain ⟨t,ht⟩ : (7:ℤ) ∣ x+z := ⟨(x+z)/7,by omega⟩
  rw [show z=7*t-x by omega]
  exact ⟨x+y+t,t-y,3*t-2*x,by ring⟩

set_option maxHeartbeats 900000 in
theorem choiceSeven {x y z : ℤ} (h : x%7≠0 ∨ y%7≠0)
    (hs : let r := (z^2+22*(x^2+x*y+y^2))%7
          r=1 ∨ r=2 ∨ r=4) :
    (x+z)%7=0 ∨ (x-z)%7=0 ∨ (y+z)%7=0 ∨ (y-z)%7=0 ∨
      (x+y+z)%7=0 ∨ (x+y-z)%7=0 := by
  have table : ∀ a b c : Fin 7, let i := (a.val:ℤ); let j := (b.val:ℤ); let k := (c.val:ℤ)
      let r := (k^2+22*(i^2+i*j+j^2))%7
      i≠0 ∨ j≠0 → r=1 ∨ r=2 ∨ r=4 →
      (i+k)%7=0 ∨ (i-k)%7=0 ∨ (j+k)%7=0 ∨ (j-k)%7=0 ∨
      (i+j+k)%7=0 ∨ (i+j-k)%7=0 := by decide +kernel
  have e (a : ℤ) : ((a%7).toNat:ℤ)=a%7 := by omega
  have key := table ⟨(x%7).toNat,by omega⟩ ⟨(y%7).toNat,by omega⟩ ⟨(z%7).toNat,by omega⟩
  simp only [e] at key
  have hx := Int.mod_modEq x 7
  have hy := Int.mod_modEq y 7
  have hz := Int.mod_modEq z 7
  have he := (hz.pow 2).add ((((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)).mul_left 22)
  have key := key h (by rw [he.eq];exact hs)
  omega

theorem transferSeven {x y z m : ℤ} (h : z^2+22*(x^2+x*y+y^2)=m)
    (hn : x≠0 ∨ y≠0) (hr : m%7=1 ∨ m%7=2 ∨ m%7=4) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=m := by
  obtain ⟨a,b,he,hp⟩ := primitiveAtSeven _ x y le_rfl hn
  have he : z^2+22*(a^2+a*b+b^2)=m := by rw [he,h]
  have hh := choiceSeven (z:=z) hp (by dsimp only;rw [he];exact hr)
  rcases hh with t|t|t|t|t|t
  · rw [←he]; exact hitSeven t
  · rw [show m=(-z)^2+22*(a^2+a*b+b^2) by linear_combination -he]
    exact hitSeven (show (a + -z)%7=0 by omega)
  · rw [show m=z^2+22*(b^2+b*a+a^2) by linear_combination -he]
    exact hitSeven t
  · rw [show m=(-z)^2+22*(b^2+b*a+a^2) by linear_combination -he]
    exact hitSeven (show (b + -z)%7=0 by omega)
  · rw [show m=z^2+22*((a+b)^2+(a+b)*(-b)+(-b)^2) by linear_combination -he]
    exact hitSeven t
  · rw [show m=(-z)^2+22*((a+b)^2+(a+b)*(-b)+(-b)^2) by linear_combination -he]
    exact hitSeven (show (a+b + -z)%7=0 by omega)

theorem splitSeven {m : ℤ} (hm : 1 < m) (hr : m%7=1 ∨ m%7=2 ∨ m%7=4)
    (hp : (∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=m ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1) ∨
    (∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=m ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1)) : ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=m := by
  rcases hp with ⟨x,y,z,he,-⟩|⟨x,y,z,he,r,s,t,ht⟩
  · exact ⟨x,y,z,he⟩
  apply transferSeven he _ hr
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  simp only [mul_zero, zero_add, zero_pow (by decide : (2:ℕ)≠0)] at ht he
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm z t |>.trans ht) with hz | hz <;>
    rw [hz] at he <;> norm_num at he <;> omega

end ElevenThree

/- Binary forms of determinant three and a choice of basis. -/

namespace ElevenThree

theorem shorterBinary {a T u r : ℤ} (ha : 0<a) (hT : 0<T)
    (h : 4*T<3*a^2) (hr : -a≤2*r ∧ 2*r≤a)
    (hu : a*u=T+r^2) : 0<u ∧ u<a := by
  have : 4*r^2≤a^2 := by nlinarith [hr.1,hr.2]
  constructor
  · apply (mul_pos_iff_of_pos_left ha).mp
    nlinarith [sq_nonneg r]
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith

theorem binary : ∀ n : ℕ, ∀ a b c : ℤ, 0<a → 2 ∣ a → 2 ∣ b →
    a*b-c^2=3 → a.toNat≤n →
    ∀ x y : ℤ, ∃ s t : ℤ, a*s^2+2*c*s*t+b*t^2=2*(x^2+x*y+y^2) := by
  intro n
  induction n with
  | zero => intro a b c ha _ _ _ hn;omega
  | succ n ih =>
    intro a b c ha ha2 hb2 he hn x y
    obtain ⟨k,hk⟩ := round_ex c a ha
    let d := c+k*a
    let b' := b+2*k*c+k^2*a
    have hb2' : 2 ∣ b' := dvd_add (dvd_add hb2 (by rw [mul_assoc];exact dvd_mul_right _ _))
      (dvd_mul_of_dvd_right ha2 _)
    have ht : a*b'-d^2=3 := by unfold b' d;linear_combination he
    have hd : -a≤2*d ∧ 2*d≤a := hk
    by_cases h : 2<a
    · obtain ⟨hb',hlt⟩ := shorterBinary (u:=b') ha (by decide : (0:ℤ)<3)
        (by nlinarith) hd (by linarith)
      obtain ⟨s,t,hs⟩ := ih b' a d hb' hb2' ha2 (by rw [mul_comm];exact ht) (by omega) x y
      unfold b' d at hs
      exact ⟨t+k*s,s,by linear_combination hs⟩
    have ha' : a=2 := by omega
    have hd' : d = -1 ∨ d=0 ∨ d=1 := by omega
    have key : ∃ s t : ℤ, a*s^2+2*d*s*t+b'*t^2=2*(x^2+x*y+y^2) := by
      rcases hd' with hm|hm|hm <;> rw [ha',hm] at ht ⊢
      · exact ⟨x,-y,by rw [show b'=2 by norm_num at ht;omega];ring⟩
      · norm_num at ht;omega
      · exact ⟨x,y,by rw [show b'=2 by norm_num at ht;omega];ring⟩
    obtain ⟨s,t,hs⟩ := key
    unfold b' d at hs
    exact ⟨s+k*t,t,by linear_combination hs⟩

theorem coprime {p : ℕ} {a : ℤ} (hp : p.Prime) (h : ¬(p:ℤ) ∣ a) :
    IsCoprime (p:ℤ) a := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_left (p:ℤ) a
  rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hd) with he|he
  · exact he
  · have hd' := Int.gcd_dvd_right (p:ℤ) a
    rw [he] at hd'
    exact (h hd').elim

theorem unimodular {x y z : ℤ} (hx : x≠0) (h : ∃ r s t : ℤ, r*x+s*y+t*z=1) :
    ∃ a b c d e f : ℤ, x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1 := by
  let g := (x.gcd y:ℤ)
  have hg : g≠0 := by unfold g;exact_mod_cast Int.gcd_ne_zero_left (b:=y) hx
  obtain ⟨X,hX⟩ : g ∣ x := Int.gcd_dvd_left x y
  obtain ⟨Y,hY⟩ : g ∣ y := Int.gcd_dvd_right x y
  let u := x.gcdA y
  let v := x.gcdB y
  have hu : g=x*u+y*v := Int.gcd_eq_gcd_ab x y
  have hv : X*u+Y*v=1 := by
    apply mul_left_cancel₀ hg
    linear_combination -hu - u*hX - v*hY
  obtain ⟨r,s,t,ht⟩ := h
  exact ⟨-v,u,0,-t*X,-t*Y,r*X+s*Y,by
    linear_combination ht - r*hX - s*hY + (r*X+s*Y)*(-hu) + z*t*hv⟩

/-- Extend the first column to a basis with the last column perpendicular
to it modulo p. -/
theorem chooseBasis {p : ℕ} (hp : p.Prime) {x y z : ℤ} (hx : x≠0) (h : ∃ r s t : ℤ, r*x+s*y+t*z=1) :
    ∃ a b c d e f j : ℤ, x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1 ∧
    11*(x*d+y*e)+3*z*f=p*j := by
  obtain ⟨a,b,c,d,e,f,he⟩ := unimodular hx h
  by_cases hd : (p:ℤ) ∣ 11*(x*d+y*e)+3*z*f
  · obtain ⟨j,hj⟩ := hd
    exact ⟨a,b,c,d,e,f,j,he,hj⟩
  obtain ⟨r,s,hs⟩ := coprime hp hd
  let l := 11*(x*a+y*b)+3*z*c
  let k := s*l
  refine ⟨d,e,f,k*d-a,k*e-b,k*f-c,-r*l,by linear_combination he,?_⟩
  unfold k l
  linear_combination (11*(x*a+y*b)+3*z*c)*hs

end ElevenThree

/- Projection onto the orthogonal complement of a primitive square. -/

namespace ElevenThree

theorem sqEight (x : ℤ) : x^2%8 = 0 ∨ x^2%8 = 1 ∧ x%2=1 ∨ x^2%8=4 := by
  have h := ((Int.mod_modEq x 8).pow 2).eq
  have hu : 0≤x%8 := by omega
  have hv : x%8<8 := by omega
  rw [←h]
  interval_cases hx : x%8 <;> norm_num <;> omega

theorem oddTriple {p x y z : ℤ} (hp : p%2=1)
    (h : 11*(x^2+y^2)+3*z^2=p^2) : x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have sp : p^2%8=1 := by
    have h := ((Int.mod_modEq p 8).pow 2).eq
    have hu : 0≤p%8 := by omega
    have hv : p%8<8 := by omega
    rw [←h]
    interval_cases hx : p%8 <;> norm_num <;> omega
  have hx := sqEight x
  have hy := sqEight y
  have hz := sqEight z
  omega

theorem sqTwo (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem parity {x y z a b c p j : ℤ}
    (hp : p%2=1) (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (h : 11*(x*a+y*b)+3*z*c=p*j) : 2 ∣ 11*(a^2+b^2)+3*c^2-j^2 := by
  obtain ⟨hx,hy,hz⟩ := oddTriple hp hw
  have hx' : x ≡ 1 [ZMOD 2] := hx
  have hy' : y ≡ 1 [ZMOD 2] := hy
  have hz' : z ≡ 1 [ZMOD 2] := hz
  have hp' : p ≡ 1 [ZMOD 2] := hp
  have he := (((hx'.mul_right a).add (hy'.mul_right b)).mul_left 11).add
    ((hz'.mul_right c).mul_left 3)
  rw [mul_assoc 3] at h
  rw [h] at he
  have h' := ((hp'.mul_right j).symm.trans he).eq
  have ha := sqTwo a
  have hb := sqTwo b
  have hc := sqTwo c
  have hj := sqTwo j
  omega

theorem project {x y z a b c p j : ℤ}
    (hp : p%2=1) (hp' : ¬11 ∣ p)
    (hw : 11*(x^2+y^2)+3*z^2=p^2) (h : 11*(x*a+y*b)+3*z*c=p*j) :
    ∃ u : ℤ, 11*(a^2+b^2)+3*c^2-j^2=11*u ∧ 0≤u ∧ 2 ∣ u := by
  have he : p^2*(11*(a^2+b^2)+3*c^2-j^2)=
      11*(11*(x*b-y*a)^2+3*(x*c-z*a)^2+3*(y*c-z*b)^2) := by
    linear_combination -(11*(a^2+b^2)+3*c^2)*hw+(11*(x*a+y*b)+3*z*c+p*j)*h
  have h₁ : Prime (11:ℤ) := by norm_num
  have hdiv : (11:ℤ) ∣ 11*(a^2+b^2)+3*c^2-j^2 := by
    have hh : (11:ℤ) ∣ p^2*(11*(a^2+b^2)+3*c^2-j^2) := ⟨_,he⟩
    apply (h₁.dvd_or_dvd hh).resolve_left
    exact fun he' => hp' (h₁.dvd_of_dvd_pow he')
  obtain ⟨u,hu⟩ := hdiv
  have hh := parity hp hw h
  have hpn : p≠0 := by omega
  have hnn : 0≤11*(a^2+b^2)+3*c^2-j^2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hpn)
    rw [he]
    positivity
  exact ⟨u,hu,by omega,by omega⟩

end ElevenThree

/- An integral similitude from the hexagonal companion to the diagonal form. -/

namespace ElevenThree

set_option maxHeartbeats 850000 in
theorem binaryGram {x y z a b c d e f j p : ℤ}
    (hp : p%2=1) (hp' : ¬11 ∣ p)
    (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (he : x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1)
    (hj : 11*(x*d+y*e)+3*z*f=p*j) :
    ∃ r A B C : ℤ, 11*(x*a+y*b)+3*z*c=r ∧
      p^2*(11*(a^2+b^2)+3*c^2)-r^2=11*A ∧
      11*(d^2+e^2)+3*f^2-j^2=11*B ∧
      p*(11*(a*d+b*e)+3*c*f)-r*j=11*C ∧
      0<A ∧ 2 ∣ A ∧ 2 ∣ B ∧ A*B-C^2=3 := by
  let r := 11*(x*a+y*b)+3*z*c
  let U := 11*(a^2+b^2)+3*c^2
  let V := 11*(d^2+e^2)+3*f^2
  let W := 11*(a*d+b*e)+3*c*f
  have ht : (p^2*U-r^2)*(V-j^2)-(p*W-r*j)^2=363 := by
    unfold r U V W
    linear_combination -((11*(a^2+b^2)+3*c^2)*(11*(d^2+e^2)+3*f^2)-
        (11*(a*d+b*e)+3*c*f)^2)*hw +
      ((11*(x*d+y*e)+3*z*f+p*j)*(11*(a^2+b^2)+3*c^2)-
        2*(11*(a*d+b*e)+3*c*f)*(11*(x*a+y*b)+3*z*c))*hj +
      363*(x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)+1)*he
  obtain ⟨A,hA,hA₀,hA₂⟩ := project (a:=p*a) (b:=p*b) (c:=p*c) (j:=r)
    hp hp' hw (by unfold r;ring)
  rw [show 11*((p*a)^2+(p*b)^2)+3*(p*c)^2=p^2*U by unfold U;ring] at hA
  obtain ⟨B,hB,-,hB₂⟩ := project hp hp' hw hj
  change V-j^2=11*B at hB
  rw [hA,hB] at ht
  have h₁ : Prime (11:ℤ) := by norm_num
  have hd : (11:ℤ) ∣ (p*W-r*j)^2 := ⟨11*A*B-33,by linarith⟩
  obtain ⟨C,hC⟩ := h₁.dvd_of_dvd_pow hd
  rw [hC] at ht
  have hg : A*B-C^2=3 := by linarith
  refine ⟨r,A,B,C,rfl,hA,hB,hC,?_,hA₂,hB₂,hg⟩
  by_contra! h
  rw [show A=0 by omega] at hg
  nlinarith [sq_nonneg C]

theorem recombine {x y z a b c d e f j p r A B C s t i k l : ℤ}
    (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (hr : 11*(x*a+y*b)+3*z*c=r)
    (hj : 11*(x*d+y*e)+3*z*f=p*j)
    (hA : p^2*(11*(a^2+b^2)+3*c^2)-r^2=11*A)
    (hB : 11*(d^2+e^2)+3*f^2-j^2=11*B)
    (hC : p*(11*(a*d+b*e)+3*c*f)-r*j=11*C)
    (hs : A*s^2+2*C*s*t+B*t^2=2*(i^2+i*k+k^2)) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=p^2*((l+r*s+j*t)^2+22*(i^2+i*k+k^2)) := by
  refine ⟨l*x+p*(p*a*s+d*t), l*y+p*(p*b*s+e*t),l*z+p*(p*c*s+f*t),?_⟩
  linear_combination l^2*hw+2*l*p^2*s*hr+2*l*p*t*hj+
    p^2*s^2*hA+p^2*t^2*hB+2*p^2*s*t*hC+11*p^2*hs

/-- A primitive representation of p² gives a map of multiplier p² for
every value of the companion. Orthogonal projection in the chosen basis
leaves an even binary form of determinant three after rescaling. -/
theorem neighbor {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hn : ¬11 ∣ p)
    {x y z : ℤ} (hw : 11*(x^2+y^2)+3*z^2=(p:ℤ)^2) (h : ∃ r s t : ℤ, r*x+s*y+t*z=1)
    (i k q : ℤ) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=(p:ℤ)^2*(q^2+22*(i^2+i*k+k^2)) := by
  have ho' : (p:ℤ)%2=1 := by omega
  have hx := (oddTriple ho' hw).1
  obtain ⟨a,b,c,d,e,f,j,he,hj⟩ := chooseBasis hp (by omega : x≠0) h
  obtain ⟨r,A,B,C,hr,hA,hB,hC,ha,ha',hb,hg⟩ := binaryGram ho' (by omega) hw he hj
  obtain ⟨s,t,hs⟩ := binary _ A B C ha ha' hb hg le_rfl i k
  have hv := recombine (l:=q-r*s-j*t) hw hr hj hA hB hC hs
  rwa [show q-r*s-j*t+r*s+j*t=q by ring] at hv

end ElevenThree

/- Recover the diagonal representation at every nonsquarefree index. -/

namespace ElevenThree

theorem primePrimitive {p : ℕ} (hp : p.Prime)
    {x y z : ℤ} (hw : 11*(x^2+y^2)+3*z^2=(p:ℤ)^2) : ∃ r s t : ℤ, r*x+s*y+t*z=1 := by
  let g := (x.gcd y:ℤ)
  have h : IsCoprime g z := by
    rw [Int.isCoprime_iff_gcd_eq_one,Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hq'
    have hd : (q:ℤ) ∣ (g.gcd z:ℤ) := by exact_mod_cast hq'
    have h1 := hd.trans (Int.gcd_dvd_left _ _)
    have hx := h1.trans (Int.gcd_dvd_left x y)
    have hy := h1.trans (Int.gcd_dvd_right x y)
    have hz := hd.trans (Int.gcd_dvd_right _ _)
    have hd' : (q:ℤ) ∣ (p:ℤ)^2 := by
      rw [←hw]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide))) _)
        (dvd_mul_of_dvd_right (dvd_pow hz (by decide)) _)
    have he : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp <|
      Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd')
    subst q
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    have he : 11*(a^2+b^2)+3*c^2=1 := by
      apply mul_left_cancel₀ (show (p:ℤ)^2≠0 by have := hp.pos;positivity)
      linear_combination hw
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    omega
  obtain ⟨r,s,hs⟩ := h
  refine ⟨r*x.gcdA y,r*x.gcdB y,s,?_⟩
  unfold g at hs
  rw [Int.gcd_eq_gcd_ab] at hs
  linear_combination hs

theorem squareRep {p : ℕ} (hp : p.Prime)
    (h₂ : p^2%24=1) (h₁ : p^2%11=1 ∨ p^2%11=4 ∨ p^2%11=9 ∨ p^2%11=5 ∨ p^2%11=3) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=(p:ℤ)^2 := by
  by_cases h7 : 7 ∣ p
  · have he := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7
    exact ⟨1,1,3,by rw [←he];norm_num⟩
  have hr : (p^2)%7=1 ∨ (p^2)%7=2 ∨ (p^2)%7=4 := by
    rw [Nat.pow_mod]
    have h : 1≤p%7 := by omega
    have hh : p%7<7 := by omega
    interval_cases p%7 <;> norm_num
  have hlt : (1:ℤ)<(p:ℤ)^2 := by
    have := hp.two_le
    nlinarith [(show (2:ℤ)≤p by omega)]
  have key := allSeeds h₂ h₁
  push_cast at key
  apply splitSeven hlt _ key
  exact_mod_cast hr

theorem residues {p m : ℕ} (h₂ : (p^2*m)%24=1) (h₁ : (p^2*m)%11=1) :
    p%2=1 ∧ ¬11 ∣ p ∧ p^2%24=1 ∧ m%24=1 ∧
    (p^2%11=1 ∨ p^2%11=4 ∨ p^2%11=9 ∨ p^2%11=5 ∨ p^2%11=3) ∧
    (m%11=1 ∨ m%11=4 ∨ m%11=9 ∨ m%11=5 ∨ m%11=3) := by
  have h₂' : p%2=1 ∧ p^2%24=1 ∧ m%24=1 := by
    rw [Nat.mul_mod,Nat.pow_mod] at h₂
    have ht : ∀ a b : Fin 24, (a.val^2%24*b.val)%24=1 →
        a.val%2=1 ∧ a.val^2%24=1 ∧ b.val=1 := by decide +kernel
    have h := ht ⟨p%24,by omega⟩ ⟨m%24,by omega⟩ h₂
    dsimp only at h
    rw [Nat.pow_mod]
    omega
  rw [Nat.mul_mod,Nat.pow_mod] at h₁
  have ht : ∀ a b : Fin 11, (a.val^2%11*b.val)%11=1 →
      a.val≠0 ∧ (a.val^2%11=1 ∨ a.val^2%11=4 ∨ a.val^2%11=9 ∨
        a.val^2%11=5 ∨ a.val^2%11=3) ∧
      (b.val=1 ∨ b.val=4 ∨ b.val=9 ∨ b.val=5 ∨ b.val=3) := by decide +kernel
  have h := ht ⟨p%11,by omega⟩ ⟨m%11,by omega⟩ h₁
  dsimp only at h
  refine ⟨h₂'.1,by omega,h₂'.2.1,h₂'.2.2,?_,h.2.2⟩
  simp only [Nat.pow_mod p 2 11]
  exact h.2.1

theorem repeated {N : ℕ} (h₂ : N%24=1) (h₁ : N%11=1) (hs : ¬Squarefree N) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=(N:ℤ) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,he⟩ := hs
  rw [←sq] at he
  rw [he] at h₂ h₁ ⊢
  obtain ⟨ho,hn,hp₂,hm₂,hp₁,hm₁⟩ := residues h₂ h₁
  push_cast
  rcases allSeeds hm₂ hm₁ with ⟨x,y,z,h,-⟩|⟨x,y,z,h,-⟩
  · exact ⟨p*x,p*y,p*z,by linear_combination (p:ℤ)^2*h⟩
  · obtain ⟨u,v,w,hp'⟩ := squareRep hp hp₂ hp₁
    rw [←h]
    exact neighbor hp ho hn hp' (primePrimitive hp hp') x y z

end ElevenThree

/- Consequences at 264n+265. -/

namespace ElevenThree

theorem diagonal (n : ℕ)
    (h : n≤1000000000 ∨ ¬Squarefree (264*n+265) ∨
         n%5=0 ∨ n%5=2 ∨ n%5=3 ∨
         (264*n+265)%7=1 ∨ (264*n+265)%7=2 ∨ (264*n+265)%7=4) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=264*(n:ℤ)+265 := by
  let m := 264*n+265
  have hm : m%24=1 := by unfold m;omega
  have h₁ : m%11=1 := by unfold m;omega
  have hs := allSeeds hm (Or.inl h₁)
  have hn : (m:ℤ)=264*(n:ℤ)+265 := by unfold m;push_cast;rfl
  rw [←hn]
  by_cases hb : n≤1000000000
  · rw [hn];exact PolygonCheck.finiteDiagonal n hb
  by_cases hf : Squarefree m
  · by_cases h₇ : (m:ℤ)%7=1 ∨ (m:ℤ)%7=2 ∨ (m:ℤ)%7=4
    · exact splitSeven (by omega) h₇ hs
    rcases hs with ⟨x,y,z,e,-⟩ | ⟨x,y,z,e,-⟩
    · exact ⟨x,y,z,e⟩
    have h₅ : (m:ℤ)%5=0 ∨ (m:ℤ)%5=2 ∨ (m:ℤ)%5=3 := by
      have hh := (h.resolve_left hb).resolve_left (not_not.mpr hf)
      rcases hh with h|h|h|h
      · left
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · right;right
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · right;left
        rw [hn,show 264*(n:ℤ)+265=5*(53*(n:ℤ)+53)-n by ring]
        omega
      · exact (h₇ (by exact_mod_cast (show m%7=1 ∨ m%7=2 ∨ m%7=4 from h))).elim
    obtain ⟨u,v,w,hw⟩ := OMA.PolygonalLocal.companion_thirteen_transfer e h₅
    exact ⟨u,v,w,by linarith only [hw]⟩
  exact repeated hm h₁ hf

end ElevenThree

namespace TwoPrimes

theorem chart {q : ℕ} [Fact q.Prime] {r : ℕ} (hr : 2*r=q+1)
    {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod q, v^2= -3*M) :
    ∃ (s : ZMod q) (i : Bool), s≠0 ∧ (if i then 1 else 0)=s*x ∧
      let A := s*x
      let B := s*y
      let C := s*z
      let n := -3*(C^2+22*(A^2+A*B+B^2))
      n^r=n := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨s,i,hs,hi⟩ : ∃ (s : ZMod q) (i : Bool), s≠0 ∧
      (if i then 1 else 0)=s*x := by
    by_cases h : (x:ZMod q)=0
    · exact ⟨1,false,one_ne_zero,by simp [h]⟩
    exact ⟨(x:ZMod q)⁻¹,true,inv_ne_zero h,by simp [h]⟩
  refine ⟨s,i,hs,hi,?_⟩
  dsimp only
  have h := congrArg (fun u : ℤ => (u:ZMod q)) he
  push_cast at h
  have hw : -3*((s*z)^2+22*((s*x)^2+(s*x)*(s*y)+(s*y)^2))=(s*v)^2 := by
    linear_combination -3*s^2*h-s^2*hv
  rw [hw,←pow_mul,hr,pow_succ,ZMod.pow_card,sq]

theorem unscale {q : ℕ} [Fact q.Prime] {t : ZMod q} (ht : t≠0)
    {x : ℤ} (h : t*x=0) : (q:ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ((mul_eq_zero.mp h).resolve_left ht)

end TwoPrimes

/- Transfer when both 17 and 23 have a square root of −3M. -/

namespace TwoPrimes

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes17_17 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 17, v^2= -3*M) :
    17 ∣ x-6*y-z ∨ 17 ∣ x+7*y-z ∨ 17 ∣ x-3*y+3*z ∨
    17 ∣ x+4*y+3*z ∨ 17 ∣ x+5*y-5*z ∨ 17 ∣ x-4*y-5*z ∨
    17 ∣ x-4*y+5*z ∨ 17 ∣ x+5*y+5*z ∨ 17 ∣ x+4*y-3*z ∨
    17 ∣ x-3*y-3*z ∨ 17 ∣ x+7*y+z ∨ 17 ∣ x-6*y+z ∨
    17 ∣ y+6*z ∨ 17 ∣ y-6*z ∨ 17 ∣ x+6*z ∨
    17 ∣ x+y+6*z ∨ 17 ∣ x-6*z ∨ 17 ∣ x+y-6*z := by
  have table : ∀ (i : Bool) (y z : ZMod 17),
      let x : ZMod 17 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^9=h →
      x-6*y-z=0 ∨ x+7*y-z=0 ∨ x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨
      x+5*y-5*z=0 ∨ x-4*y-5*z=0 ∨ x-4*y+5*z=0 ∨ x+5*y+5*z=0 ∨
      x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨ x+7*y+z=0 ∨ x-6*y+z=0 ∨
      y+6*z=0 ∨ y-6*z=0 ∨ x+6*z=0 ∨ x+y+6*z=0 ∨
      x-6*z=0 ∨ x+y-6*z=0 := by decide +kernel
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=9) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=17) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=17) hu;push_cast;linear_combination hk

set_option maxHeartbeats 3500000 in
theorem forbidden17 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬17 ∣ x-6*y-z ∧ ¬17 ∣ x+7*y-z ∧ ¬17 ∣ x-3*y+3*z ∧
    ¬17 ∣ x+4*y+3*z ∧ ¬17 ∣ x+5*y-5*z ∧ ¬17 ∣ x-4*y-5*z ∧
    ¬17 ∣ x-4*y+5*z ∧ ¬17 ∣ x+5*y+5*z ∧ ¬17 ∣ x+4*y-3*z ∧
    ¬17 ∣ x-3*y-3*z ∧ ¬17 ∣ x+7*y+z ∧ ¬17 ∣ x-6*y+z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+6*y+z by omega] at he
    exact hn ⟨-5*k-2*y,16*k+7*y+z,33*k+11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-7*y+z by omega] at he
    exact hn ⟨-5*k+2*y,16*k-7*y+z,33*k-11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+3*y-3*z by omega] at he
    exact hn ⟨-4*k-y+z,23*k+5*y-4*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-4*y-3*z by omega] at he
    exact hn ⟨-4*k+y+z,23*k-5*y-4*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-5*y+5*z by omega] at he
    exact hn ⟨-k,-7*k+3*y-2*z,44*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+4*y+5*z by omega] at he
    exact hn ⟨-k,-7*k-3*y-2*z,44*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+4*y-5*z by omega] at he
    exact hn ⟨k,7*k+3*y-2*z,-44*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-5*y-5*z by omega] at he
    exact hn ⟨k,7*k-3*y-2*z,-44*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-4*y+3*z by omega] at he
    exact hn ⟨4*k-y+z,-23*k+5*y-4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+3*y+3*z by omega] at he
    exact hn ⟨4*k+y+z,-23*k-5*y-4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k-7*y-z by omega] at he
    exact hn ⟨5*k-2*y,-16*k+7*y+z,-33*k+11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=17*k+6*y-z by omega] at he
    exact hn ⟨5*k+2*y,-16*k-7*y+z,-33*k-11*y+2*z,by linear_combination he⟩

theorem choose17 {M : ℤ} (hs : ∃ v : ZMod 17, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧ 17 ∣ b+6*c := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden17 he hn
  rcases planes17_17 he hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact (f6 h).elim
  · exact (f7 h).elim
  · exact (f8 h).elim
  · exact (f9 h).elim
  · exact (f10 h).elim
  · exact (f11 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨x,y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,-z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,z,by linear_combination he,by omega⟩

set_option maxHeartbeats 3500000 in
theorem forbidden23 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬23 ∣ x-3*z ∧ ¬23 ∣ x+y-3*z ∧ ¬23 ∣ y-3*z ∧
    ¬23 ∣ y+3*z ∧ ¬23 ∣ x+3*z ∧ ¬23 ∣ x+y+3*z ∧
    ¬23 ∣ x+9*y-6*z ∧ ¬23 ∣ x-8*y-6*z ∧ ¬23 ∣ x-5*y+7*z ∧
    ¬23 ∣ x+6*y+7*z ∧ ¬23 ∣ x-3*y-5*z ∧ ¬23 ∣ x+4*y-5*z ∧
    ¬23 ∣ x+4*y+5*z ∧ ¬23 ∣ x-3*y+5*z ∧ ¬23 ∣ x+6*y-7*z ∧
    ¬23 ∣ x-5*y-7*z ∧ ¬23 ∣ x-8*y+6*z ∧ ¬23 ∣ x+9*y+6*z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+3*z by omega] at he
    exact hn ⟨-8*k+y-z,-31*k-y-4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-y+3*z by omega] at he
    exact hn ⟨-8*k-y-z,-31*k+y-4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=23*k+3*z by omega] at he
    exact hn ⟨-8*k+x-z,-31*k-x-4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=23*k-3*z by omega] at he
    exact hn ⟨31*k+x-4*z,8*k-x-z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-3*z by omega] at he
    exact hn ⟨31*k+y-4*z,8*k-y-z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-y-3*z by omega] at he
    exact hn ⟨31*k-y-4*z,8*k+y-z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-9*y+6*z by omega] at he
    exact hn ⟨-20*k+7*y-5*z,19*k-8*y+5*z,33*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+8*y+6*z by omega] at he
    exact hn ⟨-20*k-7*y-5*z,19*k+8*y+5*z,33*k+11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+5*y-7*z by omega] at he
    exact hn ⟨-19*k-5*y+6*z,-13*k-2*y+4*z,44*k+11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-6*y-7*z by omega] at he
    exact hn ⟨-19*k+5*y+6*z,-13*k+2*y+4*z,44*k-11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+3*y+5*z by omega] at he
    exact hn ⟨-k-y,32*k+5*y+7*z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-4*y+5*z by omega] at he
    exact hn ⟨-k+y,32*k-5*y+7*z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-4*y-5*z by omega] at he
    exact hn ⟨k-y,-32*k+5*y+7*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+3*y-5*z by omega] at he
    exact hn ⟨k+y,-32*k-5*y+7*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-6*y+7*z by omega] at he
    exact hn ⟨19*k-5*y+6*z,13*k-2*y+4*z,-44*k+11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+5*y+7*z by omega] at he
    exact hn ⟨19*k+5*y+6*z,13*k+2*y+4*z,-44*k-11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k+8*y-6*z by omega] at he
    exact hn ⟨20*k+7*y-5*z,-19*k-8*y+5*z,-33*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=23*k-9*y-6*z by omega] at he
    exact hn ⟨20*k-7*y-5*z,-19*k+8*y+5*z,-33*k+11*y+9*z,by linear_combination he⟩

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes17_23 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 23, v^2= -3*M) :
    23 ∣ x-3*z ∨ 23 ∣ x+y-3*z ∨ 23 ∣ y-3*z ∨
    23 ∣ y+3*z ∨ 23 ∣ x+3*z ∨ 23 ∣ x+y+3*z ∨
    23 ∣ x+9*y-6*z ∨ 23 ∣ x-8*y-6*z ∨ 23 ∣ x-5*y+7*z ∨
    23 ∣ x+6*y+7*z ∨ 23 ∣ x-3*y-5*z ∨ 23 ∣ x+4*y-5*z ∨
    23 ∣ x+4*y+5*z ∨ 23 ∣ x-3*y+5*z ∨ 23 ∣ x+6*y-7*z ∨
    23 ∣ x-5*y-7*z ∨ 23 ∣ x-8*y+6*z ∨ 23 ∣ x+9*y+6*z ∨
    23 ∣ 17*x-192*y-13*z ∨ 23 ∣ -203*y-11*z ∨ 23 ∣ -17*x-209*y-13*z ∨
    23 ∣ -17*x+187*y+17*z ∨ 23 ∣ 17*x+204*y+17*z ∨ 23 ∣ 193*y+19*z ∨
    23 ∣ -136*x-489*y-10*z ∨ 23 ∣ 153*x-302*y-44*z ∨ 23 ∣ 102*x+523*y+27*z ∨
    23 ∣ -85*x+402*y+49*z ∨ 23 ∣ 68*x-291*y-29*z ∨ 23 ∣ -51*x-368*y-15*z ∨
    23 ∣ -51*x+292*y+35*z ∨ 23 ∣ 68*x+369*y+21*z ∨ 23 ∣ -85*x-522*y-21*z ∨
    23 ∣ 102*x-401*y-43*z ∨ 23 ∣ 153*x+490*y+16*z ∨ 23 ∣ -136*x+303*y+50*z := by
  have table : ∀ (i : Bool) (y z : ZMod 23),
      let x : ZMod 23 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^12=h →
      x-3*z=0 ∨ x+y-3*z=0 ∨ y-3*z=0 ∨ y+3*z=0 ∨
      x+3*z=0 ∨ x+y+3*z=0 ∨ x+9*y-6*z=0 ∨ x-8*y-6*z=0 ∨
      x-5*y+7*z=0 ∨ x+6*y+7*z=0 ∨ x-3*y-5*z=0 ∨ x+4*y-5*z=0 ∨
      x+4*y+5*z=0 ∨ x-3*y+5*z=0 ∨ x+6*y-7*z=0 ∨ x-5*y-7*z=0 ∨
      x-8*y+6*z=0 ∨ x+9*y+6*z=0 ∨ 17*x-192*y-13*z=0 ∨ -203*y-11*z=0 ∨
      -17*x-209*y-13*z=0 ∨ -17*x+187*y+17*z=0 ∨ 17*x+204*y+17*z=0 ∨ 193*y+19*z=0 ∨
      -136*x-489*y-10*z=0 ∨ 153*x-302*y-44*z=0 ∨ 102*x+523*y+27*z=0 ∨ -85*x+402*y+49*z=0 ∨
      68*x-291*y-29*z=0 ∨ -51*x-368*y-15*z=0 ∨ -51*x+292*y+35*z=0 ∨ 68*x+369*y+21*z=0 ∨
      -85*x-522*y-21*z=0 ∨ 102*x-401*y-43*z=0 ∨ 153*x+490*y+16*z=0 ∨ -136*x+303*y+50*z=0 := by decide +kernel
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=12) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b18;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b19;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b20;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b21;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b22;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b23;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b24;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b25;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b26;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b27;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b28;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b29;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b30;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b31;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b32;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b33;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b34;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b35;apply unscale (q:=23) hu;push_cast;linear_combination hk

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 7000 in
theorem pair17_23 {M : ℤ} (hp : ∃ v : ZMod 17, v^2= -3*M)
    (hq : ∃ v : ZMod 23, v^2= -3*M)
    (h : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨x₀,y₀,z₀,h₀⟩ := h
  obtain ⟨x,y,z,he,hp⟩ := choose17 hp hn h₀
  obtain ⟨u,hu⟩ : (17:ℤ) ∣ 17*x+6*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (17:ℤ) ∣ -17*x-11*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (17:ℤ) ∣ 66*y+5*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (17:ℤ)^2≠0))
    rw [show (17:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(17*w)^2+
        22*((17*u)^2+(17*u)*(17*v)+(17*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 289*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17⟩ := forbidden23 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17⟩ := forbidden23 hG hn
  rcases planes17_23 he hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h
  · exact f6 h
  · exact f7 h
  · exact f8 h
  · exact f9 h
  · exact f10 h
  · exact f11 h
  · exact f12 h
  · exact f13 h
  · exact f14 h
  · exact f15 h
  · exact f16 h
  · exact f17 h
  · apply g0
    rw [show 17*x-192*y-13*z=17*(u-3*w) by linear_combination hu-3*hw] at h
    omega
  · apply g1
    rw [show -203*y-11*z=17*(u+v-3*w) by linear_combination hu+hv-3*hw] at h
    omega
  · apply g2
    rw [show -17*x-209*y-13*z=17*(v-3*w) by linear_combination hv-3*hw] at h
    omega
  · apply g3
    rw [show -17*x+187*y+17*z=17*(v+3*w) by linear_combination hv+3*hw] at h
    omega
  · apply g4
    rw [show 17*x+204*y+17*z=17*(u+3*w) by linear_combination hu+3*hw] at h
    omega
  · apply g5
    rw [show 193*y+19*z=17*(u+v+3*w) by linear_combination hu+hv+3*hw] at h
    omega
  · apply g6
    rw [show -136*x-489*y-10*z=17*(u+9*v-6*w) by linear_combination hu+9*hv-6*hw] at h
    omega
  · apply g7
    rw [show 153*x-302*y-44*z=17*(u-8*v-6*w) by linear_combination hu-8*hv-6*hw] at h
    omega
  · apply g8
    rw [show 102*x+523*y+27*z=17*(u-5*v+7*w) by linear_combination hu-5*hv+7*hw] at h
    omega
  · apply g9
    rw [show -85*x+402*y+49*z=17*(u+6*v+7*w) by linear_combination hu+6*hv+7*hw] at h
    omega
  · apply g10
    rw [show 68*x-291*y-29*z=17*(u-3*v-5*w) by linear_combination hu-3*hv-5*hw] at h
    omega
  · apply g11
    rw [show -51*x-368*y-15*z=17*(u+4*v-5*w) by linear_combination hu+4*hv-5*hw] at h
    omega
  · apply g12
    rw [show -51*x+292*y+35*z=17*(u+4*v+5*w) by linear_combination hu+4*hv+5*hw] at h
    omega
  · apply g13
    rw [show 68*x+369*y+21*z=17*(u-3*v+5*w) by linear_combination hu-3*hv+5*hw] at h
    omega
  · apply g14
    rw [show -85*x-522*y-21*z=17*(u+6*v-7*w) by linear_combination hu+6*hv-7*hw] at h
    omega
  · apply g15
    rw [show 102*x-401*y-43*z=17*(u-5*v-7*w) by linear_combination hu-5*hv-7*hw] at h
    omega
  · apply g16
    rw [show 153*x+490*y+16*z=17*(u-8*v+6*w) by linear_combination hu-8*hv+6*hw] at h
    omega
  · apply g17
    rw [show -136*x+303*y+50*z=17*(u+9*v+6*w) by linear_combination hu+9*hv+6*hw] at h
    omega

end TwoPrimes

/- Three more two-prime transfers, including zero residues. -/

namespace TwoPrimes

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes23_23 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 23, v^2= -3*M) :
    23 ∣ x-3*z ∨ 23 ∣ x+y-3*z ∨ 23 ∣ y-3*z ∨
    23 ∣ y+3*z ∨ 23 ∣ x+3*z ∨ 23 ∣ x+y+3*z ∨
    23 ∣ x+9*y-6*z ∨ 23 ∣ x-8*y-6*z ∨ 23 ∣ x-5*y+7*z ∨
    23 ∣ x+6*y+7*z ∨ 23 ∣ x-3*y-5*z ∨ 23 ∣ x+4*y-5*z ∨
    23 ∣ x+4*y+5*z ∨ 23 ∣ x-3*y+5*z ∨ 23 ∣ x+6*y-7*z ∨
    23 ∣ x-5*y-7*z ∨ 23 ∣ x-8*y+6*z ∨ 23 ∣ x+9*y+6*z ∨
    23 ∣ x+2*y+2*z ∨ 23 ∣ x-y+2*z ∨ 23 ∣ x-11*y+z ∨
    23 ∣ x-y-2*z ∨ 23 ∣ x+2*y-2*z ∨ 23 ∣ x-11*y-z := by
  have table : ∀ (i : Bool) (y z : ZMod 23),
      let x : ZMod 23 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^12=h →
      x-3*z=0 ∨ x+y-3*z=0 ∨ y-3*z=0 ∨ y+3*z=0 ∨
      x+3*z=0 ∨ x+y+3*z=0 ∨ x+9*y-6*z=0 ∨ x-8*y-6*z=0 ∨
      x-5*y+7*z=0 ∨ x+6*y+7*z=0 ∨ x-3*y-5*z=0 ∨ x+4*y-5*z=0 ∨
      x+4*y+5*z=0 ∨ x-3*y+5*z=0 ∨ x+6*y-7*z=0 ∨ x-5*y-7*z=0 ∨
      x-8*y+6*z=0 ∨ x+9*y+6*z=0 ∨ x+2*y+2*z=0 ∨ x-y+2*z=0 ∨
      x-11*y+z=0 ∨ x-y-2*z=0 ∨ x+2*y-2*z=0 ∨ x-11*y-z=0 := by decide +kernel
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=12) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b18;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b19;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b20;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b21;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b22;apply unscale (q:=23) hu;push_cast;linear_combination hk
  · apply b23;apply unscale (q:=23) hu;push_cast;linear_combination hk

theorem choose23 {M : ℤ} (hs : ∃ v : ZMod 23, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧ 23 ∣ a+2*b+2*c := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17⟩ := forbidden23 he hn
  rcases planes23_23 he hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact (f6 h).elim
  · exact (f7 h).elim
  · exact (f8 h).elim
  · exact (f9 h).elim
  · exact (f10 h).elim
  · exact (f11 h).elim
  · exact (f12 h).elim
  · exact (f13 h).elim
  · exact (f14 h).elim
  · exact (f15 h).elim
  · exact (f16 h).elim
  · exact (f17 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,z,by linear_combination he,by omega⟩
  · exact ⟨y,x,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,-z,by linear_combination he,by omega⟩
  · exact ⟨x,y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,-z,by linear_combination he,by omega⟩

set_option maxHeartbeats 3500000 in
theorem forbidden7 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬7 ∣ x-z ∧ ¬7 ∣ x+y-z ∧ ¬7 ∣ y-z ∧
    ¬7 ∣ y+z ∧ ¬7 ∣ x+z ∧ ¬7 ∣ x+y+z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=7*k+z by omega] at he
    exact hn ⟨-k+y,-8*k-y-z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=7*k-y+z by omega] at he
    exact hn ⟨-k-y,-8*k+y-z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=7*k+z by omega] at he
    exact hn ⟨-k+x,-8*k-x-z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=7*k-z by omega] at he
    exact hn ⟨8*k+x-z,k-x,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=7*k-z by omega] at he
    exact hn ⟨8*k+y-z,k-y,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=7*k-y-z by omega] at he
    exact hn ⟨8*k-y-z,k+y,-11*k+2*z,by linear_combination he⟩

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes17_7 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 7, v^2= -3*M) :
    7 ∣ x-z ∨ 7 ∣ x+y-z ∨ 7 ∣ y-z ∨
    7 ∣ y+z ∨ 7 ∣ x+z ∨ 7 ∣ x+y+z ∨
    7 ∣ 17*x-60*y-3*z ∨ 7 ∣ -71*y-z ∨ 7 ∣ -17*x-77*y-3*z ∨
    7 ∣ -17*x+55*y+7*z ∨ 7 ∣ 17*x+72*y+7*z ∨ 7 ∣ 61*y+9*z := by
  have table : ∀ (i : Bool) (y z : ZMod 7),
      let x : ZMod 7 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^4=h →
      x-z=0 ∨ x+y-z=0 ∨ y-z=0 ∨ y+z=0 ∨
      x+z=0 ∨ x+y+z=0 ∨ 17*x-60*y-3*z=0 ∨ -71*y-z=0 ∨
      -17*x-77*y-3*z=0 ∨ -17*x+55*y+7*z=0 ∨ 17*x+72*y+7*z=0 ∨ 61*y+9*z=0 := by decide +kernel
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=4) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=7) hu;push_cast;linear_combination hk

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 7000 in
theorem pair17_7 {M : ℤ} (hp : ∃ v : ZMod 17, v^2= -3*M)
    (hq : ∃ v : ZMod 7, v^2= -3*M)
    (h : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨x₀,y₀,z₀,h₀⟩ := h
  obtain ⟨x,y,z,he,hp⟩ := choose17 hp hn h₀
  obtain ⟨u,hu⟩ : (17:ℤ) ∣ 17*x+6*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (17:ℤ) ∣ -17*x-11*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (17:ℤ) ∣ 66*y+5*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (17:ℤ)^2≠0))
    rw [show (17:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(17*w)^2+
        22*((17*u)^2+(17*u)*(17*v)+(17*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 289*he
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := forbidden7 hG hn
  rcases planes17_7 he hq with h|h|h|h|h|h|h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h
  · apply g0
    rw [show 17*x-60*y-3*z=17*(u-w) by linear_combination hu-hw] at h
    omega
  · apply g1
    rw [show -71*y-z=17*(u+v-w) by linear_combination hu+hv-hw] at h
    omega
  · apply g2
    rw [show -17*x-77*y-3*z=17*(v-w) by linear_combination hv-hw] at h
    omega
  · apply g3
    rw [show -17*x+55*y+7*z=17*(v+w) by linear_combination hv+hw] at h
    omega
  · apply g4
    rw [show 17*x+72*y+7*z=17*(u+w) by linear_combination hu+hw] at h
    omega
  · apply g5
    rw [show 61*y+9*z=17*(u+v+w) by linear_combination hu+hv+hw] at h
    omega

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes23_7 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 7, v^2= -3*M) :
    7 ∣ x-z ∨ 7 ∣ x+y-z ∨ 7 ∣ y-z ∨
    7 ∣ y+z ∨ 7 ∣ x+z ∨ 7 ∣ x+y+z ∨
    7 ∣ -21*x-65*y-19*z ∨ 7 ∣ -44*x-65*y-19*z ∨ 7 ∣ -45*x-44*y-21*z ∨
    7 ∣ -x+44*y+21*z ∨ 7 ∣ 23*x+23*y+23*z ∨ 7 ∣ 23*y+23*z := by
  have table : ∀ (i : Bool) (y z : ZMod 7),
      let x : ZMod 7 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^4=h →
      x-z=0 ∨ x+y-z=0 ∨ y-z=0 ∨ y+z=0 ∨
      x+z=0 ∨ x+y+z=0 ∨ -21*x-65*y-19*z=0 ∨ -44*x-65*y-19*z=0 ∨
      -45*x-44*y-21*z=0 ∨ -x+44*y+21*z=0 ∨ 23*x+23*y+23*z=0 ∨ 23*y+23*z=0 := by decide +kernel
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=4) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=7) hu;push_cast;linear_combination hk

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 7000 in
theorem pair23_7 {M : ℤ} (hp : ∃ v : ZMod 23, v^2= -3*M)
    (hq : ∃ v : ZMod 7, v^2= -3*M)
    (h : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨x₀,y₀,z₀,h₀⟩ := h
  obtain ⟨x,y,z,he,hp⟩ := choose23 hp hn h₀
  obtain ⟨u,hu⟩ : (23:ℤ) ∣ x-21*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (23:ℤ) ∣ -23*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (23:ℤ) ∣ 22*x+44*y+21*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (23:ℤ)^2≠0))
    rw [show (23:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(23*w)^2+
        22*((23*u)^2+(23*u)*(23*v)+(23*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 529*he
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := forbidden7 hG hn
  rcases planes23_7 he hq with h|h|h|h|h|h|h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h
  · apply g0
    rw [show -21*x-65*y-19*z=23*(u-w) by linear_combination hu-hw] at h
    omega
  · apply g1
    rw [show -44*x-65*y-19*z=23*(u+v-w) by linear_combination hu+hv-hw] at h
    omega
  · apply g2
    rw [show -45*x-44*y-21*z=23*(v-w) by linear_combination hv-hw] at h
    omega
  · apply g3
    rw [show -x+44*y+21*z=23*(v+w) by linear_combination hv+hw] at h
    omega
  · apply g4
    rw [show 23*x+23*y+23*z=23*(u+w) by linear_combination hu+hw] at h
    omega
  · apply g5
    rw [show 23*y+23*z=23*(u+v+w) by linear_combination hu+hv+hw] at h
    omega

set_option maxHeartbeats 3500000 in
theorem forbidden37 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬37 ∣ x+10*y+8*z ∧ ¬37 ∣ x-9*y+8*z ∧ ¬37 ∣ x-11*y-14*z ∧
    ¬37 ∣ x+12*y-14*z ∧ ¬37 ∣ x+4*y-5*z ∧ ¬37 ∣ x-3*y-5*z ∧
    ¬37 ∣ x-3*y+5*z ∧ ¬37 ∣ x+4*y+5*z ∧ ¬37 ∣ x+12*y+14*z ∧
    ¬37 ∣ x-11*y+14*z ∧ ¬37 ∣ x-9*y-8*z ∧ ¬37 ∣ x+10*y-8*z ∧
    ¬37 ∣ x-13*y-6*z ∧ ¬37 ∣ x+14*y-6*z ∧ ¬37 ∣ x+17*y+9*z ∧
    ¬37 ∣ x-16*y+9*z ∧ ¬37 ∣ x+8*y-11*z ∧ ¬37 ∣ x-7*y-11*z ∧
    ¬37 ∣ x-7*y+11*z ∧ ¬37 ∣ x+8*y+11*z ∧ ¬37 ∣ x-16*y-9*z ∧
    ¬37 ∣ x+17*y-9*z ∧ ¬37 ∣ x+14*y+6*z ∧ ¬37 ∣ x-13*y+6*z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-10*y-8*z by omega] at he
    exact hn ⟨-41*k+10*y+9*z,-23*k+7*y+5*z,44*k-11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+9*y-8*z by omega] at he
    exact hn ⟨-41*k-10*y+9*z,-23*k-7*y+5*z,44*k+11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+11*y+14*z by omega] at he
    exact hn ⟨-40*k-13*y-15*z,29*k+8*y+11*z,33*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-12*y+14*z by omega] at he
    exact hn ⟨-40*k+13*y-15*z,29*k-8*y+11*z,33*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-4*y+5*z by omega] at he
    exact hn ⟨-k-y,-52*k+5*y-7*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+3*y+5*z by omega] at he
    exact hn ⟨-k+y,-52*k-5*y-7*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+3*y-5*z by omega] at he
    exact hn ⟨k-y,52*k+5*y-7*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-4*y-5*z by omega] at he
    exact hn ⟨k+y,52*k-5*y-7*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-12*y-14*z by omega] at he
    exact hn ⟨40*k-13*y-15*z,-29*k+8*y+11*z,-33*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+11*y-14*z by omega] at he
    exact hn ⟨40*k+13*y-15*z,-29*k-8*y+11*z,-33*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+9*y+8*z by omega] at he
    exact hn ⟨41*k+10*y+9*z,23*k+7*y+5*z,-44*k-11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-10*y+8*z by omega] at he
    exact hn ⟨41*k-10*y+9*z,23*k-7*y+5*z,-44*k+11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+13*y+6*z by omega] at he
    exact hn ⟨-8*k-3*y-z,43*k+15*y+7*z,55*k+22*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-14*y+6*z by omega] at he
    exact hn ⟨-8*k+3*y-z,43*k-15*y+7*z,55*k-22*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-17*y-9*z by omega] at he
    exact hn ⟨-7*k+3*y+2*z,-4*k+3*y+z,99*k-44*y-24*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+16*y-9*z by omega] at he
    exact hn ⟨-7*k-3*y+2*z,-4*k-3*y+z,99*k+44*y-24*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-8*y+11*z by omega] at he
    exact hn ⟨-k,47*k-9*y+14*z,-44*k+11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+7*y+11*z by omega] at he
    exact hn ⟨-k,47*k+9*y+14*z,-44*k-11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+7*y-11*z by omega] at he
    exact hn ⟨k,-47*k-9*y+14*z,44*k+11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-8*y-11*z by omega] at he
    exact hn ⟨k,-47*k+9*y+14*z,44*k-11*y-13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+16*y+9*z by omega] at he
    exact hn ⟨7*k+3*y+2*z,4*k+3*y+z,-99*k-44*y-24*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-17*y+9*z by omega] at he
    exact hn ⟨7*k-3*y+2*z,4*k-3*y+z,-99*k+44*y-24*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k-14*y-6*z by omega] at he
    exact hn ⟨8*k-3*y-z,-43*k+15*y+7*z,-55*k+22*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=37*k+13*y-6*z by omega] at he
    exact hn ⟨8*k+3*y-z,-43*k-15*y+7*z,-55*k-22*y+9*z,by linear_combination he⟩

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes23_37 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 37, v^2= -3*M) :
    37 ∣ x+10*y+8*z ∨ 37 ∣ x-9*y+8*z ∨ 37 ∣ x-11*y-14*z ∨
    37 ∣ x+12*y-14*z ∨ 37 ∣ x+4*y-5*z ∨ 37 ∣ x-3*y-5*z ∨
    37 ∣ x-3*y+5*z ∨ 37 ∣ x+4*y+5*z ∨ 37 ∣ x+12*y+14*z ∨
    37 ∣ x-11*y+14*z ∨ 37 ∣ x-9*y-8*z ∨ 37 ∣ x+10*y-8*z ∨
    37 ∣ x-13*y-6*z ∨ 37 ∣ x+14*y-6*z ∨ 37 ∣ x+17*y+9*z ∨
    37 ∣ x-16*y+9*z ∨ 37 ∣ x+8*y-11*z ∨ 37 ∣ x-7*y-11*z ∨
    37 ∣ x-7*y+11*z ∨ 37 ∣ x+8*y+11*z ∨ 37 ∣ x-16*y-9*z ∨
    37 ∣ x+17*y-9*z ∨ 37 ∣ x+14*y+6*z ∨ 37 ∣ x-13*y+6*z ∨
    37 ∣ -53*x+331*y+170*z ∨ 37 ∣ 384*x+331*y+170*z ∨ 37 ∣ -54*x-637*y-292*z ∨
    37 ∣ -583*x-637*y-292*z ∨ 37 ∣ -201*x-241*y-103*z ∨ 37 ∣ -40*x-241*y-103*z ∨
    37 ∣ 180*x+199*y+107*z ∨ 37 ∣ 19*x+199*y+107*z ∨ 37 ∣ 33*x+595*y+296*z ∨
    37 ∣ 562*x+595*y+296*z ∨ 37 ∣ 32*x-373*y-166*z ∨ 37 ∣ -405*x-373*y-166*z ∨
    37 ∣ 168*x-285*y-124*z ∨ 37 ∣ -453*x-285*y-124*z ∨ 37 ∣ -192*x+375*y+191*z ∨
    37 ∣ 567*x+375*y+191*z ∨ 37 ∣ -425*x-505*y-229*z ∨ 37 ∣ -80*x-505*y-229*z ∨
    37 ∣ 404*x+463*y+233*z ∨ 37 ∣ 59*x+463*y+233*z ∨ 37 ∣ 171*x-417*y-187*z ∨
    37 ∣ -588*x-417*y-187*z ∨ 37 ∣ -189*x+243*y+128*z ∨ 37 ∣ 432*x+243*y+128*z := by
  have table : ∀ (i : Bool) (y z : ZMod 37),
      let x : ZMod 37 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^19=h →
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x-11*y-14*z=0 ∨ x+12*y-14*z=0 ∨
      x+4*y-5*z=0 ∨ x-3*y-5*z=0 ∨ x-3*y+5*z=0 ∨ x+4*y+5*z=0 ∨
      x+12*y+14*z=0 ∨ x-11*y+14*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x-13*y-6*z=0 ∨ x+14*y-6*z=0 ∨ x+17*y+9*z=0 ∨ x-16*y+9*z=0 ∨
      x+8*y-11*z=0 ∨ x-7*y-11*z=0 ∨ x-7*y+11*z=0 ∨ x+8*y+11*z=0 ∨
      x-16*y-9*z=0 ∨ x+17*y-9*z=0 ∨ x+14*y+6*z=0 ∨ x-13*y+6*z=0 ∨
      -53*x+331*y+170*z=0 ∨ 384*x+331*y+170*z=0 ∨ -54*x-637*y-292*z=0 ∨ -583*x-637*y-292*z=0 ∨
      -201*x-241*y-103*z=0 ∨ -40*x-241*y-103*z=0 ∨ 180*x+199*y+107*z=0 ∨ 19*x+199*y+107*z=0 ∨
      33*x+595*y+296*z=0 ∨ 562*x+595*y+296*z=0 ∨ 32*x-373*y-166*z=0 ∨ -405*x-373*y-166*z=0 ∨
      168*x-285*y-124*z=0 ∨ -453*x-285*y-124*z=0 ∨ -192*x+375*y+191*z=0 ∨ 567*x+375*y+191*z=0 ∨
      -425*x-505*y-229*z=0 ∨ -80*x-505*y-229*z=0 ∨ 404*x+463*y+233*z=0 ∨ 59*x+463*y+233*z=0 ∨
      171*x-417*y-187*z=0 ∨ -588*x-417*y-187*z=0 ∨ -189*x+243*y+128*z=0 ∨ 432*x+243*y+128*z=0 := by decide +kernel
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=19) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b18;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b19;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b20;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b21;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b22;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b23;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b24;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b25;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b26;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b27;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b28;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b29;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b30;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b31;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b32;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b33;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b34;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b35;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b36;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b37;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b38;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b39;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b40;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b41;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b42;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b43;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b44;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b45;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b46;apply unscale (q:=37) hu;push_cast;linear_combination hk
  · apply b47;apply unscale (q:=37) hu;push_cast;linear_combination hk

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 7000 in
theorem pair23_37 {M : ℤ} (hp : ∃ v : ZMod 23, v^2= -3*M)
    (hq : ∃ v : ZMod 37, v^2= -3*M)
    (h : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨x₀,y₀,z₀,h₀⟩ := h
  obtain ⟨x,y,z,he,hp⟩ := choose23 hp hn h₀
  obtain ⟨u,hu⟩ : (23:ℤ) ∣ x-21*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (23:ℤ) ∣ -23*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (23:ℤ) ∣ 22*x+44*y+21*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (23:ℤ)^2≠0))
    rw [show (23:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(23*w)^2+
        22*((23*u)^2+(23*u)*(23*v)+(23*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 529*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden37 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden37 hG hn
  rcases planes23_37 he hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h
  · exact f6 h
  · exact f7 h
  · exact f8 h
  · exact f9 h
  · exact f10 h
  · exact f11 h
  · exact f12 h
  · exact f13 h
  · exact f14 h
  · exact f15 h
  · exact f16 h
  · exact f17 h
  · exact f18 h
  · exact f19 h
  · exact f20 h
  · exact f21 h
  · exact f22 h
  · exact f23 h
  · apply g0
    rw [show -53*x+331*y+170*z=23*(u+10*v+8*w) by linear_combination hu+10*hv+8*hw] at h
    omega
  · apply g1
    rw [show 384*x+331*y+170*z=23*(u-9*v+8*w) by linear_combination hu-9*hv+8*hw] at h
    omega
  · apply g2
    rw [show -54*x-637*y-292*z=23*(u-11*v-14*w) by linear_combination hu-11*hv-14*hw] at h
    omega
  · apply g3
    rw [show -583*x-637*y-292*z=23*(u+12*v-14*w) by linear_combination hu+12*hv-14*hw] at h
    omega
  · apply g4
    rw [show -201*x-241*y-103*z=23*(u+4*v-5*w) by linear_combination hu+4*hv-5*hw] at h
    omega
  · apply g5
    rw [show -40*x-241*y-103*z=23*(u-3*v-5*w) by linear_combination hu-3*hv-5*hw] at h
    omega
  · apply g6
    rw [show 180*x+199*y+107*z=23*(u-3*v+5*w) by linear_combination hu-3*hv+5*hw] at h
    omega
  · apply g7
    rw [show 19*x+199*y+107*z=23*(u+4*v+5*w) by linear_combination hu+4*hv+5*hw] at h
    omega
  · apply g8
    rw [show 33*x+595*y+296*z=23*(u+12*v+14*w) by linear_combination hu+12*hv+14*hw] at h
    omega
  · apply g9
    rw [show 562*x+595*y+296*z=23*(u-11*v+14*w) by linear_combination hu-11*hv+14*hw] at h
    omega
  · apply g10
    rw [show 32*x-373*y-166*z=23*(u-9*v-8*w) by linear_combination hu-9*hv-8*hw] at h
    omega
  · apply g11
    rw [show -405*x-373*y-166*z=23*(u+10*v-8*w) by linear_combination hu+10*hv-8*hw] at h
    omega
  · apply g12
    rw [show 168*x-285*y-124*z=23*(u-13*v-6*w) by linear_combination hu-13*hv-6*hw] at h
    omega
  · apply g13
    rw [show -453*x-285*y-124*z=23*(u+14*v-6*w) by linear_combination hu+14*hv-6*hw] at h
    omega
  · apply g14
    rw [show -192*x+375*y+191*z=23*(u+17*v+9*w) by linear_combination hu+17*hv+9*hw] at h
    omega
  · apply g15
    rw [show 567*x+375*y+191*z=23*(u-16*v+9*w) by linear_combination hu-16*hv+9*hw] at h
    omega
  · apply g16
    rw [show -425*x-505*y-229*z=23*(u+8*v-11*w) by linear_combination hu+8*hv-11*hw] at h
    omega
  · apply g17
    rw [show -80*x-505*y-229*z=23*(u-7*v-11*w) by linear_combination hu-7*hv-11*hw] at h
    omega
  · apply g18
    rw [show 404*x+463*y+233*z=23*(u-7*v+11*w) by linear_combination hu-7*hv+11*hw] at h
    omega
  · apply g19
    rw [show 59*x+463*y+233*z=23*(u+8*v+11*w) by linear_combination hu+8*hv+11*hw] at h
    omega
  · apply g20
    rw [show 171*x-417*y-187*z=23*(u-16*v-9*w) by linear_combination hu-16*hv-9*hw] at h
    omega
  · apply g21
    rw [show -588*x-417*y-187*z=23*(u+17*v-9*w) by linear_combination hu+17*hv-9*hw] at h
    omega
  · apply g22
    rw [show -189*x+243*y+128*z=23*(u+14*v+6*w) by linear_combination hu+14*hv+6*hw] at h
    omega
  · apply g23
    rw [show 432*x+243*y+128*z=23*(u-13*v+6*w) by linear_combination hu-13*hv+6*hw] at h
    omega

end TwoPrimes

/- Transfer criteria that force a single projective class at the other prime. -/

namespace TwoPrimes

theorem nonzero {q : ℕ} [Fact q.Prime] {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hq : ¬ (q:ℤ) ∣ M) {s : ZMod q} (hs : s≠0) :
    -3*((s*z)^2+22*((s*x)^2+(s*x)*(s*y)+(s*y)^2)) ≠ 0 ∨ (3:ZMod q)=0 := by
  have hh := congrArg (fun u : ℤ => (u:ZMod q)) he
  push_cast at hh
  have hm : (M:ZMod q)≠0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases h : (3:ZMod q)=0
  · exact Or.inr h
  left
  rw [show -3*((s*z)^2+22*((s*x)^2+(s*x)*(s*y)+(s*y)^2))= -3*s^2*M by
    linear_combination -3*s^2*hh]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero 2 hs)) hm

theorem avoids {q x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hq : ¬q ∣ M) (hx : q ∣ x) (hy : q ∣ y) (hz : q ∣ z) : False := by
  apply hq
  rw [←he]
  exact dvd_add (dvd_pow hz (by decide)) (dvd_mul_of_dvd_right
    (dvd_add (dvd_add (dvd_pow hx (by decide)) (dvd_mul_of_dvd_left hx _)) (dvd_pow hy (by decide))) _)

end TwoPrimes

/- A common restriction at 19 or 31 after moving at 17. -/

namespace TwoPrimes

set_option maxHeartbeats 3500000 in
theorem forbidden19 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬19 ∣ x+5*y+4*z ∧ ¬19 ∣ x-4*y+4*z ∧ ¬19 ∣ x+4*y-3*z ∧
    ¬19 ∣ x-3*y-3*z ∧ ¬19 ∣ x-5*y-z ∧ ¬19 ∣ x+6*y-z ∧
    ¬19 ∣ x+6*y+z ∧ ¬19 ∣ x-5*y+z ∧ ¬19 ∣ x-3*y+3*z ∧
    ¬19 ∣ x+4*y+3*z ∧ ¬19 ∣ x-4*y-4*z ∧ ¬19 ∣ x+5*y-4*z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-5*y-4*z by omega] at he
    exact hn ⟨-13*k+3*y+3*z,5*k-z,44*k-11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+4*y-4*z by omega] at he
    exact hn ⟨-13*k-3*y+3*z,5*k-z,44*k+11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-4*y+3*z by omega] at he
    exact hn ⟨-8*k+y-z,25*k-5*y+4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+3*y+3*z by omega] at he
    exact hn ⟨-8*k-y-z,25*k+5*y+4*z,11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+5*y+z by omega] at he
    exact hn ⟨-5*k-2*y,-20*k-5*y-z,33*k+11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-6*y+z by omega] at he
    exact hn ⟨-5*k+2*y,-20*k+5*y-z,33*k-11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-6*y-z by omega] at he
    exact hn ⟨5*k-2*y,20*k-5*y-z,-33*k+11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+5*y-z by omega] at he
    exact hn ⟨5*k+2*y,20*k+5*y-z,-33*k-11*y+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+3*y-3*z by omega] at he
    exact hn ⟨8*k+y-z,-25*k-5*y+4*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-4*y-3*z by omega] at he
    exact hn ⟨8*k-y-z,-25*k+5*y+4*z,-11*k+2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k+4*y+4*z by omega] at he
    exact hn ⟨13*k+3*y+3*z,-5*k-z,-44*k-11*y-9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=19*k-5*y+4*z by omega] at he
    exact hn ⟨13*k-3*y+3*z,-5*k-z,-44*k+11*y-9*z,by linear_combination he⟩

set_option maxHeartbeats 3500000 in
theorem forbidden31 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬31 ∣ x-7*y-6*z ∧ ¬31 ∣ x+8*y-6*z ∧ ¬31 ∣ x-9*y-8*z ∧
    ¬31 ∣ x+10*y-8*z ∧ ¬31 ∣ x+4*y+7*z ∧ ¬31 ∣ x-3*y+7*z ∧
    ¬31 ∣ x-3*y-7*z ∧ ¬31 ∣ x+4*y-7*z ∧ ¬31 ∣ x+10*y+8*z ∧
    ¬31 ∣ x-9*y+8*z ∧ ¬31 ∣ x+8*y+6*z ∧ ¬31 ∣ x-7*y+6*z ∧
    ¬31 ∣ x-8*y-12*z ∧ ¬31 ∣ x+9*y-12*z ∧ ¬31 ∣ x-4*y-14*z ∧
    ¬31 ∣ x+5*y-14*z ∧ ¬31 ∣ x+7*y+9*z ∧ ¬31 ∣ x-6*y+9*z ∧
    ¬31 ∣ x-6*y-9*z ∧ ¬31 ∣ x+7*y-9*z ∧ ¬31 ∣ x+5*y+14*z ∧
    ¬31 ∣ x-4*y+14*z ∧ ¬31 ∣ x+9*y+12*z ∧ ¬31 ∣ x-8*y+12*z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+7*y+6*z by omega] at he
    exact hn ⟨-37*k-9*y-7*z,5*k+z,44*k+11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-8*y+6*z by omega] at he
    exact hn ⟨-37*k+9*y-7*z,5*k+z,44*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+9*y+8*z by omega] at he
    exact hn ⟨-20*k-7*y-5*z,-35*k-10*y-9*z,33*k+11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-10*y+8*z by omega] at he
    exact hn ⟨-20*k+7*y-5*z,-35*k+10*y-9*z,33*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-4*y-7*z by omega] at he
    exact hn ⟨-17*k+y+4*z,40*k-5*y-9*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+3*y-7*z by omega] at he
    exact hn ⟨-17*k-y+4*z,40*k+5*y-9*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+3*y+7*z by omega] at he
    exact hn ⟨17*k+y+4*z,-40*k-5*y-9*z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-4*y+7*z by omega] at he
    exact hn ⟨17*k-y+4*z,-40*k+5*y-9*z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-10*y-8*z by omega] at he
    exact hn ⟨20*k-7*y-5*z,35*k-10*y-9*z,-33*k+11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+9*y-8*z by omega] at he
    exact hn ⟨20*k+7*y-5*z,35*k+10*y-9*z,-33*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-8*y-6*z by omega] at he
    exact hn ⟨37*k-9*y-7*z,-5*k+z,-44*k+11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+7*y-6*z by omega] at he
    exact hn ⟨37*k+9*y-7*z,-5*k+z,-44*k-11*y+9*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+8*y+12*z by omega] at he
    exact hn ⟨-29*k-8*y-11*z,28*k+7*y+11*z,33*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-9*y+12*z by omega] at he
    exact hn ⟨-29*k+8*y-11*z,28*k-7*y+11*z,33*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+4*y+14*z by omega] at he
    exact hn ⟨-16*k-3*y-7*z,-7*k-3*z,77*k+11*y+35*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-5*y+14*z by omega] at he
    exact hn ⟨-16*k+3*y-7*z,-7*k-3*z,77*k-11*y+35*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-7*y-9*z by omega] at he
    exact hn ⟨-13*k+2*y+4*z,35*k-7*y-10*z,-44*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+6*y-9*z by omega] at he
    exact hn ⟨-13*k-2*y+4*z,35*k+7*y-10*z,-44*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+6*y+9*z by omega] at he
    exact hn ⟨13*k+2*y+4*z,-35*k-7*y-10*z,44*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-7*y+9*z by omega] at he
    exact hn ⟨13*k-2*y+4*z,-35*k+7*y-10*z,44*k-11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-5*y-14*z by omega] at he
    exact hn ⟨16*k-3*y-7*z,7*k-3*z,-77*k+11*y+35*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+4*y-14*z by omega] at he
    exact hn ⟨16*k+3*y-7*z,7*k-3*z,-77*k-11*y+35*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k-9*y-12*z by omega] at he
    exact hn ⟨29*k-8*y-11*z,-28*k+7*y+11*z,-33*k+11*y+13*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=31*k+8*y-12*z by omega] at he
    exact hn ⟨29*k+8*y-11*z,-28*k-7*y+11*z,-33*k-11*y+13*z,by linear_combination he⟩

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem axial17_19 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hm : ¬ 19 ∣ M)
    (h : 17 ∣ y+6*z) : 19 ∣ 2*x+y ∧ 19 ∣ -6*x+z := by
  have table : ∀ (i : Bool) (y z : ZMod 19),
      let x : ZMod 19 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^10=h → h≠0 →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      -68*x+215*y+32*z=0 ∨ 85*x+314*y+14*z=0 ∨ -51*x-236*y-5*z=0 ∨ 68*x-159*y-19*z=0 ∨
      102*x-5*y-13*z=0 ∨ -85*x-126*y+9*z=0 ∨ -85*x+6*y+19*z=0 ∨ 102*x+127*y-3*z=0 ∨
      68*x+237*y+11*z=0 ∨ -51*x+160*y+25*z=0 ∨ 85*x-214*y-26*z=0 ∨ -68*x-313*y-8*z=0 ∨
      2*x+y=0 ∧ -6*x+z=0 := by decide +kernel
  have hq3 : (3:ZMod 19)≠0 := by decide
  have hqp : (17:ZMod 19)≠0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=10) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=19) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (17:ℤ) ∣ 17*x+6*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (17:ℤ) ∣ -17*x-11*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (17:ℤ) ∣ 66*y+5*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (17:ℤ)^2≠0))
    rw [show (17:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(17*w)^2+
        22*((17*u)^2+(17*u)*(17*v)+(17*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 289*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := forbidden19 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 19)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 19)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 19)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+4*hw')
  · exfalso;apply g1;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+4*hw')
  · exfalso;apply g2;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-3*hw')
  · exfalso;apply g3;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-3*hw')
  · exfalso;apply g4;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'-hw')
  · exfalso;apply g5;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'-hw')
  · exfalso;apply g6;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'+hw')
  · exfalso;apply g7;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'+hw')
  · exfalso;apply g8;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+3*hw')
  · exfalso;apply g9;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+3*hw')
  · exfalso;apply g10;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-4*hw')
  · exfalso;apply g11;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-4*hw')
  · constructor
    · apply unscale (q:=19) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=19) hs;push_cast;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem axial17_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 17 ∣ y+6*z) : 31 ∣ 2*x+y ∧ 31 ∣ -20*x+z := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      136*x-313*y-42*z=0 ∨ -119*x-478*y-12*z=0 ∨ 170*x-423*y-56*z=0 ∨ -153*x-632*y-18*z=0 ∨
      -51*x+424*y+45*z=0 ∨ 68*x+501*y+31*z=0 ∨ 68*x-423*y-39*z=0 ∨ -51*x-500*y-25*z=0 ∨
      -153*x+424*y+62*z=0 ∨ 170*x+633*y+24*z=0 ∨ -119*x+314*y+48*z=0 ∨ 136*x+479*y+18*z=0 ∨
      153*x-698*y-74*z=0 ∨ -136*x-885*y-40*z=0 ∨ 85*x-874*y-76*z=0 ∨ -68*x-973*y-58*z=0 ∨
      -102*x+523*y+61*z=0 ∨ 119*x+666*y+35*z=0 ∨ 119*x-522*y-55*z=0 ∨ -102*x-665*y-29*z=0 ∨
      -68*x+875*y+82*z=0 ∨ 85*x+974*y+64*z=0 ∨ -136*x+699*y+80*z=0 ∨ 153*x+886*y+46*z=0 ∨
      2*x+y=0 ∧ -20*x+z=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (17:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (17:ℤ) ∣ 17*x+6*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (17:ℤ) ∣ -17*x-11*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (17:ℤ) ∣ 66*y+5*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (17:ℤ)^2≠0))
    rw [show (17:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(17*w)^2+
        22*((17*u)^2+(17*u)*(17*v)+(17*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 289*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=31) hs;push_cast;linear_combination hk.2

end TwoPrimes

/- The other rotations at 13, 19 and 23. -/

namespace TwoPrimes

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem mixed23_19 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hm : ¬ 19 ∣ M)
    (h : 23 ∣ x+2*y+2*z) : 19 ∣ x+2*y ∧ 19 ∣ z := by
  have table : ∀ (i : Bool) (y z : ZMod 19),
      let x : ZMod 19 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^10=h → h≠0 →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      -26*x+155*y+86*z=0 ∨ 181*x+155*y+86*z=0 ∨ -157*x-153*y-61*z=0 ∨ 4*x-153*y-61*z=0 ∨
      94*x-65*y-19*z=0 ∨ -159*x-65*y-19*z=0 ∨ -115*x+23*y+23*z=0 ∨ 138*x+23*y+23*z=0 ∨
      136*x+111*y+65*z=0 ∨ -25*x+111*y+65*z=0 ∨ 5*x-197*y-82*z=0 ∨ -202*x-197*y-82*z=0 ∨
      x+2*y=0 ∧ z=0 := by decide +kernel
  have hq3 : (3:ZMod 19)≠0 := by decide
  have hqp : (23:ZMod 19)≠0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=10) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=19) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (23:ℤ) ∣ x-21*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (23:ℤ) ∣ -23*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (23:ℤ) ∣ 22*x+44*y+21*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (23:ℤ)^2≠0))
    rw [show (23:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(23*w)^2+
        22*((23*u)^2+(23*u)*(23*v)+(23*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 529*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := forbidden19 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 19)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 19)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 19)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+4*hw')
  · exfalso;apply g1;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+4*hw')
  · exfalso;apply g2;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-3*hw')
  · exfalso;apply g3;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-3*hw')
  · exfalso;apply g4;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'-hw')
  · exfalso;apply g5;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'-hw')
  · exfalso;apply g6;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'+hw')
  · exfalso;apply g7;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'+hw')
  · exfalso;apply g8;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+3*hw')
  · exfalso;apply g9;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+3*hw')
  · exfalso;apply g10;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-4*hw')
  · exfalso;apply g11;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-4*hw')
  · constructor
    · apply unscale (q:=19) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=19) hs;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem mixed23_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 23 ∣ x+2*y+2*z) : 31 ∣ x+2*y ∧ 31 ∣ z := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      30*x-285*y-124*z=0 ∨ -315*x-285*y-124*z=0 ∨ 32*x-373*y-166*z=0 ∨ -405*x-373*y-166*z=0 ∨
      63*x+287*y+149*z=0 ∨ 224*x+287*y+149*z=0 ∨ -84*x-329*y-145*z=0 ∨ -245*x-329*y-145*z=0 ∨
      -53*x+331*y+170*z=0 ∨ 384*x+331*y+170*z=0 ∨ -51*x+243*y+128*z=0 ∨ 294*x+243*y+128*z=0 ∨
      -79*x-549*y-250*z=0 ∨ -470*x-549*y-250*z=0 ∨ -215*x-637*y-292*z=0 ∨ -422*x-637*y-292*z=0 ∨
      38*x+375*y+191*z=0 ∨ 337*x+375*y+191*z=0 ∨ -59*x-417*y-187*z=0 ∨ -358*x-417*y-187*z=0 ∨
      194*x+595*y+296*z=0 ∨ 401*x+595*y+296*z=0 ∨ 58*x+507*y+254*z=0 ∨ 449*x+507*y+254*z=0 ∨
      x+2*y=0 ∧ z=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (23:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (23:ℤ) ∣ x-21*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (23:ℤ) ∣ -23*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (23:ℤ) ∣ 22*x+44*y+21*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (23:ℤ)^2≠0))
    rw [show (23:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(23*w)^2+
        22*((23*u)^2+(23*u)*(23*v)+(23*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 529*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem mixed13_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 13 ∣ x+2*y+z) : 31 ∣ x+2*y ∧ 31 ∣ z := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      -39*x-273*y-52*z=0 ∨ -234*x-273*y-52*z=0 ∨ -57*x-361*y-70*z=0 ∨ -304*x-361*y-70*z=0 ∨
      104*x+299*y+65*z=0 ∨ 195*x+299*y+65*z=0 ∨ -113*x-317*y-61*z=0 ∨ -204*x-317*y-61*z=0 ∨
      48*x+343*y+74*z=0 ∨ 295*x+343*y+74*z=0 ∨ 30*x+255*y+56*z=0 ∨ 225*x+255*y+56*z=0 ∨
      -158*x-537*y-106*z=0 ∨ -379*x-537*y-106*z=0 ∨ -254*x-625*y-124*z=0 ∨ -371*x-625*y-124*z=0 ∨
      109*x+387*y+83*z=0 ∨ 278*x+387*y+83*z=0 ∨ -118*x-405*y-79*z=0 ∨ -287*x-405*y-79*z=0 ∨
      245*x+607*y+128*z=0 ∨ 362*x+607*y+128*z=0 ∨ 149*x+519*y+110*z=0 ∨ 370*x+519*y+110*z=0 ∨
      x+2*y=0 ∧ z=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (13:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (13:ℤ) ∣ 2*x-9*y+2*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (13:ℤ) ∣ -13*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (13:ℤ) ∣ 22*x+44*y+9*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (13:ℤ)^2≠0))
    rw [show (13:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(13*w)^2+
        22*((13*u)^2+(13*u)*(13*v)+(13*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 169*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem mixed19_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 19 ∣ x+2*y+10*z) : 31 ∣ x+2*y ∧ 31 ∣ z := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      -123*x-531*y-14*z=0 ∨ -408*x-531*y-14*z=0 ∨ -173*x-707*y-20*z=0 ∨ -534*x-707*y-20*z=0 ∨
      240*x+613*y+25*z=0 ∨ 373*x+613*y+25*z=0 ∨ -243*x-619*y-17*z=0 ∨ -376*x-619*y-17*z=0 ∨
      170*x+701*y+28*z=0 ∨ 531*x+701*y+28*z=0 ∨ 120*x+525*y+22*z=0 ∨ 405*x+525*y+22*z=0 ∨
      -368*x-1059*y-32*z=0 ∨ -691*x-1059*y-32*z=0 ∨ -532*x-1235*y-38*z=0 ∨ -703*x-1235*y-38*z=0 ∨
      271*x+789*y+31*z=0 ∨ 518*x+789*y+31*z=0 ∨ -274*x-795*y-23*z=0 ∨ -521*x-795*y-23*z=0 ∨
      529*x+1229*y+46*z=0 ∨ 700*x+1229*y+46*z=0 ∨ 365*x+1053*y+40*z=0 ∨ 688*x+1053*y+40*z=0 ∨
      x+2*y=0 ∧ z=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (19:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (19:ℤ) ∣ 8*x-3*y+4*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (19:ℤ) ∣ -19*x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (19:ℤ) ∣ 44*x+88*y+3*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (19:ℤ)^2≠0))
    rw [show (19:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(19*w)^2+
        22*((19*u)^2+(19*u)*(19*v)+(19*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 361*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;push_cast;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem flat13_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 13 ∣ x+4*y) : 31 ∣ x ∧ 31 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      64*x+113*y-78*z=0 ∨ -41*x-112*y-78*z=0 ∨ 78*x+143*y-104*z=0 ∨ -55*x-142*y-104*z=0 ∨
      -13*x-52*y+91*z=0 ∨ 36*x+53*y+91*z=0 ∨ 36*x+53*y-91*z=0 ∨ -13*x-52*y-91*z=0 ∨
      -55*x-142*y+104*z=0 ∨ 78*x+143*y+104*z=0 ∨ -41*x-112*y+78*z=0 ∨ 64*x+113*y+78*z=0 ∨
      71*x+128*y-156*z=0 ∨ -48*x-127*y-156*z=0 ∨ 43*x+68*y-182*z=0 ∨ -20*x-67*y-182*z=0 ∨
      -34*x-97*y+117*z=0 ∨ 57*x+98*y+117*z=0 ∨ 57*x+98*y-117*z=0 ∨ -34*x-97*y-117*z=0 ∨
      -20*x-67*y+182*z=0 ∨ 43*x+68*y+182*z=0 ∨ -48*x-127*y+156*z=0 ∨ 71*x+128*y+156*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (13:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (13:ℤ) ∣ 15*x+8*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (13:ℤ) ∣ -7*x-15*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (13:ℤ) ∣ 13*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (13:ℤ)^2≠0))
    rw [show (13:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(13*w)^2+
        22*((13*u)^2+(13*u)*(13*v)+(13*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 169*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem flat19_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 19 ∣ x+8*y) : 31 ∣ x ∧ 31 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      56*x+163*y-114*z=0 ∨ -19*x-152*y-114*z=0 ∨ 66*x+205*y-152*z=0 ∨ -29*x-194*y-152*z=0 ∨
      x-68*y+133*z=0 ∨ 36*x+79*y+133*z=0 ∨ 36*x+79*y-133*z=0 ∨ x-68*y-133*z=0 ∨
      -29*x-194*y+152*z=0 ∨ 66*x+205*y+152*z=0 ∨ -19*x-152*y+114*z=0 ∨ 56*x+163*y+114*z=0 ∨
      61*x+184*y-228*z=0 ∨ -24*x-173*y-228*z=0 ∨ 41*x+100*y-266*z=0 ∨ -4*x-89*y-266*z=0 ∨
      -14*x-131*y+171*z=0 ∨ 51*x+142*y+171*z=0 ∨ 51*x+142*y-171*z=0 ∨ -14*x-131*y-171*z=0 ∨
      -4*x-89*y+266*z=0 ∨ 41*x+100*y+266*z=0 ∨ -24*x-173*y+228*z=0 ∨ 61*x+184*y+228*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (19:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (19:ℤ) ∣ 21*x+16*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (19:ℤ) ∣ -5*x-21*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (19:ℤ) ∣ 19*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (19:ℤ)^2≠0))
    rw [show (19:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(19*w)^2+
        22*((19*u)^2+(19*u)*(19*v)+(19*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 361*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

end TwoPrimes

/- Removing the common prime factors left by the intersection of two planes. -/

namespace TwoPrimes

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

theorem noFlat {p k M : ℤ} (hp : 1<p) (hp' : Prime p)
    (hk : p ∣ k^2-k+1) (hm : ¬∃ t : ℤ, t^2=M)
    (step : ∀ a b : ℤ, (¬ p ∣ a ∨ ¬ p ∣ b) →
      ∃ u v : ℤ, u^2+u*v+v^2=p^2*(a^2+a*b+b^2) ∧ (¬ p ∣ u ∨ ¬ p ∣ v))
    (deep : ∀ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M → p ∣ x+k*y → p ∣ x ∧ p ∣ y)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) (h : p ∣ x+k*y) : False := by
  have hn : x≠0 ∨ y≠0 := by
    by_contra! t
    exact hm ⟨z,by simpa [t.1,t.2] using he⟩
  obtain ⟨u,v,hu,hv⟩ := strip hp (fun x y => x^2+x*y+y^2)
    (by intros;ring) step _ x y le_rfl hn
  have h₁ : p ∣ u^2+u*v+v^2 := by
    obtain ⟨hx,hy⟩ := deep _ _ _ he h
    rw [hu]
    exact dvd_add (dvd_add (dvd_pow hx (by decide)) (dvd_mul_of_dvd_left hx _))
      (dvd_pow hy (by decide))
  have h₂ : p ∣ (u+k*v)*(v+k*u) := by
    rw [show (u+k*v)*(v+k*u)=k*(u^2+u*v+v^2)+(k^2-k+1)*(u*v) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_left hk _)
  rcases hp'.dvd_or_dvd h₂ with hd|hd
  · obtain ⟨ht,hj⟩ := deep u v z (by rw [hu,he]) hd
    exact hv.elim (fun g => g ht) (fun g => g hj)
  · obtain ⟨hj,ht⟩ := deep v u z (by linear_combination he+22*hu) hd
    exact hv.elim (fun g => g ht) (fun g => g hj)

theorem mixedStep {p : ℤ} (hp : Prime p) (A B : ℤ) (ht : A^2+22*B^2=p^2)
    (ha : ¬ p ∣ 2*A) (hb : ¬ p ∣ 4*B)
    (a b : ℤ) (hn : ¬ p ∣ a ∨ ¬ p ∣ b) :
    ∃ u v : ℤ, 11*u^2+2*v^2=p^2*(11*a^2+2*b^2) ∧ (¬ p ∣ u ∨ ¬ p ∣ v) := by
  by_cases h : p ∣ A*a-2*B*b
  · refine ⟨A*a+2*B*b,11*B*a-A*b,by linear_combination (11*a^2+2*b^2)*ht,Or.inl ?_⟩
    intro he
    have hu : p ∣ 2*A*a := by rw [show 2*A*a=A*a+2*B*b+(A*a-2*B*b) by ring];exact dvd_add he h
    have hv : p ∣ 4*B*b := by rw [show 4*B*b=A*a+2*B*b-(A*a-2*B*b) by ring];exact dvd_sub he h
    exact hn.elim (fun g => g ((hp.dvd_or_dvd hu).resolve_left ha))
      (fun g => g ((hp.dvd_or_dvd hv).resolve_left hb))
  · exact ⟨A*a-2*B*b,11*B*a+A*b,by linear_combination (11*a^2+2*b^2)*ht,Or.inl h⟩

theorem noMixed {p k M : ℤ} (hp : 1<p) (hp' : Prime p) (hp11 : ¬ p ∣ 11)
    (hk : p ∣ 11*k^2+2) (hm : ¬11 ∣ M)
    (step : ∀ a b : ℤ, (¬ p ∣ a ∨ ¬ p ∣ b) →
      ∃ u v : ℤ, 11*u^2+2*v^2=p^2*(11*a^2+2*b^2) ∧ (¬ p ∣ u ∨ ¬ p ∣ v))
    (deep : ∀ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M → p ∣ x+2*y+k*z → p ∣ x+2*y ∧ p ∣ z)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) (h : p ∣ x+2*y+k*z) : False := by
  have hn : x+2*y≠0 ∨ z≠0 := by
    by_contra! t
    apply hm
    rw [←he,t.2]
    exact ⟨2*(x^2+x*y+y^2),by ring⟩
  obtain ⟨u,v,hu,hv⟩ := strip hp (fun x y => 11*x^2+2*y^2)
    (by intros;ring) step _ (x+2*y) z le_rfl hn
  have h₁ : p ∣ 11*u^2+2*v^2 := by
    obtain ⟨hd,hz⟩ := deep _ _ _ he h
    rw [hu]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_pow hz (by decide)) _)
  have h₂ : p ∣ 11*((u+k*v)*(u-k*v)) := by
    rw [show 11*((u+k*v)*(u-k*v))=11*u^2+2*v^2-(11*k^2+2)*v^2 by ring]
    exact dvd_sub h₁ (dvd_mul_of_dvd_left hk _)
  have qs (l : ℤ) : l^2%2=l%2 := by
    rw [sq,Int.mul_emod]
    rcases (show l%2=0 ∨ l%2=1 by omega) with hh|hh <;> rw [hh] <;> decide
  have hr : u%2=x%2 := by have := qs u;have := qs (x+2*y);omega
  obtain ⟨b,hb⟩ : ∃ b : ℤ, u=x+2*b := ⟨(u-x)/2,by omega⟩
  subst u
  have hh : v^2+22*(x^2+x*b+b^2)=M := by nlinarith only [he,hu]
  have h₃ : p ∣ x+2*b ∧ p ∣ v := by
    rcases hp'.dvd_or_dvd ((hp'.dvd_or_dvd h₂).resolve_left hp11) with hd|hd
    · exact deep x b v hh hd
    · have hj := deep x b (-v) (by simpa using hh) (by simpa [sub_eq_add_neg] using hd)
      simpa using hj
  exact hv.elim (fun g => g h₃.1) (fun g => g h₃.2)

end TwoPrimes

/- On a nonzero split shell two distinct planes are available. -/

namespace TwoPrimes

set_option maxHeartbeats 3500000 in
theorem forbidden13 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) :
    ¬13 ∣ x+3*z ∧ ¬13 ∣ x+y+3*z ∧ ¬13 ∣ y+3*z ∧
    ¬13 ∣ y-3*z ∧ ¬13 ∣ x-3*z ∧ ¬13 ∣ x+y-3*z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [show x=13*k-3*z by omega] at he
    exact hn ⟨-4*k+y+z,-17*k-y+4*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=13*k-y-3*z by omega] at he
    exact hn ⟨-4*k-y+z,-17*k+y+4*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=13*k-3*z by omega] at he
    exact hn ⟨-4*k+x+z,-17*k-x+4*z,11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show y=13*k+3*z by omega] at he
    exact hn ⟨17*k+x+4*z,4*k-x+z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=13*k+3*z by omega] at he
    exact hn ⟨17*k+y+4*z,4*k-y+z,-11*k-2*z,by linear_combination he⟩
  · rintro ⟨k,hk⟩
    rw [show x=13*k-y+3*z by omega] at he
    exact hn ⟨17*k-y+4*z,4*k+y+z,-11*k-2*z,by linear_combination he⟩

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes13_13 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 13, v^2= -3*M) :
    13 ∣ x+3*z ∨ 13 ∣ x+y+3*z ∨ 13 ∣ y+3*z ∨
    13 ∣ y-3*z ∨ 13 ∣ x-3*z ∨ 13 ∣ x+y-3*z ∨
    13 ∣ x+4*y ∨ 13 ∣ x-3*y ∨ 13 ∣ x+2*y+z ∨
    13 ∣ x-y+z ∨ 13 ∣ x-6*y-6*z ∨ 13 ∣ x-y-z ∨
    13 ∣ x+2*y-z ∨ 13 ∣ x-6*y+6*z := by
  have table : ∀ (i : Bool) (y z : ZMod 13),
      let x : ZMod 13 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^7=h →
      x+3*z=0 ∨ x+y+3*z=0 ∨ y+3*z=0 ∨ y-3*z=0 ∨
      x-3*z=0 ∨ x+y-3*z=0 ∨ x+4*y=0 ∨ x-3*y=0 ∨
      x+2*y+z=0 ∨ x-y+z=0 ∨ x-6*y-6*z=0 ∨ x-y-z=0 ∨
      x+2*y-z=0 ∨ x-6*y+6*z=0 := by decide +kernel
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=7) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=13) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=13) hu;push_cast;linear_combination hk

theorem choose13 {M : ℤ} (hp : ∃ v : ZMod 13, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧
      (13 ∣ a+4*b ∨ 13 ∣ a+2*b+c) := by
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden13 he hn
  rcases planes13_13 he hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,z,by linear_combination he,by omega⟩
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,z,by linear_combination he,by omega⟩
  · exact ⟨y,x,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,-z,by linear_combination he,by omega⟩
  · exact ⟨x,y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,-z,by linear_combination he,by omega⟩

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem secondFlat13 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 13 ∣ M) (h : 13 ∣ x+4*y) :
    13 ∣ x-3*y ∨ 13 ∣ x+2*y+z ∨ 13 ∣ x-y+z ∨
    13 ∣ x-6*y-6*z ∨ 13 ∣ x-y-z ∨ 13 ∣ x+2*y-z ∨
    13 ∣ x-6*y+6*z := by
  have table : ∀ x y z : ZMod 13, x+4*y=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x+3*z=0 ∨ x+y+3*z=0 ∨ y+3*z=0 ∨ y-3*z=0 ∨
      x-3*z=0 ∨ x+y-3*z=0 ∨ x-3*y=0 ∨ x+2*y+z=0 ∨
      x-y+z=0 ∨ x-6*y-6*z=0 ∨ x-y-z=0 ∨ x+2*y-z=0 ∨
      x-6*y+6*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden13 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 13 ∣ t ↔ (t:ZMod 13)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem second13 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 13 ∣ M) (h : 13 ∣ x+2*y+z) :
    13 ∣ x+4*y ∨ 13 ∣ x-3*y ∨ 13 ∣ x-y+z ∨
    13 ∣ x-6*y-6*z ∨ 13 ∣ x-y-z ∨ 13 ∣ x+2*y-z ∨
    13 ∣ x-6*y+6*z := by
  have table : ∀ x y z : ZMod 13, x+2*y+z=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x+3*z=0 ∨ x+y+3*z=0 ∨ y+3*z=0 ∨ y-3*z=0 ∨
      x-3*z=0 ∨ x+y-3*z=0 ∨ x+4*y=0 ∨ x-3*y=0 ∨
      x-y+z=0 ∨ x-6*y-6*z=0 ∨ x-y-z=0 ∨ x+2*y-z=0 ∨
      x-6*y+6*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden13 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 13 ∣ t ↔ (t:ZMod 13)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem second17 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 17 ∣ M) (h : 17 ∣ y+6*z) :
    17 ∣ y-6*z ∨ 17 ∣ x+6*z ∨ 17 ∣ x+y+6*z ∨
    17 ∣ x-6*z ∨ 17 ∣ x+y-6*z := by
  have table : ∀ x y z : ZMod 17, y+6*z=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x-6*y-z=0 ∨ x+7*y-z=0 ∨ x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨
      x+5*y-5*z=0 ∨ x-4*y-5*z=0 ∨ x-4*y+5*z=0 ∨ x+5*y+5*z=0 ∨
      x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨ x+7*y+z=0 ∨ x-6*y+z=0 ∨
      y-6*z=0 ∨ x+6*z=0 ∨ x+y+6*z=0 ∨ x-6*z=0 ∨
      x+y-6*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden17 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 17 ∣ t ↔ (t:ZMod 17)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem second23 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 23 ∣ M) (h : 23 ∣ x+2*y+2*z) :
    23 ∣ x-y+2*z ∨ 23 ∣ x-11*y+z ∨ 23 ∣ x-y-2*z ∨
    23 ∣ x+2*y-2*z ∨ 23 ∣ x-11*y-z := by
  have table : ∀ x y z : ZMod 23, x+2*y+2*z=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x-3*z=0 ∨ x+y-3*z=0 ∨ y-3*z=0 ∨ y+3*z=0 ∨
      x+3*z=0 ∨ x+y+3*z=0 ∨ x+9*y-6*z=0 ∨ x-8*y-6*z=0 ∨
      x-5*y+7*z=0 ∨ x+6*y+7*z=0 ∨ x-3*y-5*z=0 ∨ x+4*y-5*z=0 ∨
      x+4*y+5*z=0 ∨ x-3*y+5*z=0 ∨ x+6*y-7*z=0 ∨ x-5*y-7*z=0 ∨
      x-8*y+6*z=0 ∨ x+9*y+6*z=0 ∨ x-y+2*z=0 ∨ x-11*y+z=0 ∨
      x-y-2*z=0 ∨ x+2*y-2*z=0 ∨ x-11*y-z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17⟩ := forbidden23 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 23 ∣ t ↔ (t:ZMod 23)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 b0 b1 b2 b3 b4
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 b0 b1 b2 b3 b4
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact f12 hc
  · exact f13 hc
  · exact f14 hc
  · exact f15 hc
  · exact f16 hc
  · exact f17 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc

end TwoPrimes

/- Two different planes at 19. -/

namespace TwoPrimes

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes19_19 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 19, v^2= -3*M) :
    19 ∣ x+5*y+4*z ∨ 19 ∣ x-4*y+4*z ∨ 19 ∣ x+4*y-3*z ∨
    19 ∣ x-3*y-3*z ∨ 19 ∣ x-5*y-z ∨ 19 ∣ x+6*y-z ∨
    19 ∣ x+6*y+z ∨ 19 ∣ x-5*y+z ∨ 19 ∣ x-3*y+3*z ∨
    19 ∣ x+4*y+3*z ∨ 19 ∣ x-4*y-4*z ∨ 19 ∣ x+5*y-4*z ∨
    19 ∣ x+8*y ∨ 19 ∣ x-7*y ∨ 19 ∣ x-y-9*z ∨
    19 ∣ x+2*y-9*z ∨ 19 ∣ x-y+9*z ∨ 19 ∣ x+2*y+9*z ∨
    19 ∣ x-9*y+5*z ∨ 19 ∣ x-9*y-5*z := by
  have table : ∀ (i : Bool) (y z : ZMod 19),
      let x : ZMod 19 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^10=h →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      x+8*y=0 ∨ x-7*y=0 ∨ x-y-9*z=0 ∨ x+2*y-9*z=0 ∨
      x-y+9*z=0 ∨ x+2*y+9*z=0 ∨ x-9*y+5*z=0 ∨ x-9*y-5*z=0 := by decide +kernel
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=10) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b18;apply unscale (q:=19) hu;push_cast;linear_combination hk
  · apply b19;apply unscale (q:=19) hu;push_cast;linear_combination hk

theorem choose19 {M : ℤ} (hp : ∃ v : ZMod 19, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧
      (19 ∣ a+8*b ∨ 19 ∣ a+2*b+10*c) := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  rcases planes19_19 he hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact (f6 h).elim
  · exact (f7 h).elim
  · exact (f8 h).elim
  · exact (f9 h).elim
  · exact (f10 h).elim
  · exact (f11 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,z,by linear_combination he,by omega⟩
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,-z,by linear_combination he,by omega⟩
  · exact ⟨x,y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,z,by linear_combination he,by omega⟩
  · exact ⟨y,x,-z,by linear_combination he,by omega⟩

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem secondFlat19 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 19 ∣ M) (h : 19 ∣ x+8*y) :
    19 ∣ x-7*y ∨ 19 ∣ x-y-9*z ∨ 19 ∣ x+2*y-9*z ∨
    19 ∣ x-y+9*z ∨ 19 ∣ x+2*y+9*z ∨ 19 ∣ x-9*y+5*z ∨
    19 ∣ x-9*y-5*z := by
  have table : ∀ x y z : ZMod 19, x+8*y=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      x-7*y=0 ∨ x-y-9*z=0 ∨ x+2*y-9*z=0 ∨ x-y+9*z=0 ∨
      x+2*y+9*z=0 ∨ x-9*y+5*z=0 ∨ x-9*y-5*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 19 ∣ t ↔ (t:ZMod 19)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem second19 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 19 ∣ M) (h : 19 ∣ x+2*y+10*z) :
    19 ∣ x+8*y ∨ 19 ∣ x-7*y ∨ 19 ∣ x-y-9*z ∨
    19 ∣ x-y+9*z ∨ 19 ∣ x+2*y+9*z ∨ 19 ∣ x-9*y+5*z ∨
    19 ∣ x-9*y-5*z := by
  have table : ∀ x y z : ZMod 19, x+2*y+10*z=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      x+8*y=0 ∨ x-7*y=0 ∨ x-y-9*z=0 ∨ x-y+9*z=0 ∨
      x+2*y+9*z=0 ∨ x-9*y+5*z=0 ∨ x-9*y-5*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 19 ∣ t ↔ (t:ZMod 19)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

end TwoPrimes

/- Contradictions from the second plane, or a binary rotation. -/

namespace TwoPrimes

set_option maxHeartbeats 1800000 in
theorem no17Pole_19 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 17 ∣ M) (hq : ∃ v : ZMod 19, v^2= -3*M) (hqn : ¬ 19 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 17 ∣ y+6*z) : False := by
  have hr := axial17_19 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second17 he hn hpn h with h2|h2|h2|h2|h2
  · have ht := axial17_19 (x:=x) (y:=y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-8*b-8*d-5*x,by linear_combination -8*hb-8*hd⟩
      ⟨a-3*b-3*d-2*x,by linear_combination ha-3*hb-3*hd⟩
      ⟨-9*b+9*d+z,by linear_combination -9*hb+9*hd⟩
  · have ht := axial17_19 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨7*a+6*c-x-y,by linear_combination 7*ha+6*hc⟩
      ⟨6*a+7*c-x-y,by linear_combination 6*ha+7*hc⟩
      ⟨4*a+b-2*c,by linear_combination 4*ha+hb-2*hc⟩
  · have ht := axial17_19 (x:=x) (y:=-x-y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-e,by linear_combination -heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-6*a-6*c+x,by linear_combination -6*ha-6*hc⟩
      ⟨-6*a-7*c+x,by linear_combination -6*ha-7*hc⟩
      ⟨2*a+b+2*c,by linear_combination 2*ha+hb+2*hc⟩
  · have ht := axial17_19 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨7*a+6*c-x-y,by linear_combination 7*ha+6*hc⟩
      ⟨6*a+7*c-x-y,by linear_combination 6*ha+7*hc⟩
      ⟨4*a+b-2*c,by linear_combination 4*ha+hb-2*hc⟩
  · have ht := axial17_19 (x:=x) (y:=-x-y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-e,by linear_combination -heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-6*a-6*c+x,by linear_combination -6*ha-6*hc⟩
      ⟨-6*a-7*c+x,by linear_combination -6*ha-7*hc⟩
      ⟨2*a+b+2*c,by linear_combination 2*ha+hb+2*hc⟩

theorem distinct17_19 {M : ℤ}
    (hp : ∃ v : ZMod 17, v^2= -3*M) (hpn : ¬ 17 ∣ M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hqn : ¬ 19 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose17 hp hn he
  exact no17Pole_19 hn hpn hq hqn x y z h hp

set_option maxHeartbeats 1800000 in
theorem no17Pole_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 17 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 17 ∣ y+6*z) : False := by
  have hr := axial17_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second17 he hn hpn h with h2|h2|h2|h2|h2
  · have ht := axial17_31 (x:=x) (y:=y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-7*b-7*d-9*x,by linear_combination -7*hb-7*hd⟩
      ⟨a+14*b+14*d+18*x,by linear_combination ha+14*hb+14*hd⟩
      ⟨-15*b+15*d+z,by linear_combination -15*hb+15*hd⟩
  · have ht := axial17_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨3*a+b+14*c-y,by linear_combination 3*ha+hb+14*hc⟩
  · have ht := axial17_31 (x:=x) (y:=-x-y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-e,by linear_combination -heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-10*a-10*c+x,by linear_combination -10*ha-10*hc⟩
      ⟨-10*a-11*c+x,by linear_combination -10*ha-11*hc⟩
      ⟨-14*a+b-14*c+2*x,by linear_combination -14*ha+hb-14*hc⟩
  · have ht := axial17_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨3*a+b+14*c-y,by linear_combination 3*ha+hb+14*hc⟩
  · have ht := axial17_31 (x:=x) (y:=-x-y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-e,by linear_combination -heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact avoids he hqn
      ⟨-10*a-10*c+x,by linear_combination -10*ha-10*hc⟩
      ⟨-10*a-11*c+x,by linear_combination -10*ha-11*hc⟩
      ⟨-14*a+b-14*c+2*x,by linear_combination -14*ha+hb-14*hc⟩

theorem distinct17_31 {M : ℤ}
    (hp : ∃ v : ZMod 17, v^2= -3*M) (hpn : ¬ 17 ∣ M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose17 hp hn he
  exact no17Pole_31 hn hpn hq hqn x y z h hp

set_option maxHeartbeats 1800000 in
theorem deep23_19 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 23 ∣ M) (hq : ∃ v : ZMod 19, v^2= -3*M) (hqn : ¬ 19 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 23 ∣ x+2*y+2*z) : 23 ∣ x+2*y ∧ 23 ∣ z := by
  have hr := mixed23_19 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second23 he hn hpn h with h2|h2|h2|h2|h2
  · have ht := mixed23_19 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-6*a+7*c+y,by linear_combination -6*ha+7*hc⟩
      ⟨-6*a+6*c+y,by linear_combination -6*ha+6*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed23_19 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨6*a+7*c-x-y,by linear_combination 6*ha+7*hc⟩
      ⟨7*a+6*c-x-y,by linear_combination 7*ha+6*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed23_19 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-6*a+7*c+y,by linear_combination -6*ha+7*hc⟩
      ⟨-6*a+6*c+y,by linear_combination -6*ha+6*hc⟩
      ⟨b,by linear_combination hb⟩
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨-11*a-11*b+x+2*y,by linear_combination -11*ha-11*hb⟩
    · exact ⟨6*a-6*b-z,by linear_combination 6*ha-6*hb⟩
  · have ht := mixed23_19 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨6*a+7*c-x-y,by linear_combination 6*ha+7*hc⟩
      ⟨7*a+6*c-x-y,by linear_combination 7*ha+6*hc⟩
      ⟨b,by linear_combination hb⟩

theorem distinct23_19 {M : ℤ} (hm : ¬11 ∣ M)
    (hp : ∃ v : ZMod 23, v^2= -3*M) (hpn : ¬ 23 ∣ M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hqn : ¬ 19 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose23 hp hn he
  have hs := mixedStep (p:=23) (by norm_num) 21 2 (by decide) (by norm_num) (by norm_num)
  exact noMixed (p:=23) (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hm hs (deep23_19 hn hpn hq hqn) h hp

set_option maxHeartbeats 1800000 in
theorem deep23_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 23 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 23 ∣ x+2*y+2*z) : 23 ∣ x+2*y ∧ 23 ∣ z := by
  have hr := mixed23_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second23 he hn hpn h with h2|h2|h2|h2|h2
  · have ht := mixed23_31 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed23_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed23_31 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨-11*a-11*b+x+2*y,by linear_combination -11*ha-11*hb⟩
    · exact ⟨6*a-6*b-z,by linear_combination 6*ha-6*hb⟩
  · have ht := mixed23_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩

theorem distinct23_31 {M : ℤ} (hm : ¬11 ∣ M)
    (hp : ∃ v : ZMod 23, v^2= -3*M) (hpn : ¬ 23 ∣ M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose23 hp hn he
  have hs := mixedStep (p:=23) (by norm_num) 21 2 (by decide) (by norm_num) (by norm_num)
  exact noMixed (p:=23) (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hm hs (deep23_31 hn hpn hq hqn) h hp

set_option maxHeartbeats 1800000 in
theorem deepFlat13_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 13 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 13 ∣ x+4*y) : 13 ∣ x ∧ 13 ∣ y := by
  have hr := flat13_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases secondFlat13 he hn hpn h with h2|h2|h2|h2|h2|h2|h2
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨6*a-5*b-3*y,by linear_combination 6*ha-5*hb⟩
    · exact ⟨2*a-2*b-y,by linear_combination 2*ha-2*hb⟩
  · have ht := mixed13_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed13_31 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed13_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y+z,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed13_31 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩
  · have ht := mixed13_31 (x:=x) (y:=y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩
  · have ht := mixed13_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y-z,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩

set_option maxHeartbeats 1800000 in
theorem deep13_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 13 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 13 ∣ x+2*y+z) : 13 ∣ x+2*y ∧ 13 ∣ z := by
  have hr := mixed13_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second13 he hn hpn h with h2|h2|h2|h2|h2|h2|h2
  · have ht := flat13_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨c,by linear_combination hc⟩
      ⟨-15*a+15*c+y,by linear_combination -15*ha+15*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := flat13_31 (x:=x) (y:=-x-y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-3*e-y,by linear_combination -3*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨c,by linear_combination hc⟩
      ⟨-15*a+15*c+y,by linear_combination -15*ha+15*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed13_31 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed13_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y+z,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed13_31 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨-6*a-6*b+x+2*y,by linear_combination -6*ha-6*hb⟩
    · exact ⟨-6*a+6*b+z,by linear_combination -6*ha+6*hb⟩
  · have ht := mixed13_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y-z,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩

theorem distinct13_31 {M : ℤ} (hm : ¬11 ∣ M)
    (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 13, v^2= -3*M) (hpn : ¬ 13 ∣ M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose13 hp hn he
  rcases hp with hp|hp
  · have step (u v : ℤ) (hv : ¬ 13 ∣ u ∨ ¬ 13 ∣ v) :
        ∃ r s : ℤ, r^2+r*s+s^2=13^2*(u^2+u*v+v^2) ∧ (¬ 13 ∣ r ∨ ¬ 13 ∣ s) := by
      by_cases hu : 13 ∣ 15*u+8*v
      · refine ⟨15*v+8*u,-7*v-15*u,by ring,Or.inl ?_⟩
        rintro ⟨B,hB⟩
        obtain ⟨A,hA⟩ := hu
        exact hv.elim (fun g => g ⟨3*A+B-4*u-3*v,by linear_combination 3*hA+hB⟩) (fun g => g ⟨A+3*B-3*u-4*v,by linear_combination hA+3*hB⟩)
      exact ⟨15*u+8*v,-7*u-15*v,by ring,Or.inl hu⟩
    exact noFlat (p:=13) (k:=4) (by decide) (by norm_num) (by norm_num)
      hexc step (deepFlat13_31 hn hpn hq hqn) h hp
  have hs := mixedStep (p:=13) (by norm_num) 9 2 (by decide) (by norm_num) (by norm_num)
  exact noMixed (p:=13) (k:=1) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hm hs (by simpa only [one_mul] using deep13_31 hn hpn hq hqn) h (by simpa only [one_mul] using hp)

set_option maxHeartbeats 1800000 in
theorem deepFlat19_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 19 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 19 ∣ x+8*y) : 19 ∣ x ∧ 19 ∣ y := by
  have hr := flat19_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases secondFlat19 he hn hpn h with h2|h2|h2|h2|h2|h2|h2
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨3*a-2*b-2*y,by linear_combination 3*ha-2*hb⟩
    · exact ⟨-5*a+5*b+4*y,by linear_combination -5*ha+5*hb⟩
  · have ht := mixed19_31 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e+z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed19_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e+z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed19_31 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e-z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩
  · have ht := mixed19_31 (x:=x) (y:=y) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e-z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩
  · have ht := mixed19_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨d,by linear_combination hd⟩
  · have ht := mixed19_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨a,by linear_combination ha⟩
      ⟨b,by linear_combination hb⟩
      ⟨-d,by linear_combination -hd⟩

set_option maxHeartbeats 1800000 in
theorem deep19_31 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 19 ∣ M) (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (x y z : ℤ) (he : z^2+22*(x^2+x*y+y^2)=M)
    (h : 19 ∣ x+2*y+10*z) : 19 ∣ x+2*y ∧ 19 ∣ z := by
  have hr := mixed19_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h;exact ⟨e,by linear_combination heq⟩)
  rcases second19 he hn hpn h with h2|h2|h2|h2|h2|h2|h2
  · have ht := flat19_31 (x:=x) (y:=y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨c,by linear_combination hc⟩
      ⟨-15*a+15*c+y,by linear_combination -15*ha+15*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := flat19_31 (x:=x) (y:=-x-y) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨-7*e-3*y,by linear_combination -7*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨c,by linear_combination hc⟩
      ⟨-15*a+15*c+y,by linear_combination -15*ha+15*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed19_31 (x:=-x-y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e+z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed19_31 (x:=-x-y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨e-z,by linear_combination heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨-10*a+11*c+y,by linear_combination -10*ha+11*hc⟩
      ⟨-10*a+10*c+y,by linear_combination -10*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h2
    constructor
    · exact ⟨-9*a-9*b+x+2*y+9*z,by linear_combination -9*ha-9*hb⟩
    · exact ⟨a-b,by linear_combination ha-hb⟩
  · have ht := mixed19_31 (x:=y) (y:=x) (z:=z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩
  · have ht := mixed19_31 (x:=y) (y:=x) (z:=-z) (by linear_combination he) hn hq hqn (by obtain ⟨e,heq⟩ := h2;exact ⟨2*e+y,by linear_combination 2*heq⟩)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hr
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ht
    exact False.elim <| avoids he hqn
      ⟨10*a+11*c-x-y,by linear_combination 10*ha+11*hc⟩
      ⟨11*a+10*c-x-y,by linear_combination 11*ha+10*hc⟩
      ⟨b,by linear_combination hb⟩

theorem distinct19_31 {M : ℤ} (hm : ¬11 ∣ M)
    (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 19, v^2= -3*M) (hpn : ¬ 19 ∣ M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose19 hp hn he
  rcases hp with hp|hp
  · have step (u v : ℤ) (hv : ¬ 19 ∣ u ∨ ¬ 19 ∣ v) :
        ∃ r s : ℤ, r^2+r*s+s^2=19^2*(u^2+u*v+v^2) ∧ (¬ 19 ∣ r ∨ ¬ 19 ∣ s) := by
      by_cases hu : 19 ∣ 21*u+16*v
      · refine ⟨21*v+16*u,-5*v-21*u,by ring,Or.inl ?_⟩
        rintro ⟨B,hB⟩
        obtain ⟨A,hA⟩ := hu
        exact hv.elim (fun g => g ⟨-8*A+7*B+3*u-v,by linear_combination -8*hA+7*hB⟩) (fun g => g ⟨7*A-8*B-u+3*v,by linear_combination 7*hA-8*hB⟩)
      exact ⟨21*u+16*v,-5*u-21*v,by ring,Or.inl hu⟩
    exact noFlat (p:=19) (k:=8) (by decide) (by norm_num) (by norm_num)
      hexc step (deepFlat19_31 hn hpn hq hqn) h hp
  have hs := mixedStep (p:=19) (by norm_num) 3 4 (by decide) (by norm_num) (by norm_num)
  exact noMixed (p:=19) (k:=10) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hm hs (deep19_31 hn hpn hq hqn) h hp

end TwoPrimes

/- If 7 divides the level, a second prime can suffice. -/

namespace TwoPrimes

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes7_7 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 7, v^2= -3*M) :
    7 ∣ x-z ∨ 7 ∣ x+y-z ∨ 7 ∣ y-z ∨
    7 ∣ y+z ∨ 7 ∣ x+z ∨ 7 ∣ x+y+z ∨
    7 ∣ x-2*y ∨ 7 ∣ x+3*y := by
  have table : ∀ (i : Bool) (y z : ZMod 7),
      let x : ZMod 7 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^4=h →
      x-z=0 ∨ x+y-z=0 ∨ y-z=0 ∨ y+z=0 ∨
      x+z=0 ∨ x+y+z=0 ∨ x-2*y=0 ∨ x+3*y=0 := by decide +kernel
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=4) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=7) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=7) hu;push_cast;linear_combination hk

theorem spin13 (u v : ℤ) (hv : ¬ 13 ∣ u ∨ ¬ 13 ∣ v) :
    ∃ r s : ℤ, r^2+r*s+s^2=13^2*(u^2+u*v+v^2) ∧ (¬ 13 ∣ r ∨ ¬ 13 ∣ s) := by
  by_cases hu : 13 ∣ 15*u+8*v
  · refine ⟨15*v+8*u,-7*v-15*u,by ring,Or.inl ?_⟩
    rintro ⟨B,hB⟩
    obtain ⟨A,hA⟩ := hu
    exact hv.elim (fun g => g ⟨3*A+B-4*u-3*v,by linear_combination 3*hA+hB⟩) (fun g => g ⟨A+3*B-3*u-4*v,by linear_combination hA+3*hB⟩)
  exact ⟨15*u+8*v,-7*u-15*v,by ring,Or.inl hu⟩

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem force7_13 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 13, v^2= -3*M) (hm : ¬ 13 ∣ M)
    (h : 7 ∣ x-2*y) : 13 ∣ x ∧ 13 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 13),
      let x : ZMod 13 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^7=h → h≠0 →
      x+3*z=0 ∨ x+y+3*z=0 ∨ y+3*z=0 ∨ y-3*z=0 ∨
      x-3*z=0 ∨ x+y-3*z=0 ∨ 8*x+5*y+21*z=0 ∨ 5*x-3*y+21*z=0 ∨
      -3*x-8*y+21*z=0 ∨ -3*x-8*y-21*z=0 ∨ 8*x+5*y-21*z=0 ∨ 5*x-3*y-21*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 13)≠0 := by decide
  have hqp : (7:ZMod 13)≠0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=7) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=13) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 8*x+5*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ -3*x-8*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (7:ℤ) ∣ 7*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (7:ℤ)^2≠0))
    rw [show (7:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(7*w)^2+
        22*((7*u)^2+(7*u)*(7*v)+(7*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 49*he
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden13 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := forbidden13 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 13)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 13)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 13)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=13) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hu'+3*hw')
  · exfalso;apply g1;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hu'+hv'+3*hw')
  · exfalso;apply g2;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hv'+3*hw')
  · exfalso;apply g3;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hv'-3*hw')
  · exfalso;apply g4;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hu'-3*hw')
  · exfalso;apply g5;apply unscale (q:=13) hs';push_cast
    linear_combination hk - s*(hu'+hv'-3*hw')
  · constructor
    · apply unscale (q:=13) hs;linear_combination hk.1
    · apply unscale (q:=13) hs;linear_combination hk.2

theorem distinct7_13 {M : ℤ} (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 7, v^2= -3*M)
    (hq : ∃ v : ZMod 13, v^2= -3*M) (hqn : ¬ 13 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,z,he⟩ := hs
  have hnz : a≠0 ∨ b≠0 := by
    by_contra! h
    exact hexc ⟨z,by simpa [h.1,h.2] using he⟩
  obtain ⟨x,y,heq,hxy⟩ := strip (p:=13) (by decide) (fun x y => x^2+x*y+y^2)
    (by intros;ring) spin13 _ a b le_rfl hnz
  have h : z^2+22*(x^2+x*y+y^2)=M := by rw [heq,he]
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 h hn
  rcases planes7_7 h hp with hd|hd|hd|hd|hd|hd|hd|hd
  · exact f0 hd
  · exact f1 hd
  · exact f2 hd
  · exact f3 hd
  · exact f4 hd
  · exact f5 hd
  · obtain ⟨hx,hy⟩ := force7_13 h hn hq hqn hd
    exact hxy.elim (fun g => g hx) (fun g => g hy)
  · obtain ⟨hy,hx⟩ := force7_13 (x:=y) (y:=x) (z:=z) (by linear_combination h)
      hn hq hqn (by obtain ⟨k,hk⟩ := hd;exact ⟨-2*k+y,by linear_combination -2*hk⟩)
    exact hxy.elim (fun g => g hx) (fun g => g hy)

theorem spin19 (u v : ℤ) (hv : ¬ 19 ∣ u ∨ ¬ 19 ∣ v) :
    ∃ r s : ℤ, r^2+r*s+s^2=19^2*(u^2+u*v+v^2) ∧ (¬ 19 ∣ r ∨ ¬ 19 ∣ s) := by
  by_cases hu : 19 ∣ 21*u+16*v
  · refine ⟨21*v+16*u,-5*v-21*u,by ring,Or.inl ?_⟩
    rintro ⟨B,hB⟩
    obtain ⟨A,hA⟩ := hu
    exact hv.elim (fun g => g ⟨-8*A+7*B+3*u-v,by linear_combination -8*hA+7*hB⟩) (fun g => g ⟨7*A-8*B-u+3*v,by linear_combination 7*hA-8*hB⟩)
  exact ⟨21*u+16*v,-5*u-21*v,by ring,Or.inl hu⟩

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem force7_19 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hm : ¬ 19 ∣ M)
    (h : 7 ∣ x-2*y) : 19 ∣ x ∧ 19 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 19),
      let x : ZMod 19 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^10=h → h≠0 →
      x+5*y+4*z=0 ∨ x-4*y+4*z=0 ∨ x+4*y-3*z=0 ∨ x-3*y-3*z=0 ∨
      x-5*y-z=0 ∨ x+6*y-z=0 ∨ x+6*y+z=0 ∨ x-5*y+z=0 ∨
      x-3*y+3*z=0 ∨ x+4*y+3*z=0 ∨ x-4*y-4*z=0 ∨ x+5*y-4*z=0 ∨
      -7*x-35*y+28*z=0 ∨ 20*x+37*y+28*z=0 ∨ -4*x-27*y-21*z=0 ∨ 17*x+29*y-21*z=0 ∨
      23*x+45*y-7*z=0 ∨ -10*x-43*y-7*z=0 ∨ -10*x-43*y+7*z=0 ∨ 23*x+45*y+7*z=0 ∨
      17*x+29*y+21*z=0 ∨ -4*x-27*y+21*z=0 ∨ 20*x+37*y-28*z=0 ∨ -7*x-35*y-28*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 19)≠0 := by decide
  have hqp : (7:ZMod 19)≠0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=10) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=19) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 8*x+5*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ -3*x-8*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (7:ℤ) ∣ 7*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (7:ℤ)^2≠0))
    rw [show (7:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(7*w)^2+
        22*((7*u)^2+(7*u)*(7*v)+(7*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 49*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := forbidden19 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := forbidden19 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 19)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 19)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 19)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=19) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+4*hw')
  · exfalso;apply g1;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+4*hw')
  · exfalso;apply g2;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-3*hw')
  · exfalso;apply g3;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-3*hw')
  · exfalso;apply g4;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'-hw')
  · exfalso;apply g5;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'-hw')
  · exfalso;apply g6;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+6*hv'+hw')
  · exfalso;apply g7;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-5*hv'+hw')
  · exfalso;apply g8;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+3*hw')
  · exfalso;apply g9;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+3*hw')
  · exfalso;apply g10;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-4*hw')
  · exfalso;apply g11;apply unscale (q:=19) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-4*hw')
  · constructor
    · apply unscale (q:=19) hs;linear_combination hk.1
    · apply unscale (q:=19) hs;linear_combination hk.2

theorem distinct7_19 {M : ℤ} (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 7, v^2= -3*M)
    (hq : ∃ v : ZMod 19, v^2= -3*M) (hqn : ¬ 19 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,z,he⟩ := hs
  have hnz : a≠0 ∨ b≠0 := by
    by_contra! h
    exact hexc ⟨z,by simpa [h.1,h.2] using he⟩
  obtain ⟨x,y,heq,hxy⟩ := strip (p:=19) (by decide) (fun x y => x^2+x*y+y^2)
    (by intros;ring) spin19 _ a b le_rfl hnz
  have h : z^2+22*(x^2+x*y+y^2)=M := by rw [heq,he]
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 h hn
  rcases planes7_7 h hp with hd|hd|hd|hd|hd|hd|hd|hd
  · exact f0 hd
  · exact f1 hd
  · exact f2 hd
  · exact f3 hd
  · exact f4 hd
  · exact f5 hd
  · obtain ⟨hx,hy⟩ := force7_19 h hn hq hqn hd
    exact hxy.elim (fun g => g hx) (fun g => g hy)
  · obtain ⟨hy,hx⟩ := force7_19 (x:=y) (y:=x) (z:=z) (by linear_combination h)
      hn hq hqn (by obtain ⟨k,hk⟩ := hd;exact ⟨-2*k+y,by linear_combination -2*hk⟩)
    exact hxy.elim (fun g => g hx) (fun g => g hy)

theorem spin31 (u v : ℤ) (hv : ¬ 31 ∣ u ∨ ¬ 31 ∣ v) :
    ∃ r s : ℤ, r^2+r*s+s^2=31^2*(u^2+u*v+v^2) ∧ (¬ 31 ∣ r ∨ ¬ 31 ∣ s) := by
  by_cases hu : 31 ∣ 35*u+24*v
  · refine ⟨35*v+24*u,-11*v-35*u,by ring,Or.inl ?_⟩
    rintro ⟨B,hB⟩
    obtain ⟨A,hA⟩ := hu
    exact hv.elim (fun g => g ⟨-2*A+12*B-7*u-12*v,by linear_combination -2*hA+12*hB⟩) (fun g => g ⟨12*A-2*B-12*u-7*v,by linear_combination 12*hA-2*hB⟩)
  exact ⟨35*u+24*v,-11*u-35*v,by ring,Or.inl hu⟩

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem force7_31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hm : ¬ 31 ∣ M)
    (h : 7 ∣ x-2*y) : 31 ∣ x ∧ 31 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h → h≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      29*x+61*y-42*z=0 ∨ -16*x-59*y-42*z=0 ∨ 35*x+77*y-56*z=0 ∨ -22*x-75*y-56*z=0 ∨
      -4*x-27*y+49*z=0 ∨ 17*x+29*y+49*z=0 ∨ 17*x+29*y-49*z=0 ∨ -4*x-27*y-49*z=0 ∨
      -22*x-75*y+56*z=0 ∨ 35*x+77*y+56*z=0 ∨ -16*x-59*y+42*z=0 ∨ 29*x+61*y+42*z=0 ∨
      32*x+69*y-84*z=0 ∨ -19*x-67*y-84*z=0 ∨ 20*x+37*y-98*z=0 ∨ -7*x-35*y-98*z=0 ∨
      -13*x-51*y+63*z=0 ∨ 26*x+53*y+63*z=0 ∨ 26*x+53*y-63*z=0 ∨ -13*x-51*y-63*z=0 ∨
      -7*x-35*y+98*z=0 ∨ 20*x+37*y+98*z=0 ∨ -19*x-67*y+84*z=0 ∨ 32*x+69*y+84*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 31)≠0 := by decide
  have hqp : (7:ZMod 31)≠0 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=16) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=31) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 8*x+5*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ -3*x-8*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (7:ℤ) ∣ 7*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (7:ℤ)^2≠0))
    rw [show (7:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(7*w)^2+
        22*((7*u)^2+(7*u)*(7*v)+(7*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 49*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden31 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 31)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 31)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 31)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=31) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-6*hw')
  · exfalso;apply g1;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-6*hw')
  · exfalso;apply g2;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g3;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g4;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+7*hw')
  · exfalso;apply g5;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+7*hw')
  · exfalso;apply g6;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-7*hw')
  · exfalso;apply g7;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-7*hw')
  · exfalso;apply g8;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g9;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g10;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+6*hw')
  · exfalso;apply g11;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+6*hw')
  · exfalso;apply g12;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'-12*hw')
  · exfalso;apply g13;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'-12*hw')
  · exfalso;apply g14;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'-14*hw')
  · exfalso;apply g15;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'-14*hw')
  · exfalso;apply g16;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'+9*hw')
  · exfalso;apply g17;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'+9*hw')
  · exfalso;apply g18;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-6*hv'-9*hw')
  · exfalso;apply g19;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+7*hv'-9*hw')
  · exfalso;apply g20;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+5*hv'+14*hw')
  · exfalso;apply g21;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-4*hv'+14*hw')
  · exfalso;apply g22;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'+9*hv'+12*hw')
  · exfalso;apply g23;apply unscale (q:=31) hs';push_cast
    linear_combination hk - s*(hu'-8*hv'+12*hw')
  · constructor
    · apply unscale (q:=31) hs;linear_combination hk.1
    · apply unscale (q:=31) hs;linear_combination hk.2

theorem distinct7_31 {M : ℤ} (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 7, v^2= -3*M)
    (hq : ∃ v : ZMod 31, v^2= -3*M) (hqn : ¬ 31 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,z,he⟩ := hs
  have hnz : a≠0 ∨ b≠0 := by
    by_contra! h
    exact hexc ⟨z,by simpa [h.1,h.2] using he⟩
  obtain ⟨x,y,heq,hxy⟩ := strip (p:=31) (by decide) (fun x y => x^2+x*y+y^2)
    (by intros;ring) spin31 _ a b le_rfl hnz
  have h : z^2+22*(x^2+x*y+y^2)=M := by rw [heq,he]
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 h hn
  rcases planes7_7 h hp with hd|hd|hd|hd|hd|hd|hd|hd
  · exact f0 hd
  · exact f1 hd
  · exact f2 hd
  · exact f3 hd
  · exact f4 hd
  · exact f5 hd
  · obtain ⟨hx,hy⟩ := force7_31 h hn hq hqn hd
    exact hxy.elim (fun g => g hx) (fun g => g hy)
  · obtain ⟨hy,hx⟩ := force7_31 (x:=y) (y:=x) (z:=z) (by linear_combination h)
      hn hq hqn (by obtain ⟨k,hk⟩ := hd;exact ⟨-2*k+y,by linear_combination -2*hk⟩)
    exact hxy.elim (fun g => g hx) (fun g => g hy)

theorem spin37 (u v : ℤ) (hv : ¬ 37 ∣ u ∨ ¬ 37 ∣ v) :
    ∃ r s : ℤ, r^2+r*s+s^2=37^2*(u^2+u*v+v^2) ∧ (¬ 37 ∣ r ∨ ¬ 37 ∣ s) := by
  by_cases hu : 37 ∣ 40*u+33*v
  · refine ⟨40*v+33*u,-7*v-40*u,by ring,Or.inl ?_⟩
    rintro ⟨B,hB⟩
    obtain ⟨A,hA⟩ := hu
    exact hv.elim (fun g => g ⟨-11*A+10*B+3*u-v,by linear_combination -11*hA+10*hB⟩) (fun g => g ⟨10*A-11*B-u+3*v,by linear_combination 10*hA-11*hB⟩)
  exact ⟨40*u+33*v,-7*u-40*v,by ring,Or.inl hu⟩

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem force7_37 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hm : ¬ 37 ∣ M)
    (h : 7 ∣ x-2*y) : 37 ∣ x ∧ 37 ∣ y := by
  have table : ∀ (i : Bool) (y z : ZMod 37),
      let x : ZMod 37 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^19=h → h≠0 →
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x-11*y-14*z=0 ∨ x+12*y-14*z=0 ∨
      x+4*y-5*z=0 ∨ x-3*y-5*z=0 ∨ x-3*y+5*z=0 ∨ x+4*y+5*z=0 ∨
      x+12*y+14*z=0 ∨ x-11*y+14*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x-13*y-6*z=0 ∨ x+14*y-6*z=0 ∨ x+17*y+9*z=0 ∨ x-16*y+9*z=0 ∨
      x+8*y-11*z=0 ∨ x-7*y-11*z=0 ∨ x-7*y+11*z=0 ∨ x+8*y+11*z=0 ∨
      x-16*y-9*z=0 ∨ x+17*y-9*z=0 ∨ x+14*y+6*z=0 ∨ x-13*y+6*z=0 ∨
      -22*x-75*y+56*z=0 ∨ 35*x+77*y+56*z=0 ∨ 41*x+93*y-98*z=0 ∨ -28*x-91*y-98*z=0 ∨
      -4*x-27*y-35*z=0 ∨ 17*x+29*y-35*z=0 ∨ 17*x+29*y+35*z=0 ∨ -4*x-27*y+35*z=0 ∨
      -28*x-91*y+98*z=0 ∨ 41*x+93*y+98*z=0 ∨ 35*x+77*y-56*z=0 ∨ -22*x-75*y-56*z=0 ∨
      47*x+109*y-42*z=0 ∨ -34*x-107*y-42*z=0 ∨ -43*x-131*y+63*z=0 ∨ 56*x+133*y+63*z=0 ∨
      -16*x-59*y-77*z=0 ∨ 29*x+61*y-77*z=0 ∨ 29*x+61*y+77*z=0 ∨ -16*x-59*y+77*z=0 ∨
      56*x+133*y-63*z=0 ∨ -43*x-131*y-63*z=0 ∨ -34*x-107*y+42*z=0 ∨ 47*x+109*y+42*z=0 ∨
      x=0 ∧ y=0 := by decide +kernel
  have hq3 : (3:ZMod 37)≠0 := by decide
  have hqp : (7:ZMod 37)≠0 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h⟩ := chart (r:=19) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=37) he hm hs).resolve_right hq3
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 8*x+5*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ -3*x-8*y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨w,hw⟩ : (7:ℤ) ∣ 7*z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hG : w^2+22*(u^2+u*v+v^2)=M := by
    apply (mul_left_cancel₀ (by decide : (7:ℤ)^2≠0))
    rw [show (7:ℤ)^2*(w^2+22*(u^2+u*v+v^2))=(7*w)^2+
        22*((7*u)^2+(7*u)*(7*v)+(7*v)^2) by ring,←hu,←hv,←hw]
    linear_combination 49*he
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden37 he hn
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23⟩ := forbidden37 hG hn
  have hu' := congrArg (fun r : ℤ => (r:ZMod 37)) hu
  have hv' := congrArg (fun r : ℤ => (r:ZMod 37)) hv
  have hw' := congrArg (fun r : ℤ => (r:ZMod 37)) hw
  push_cast at hu' hv' hw'
  have hs' := mul_ne_zero hs hqp
  rcases key h hzero with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · exfalso;apply f0;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f1;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f2;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f3;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f4;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f5;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f6;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f7;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f8;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f9;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f10;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f11;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f12;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f13;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f14;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f15;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f16;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f17;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f18;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f19;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f20;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f21;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f22;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply f23;apply unscale (q:=37) hs;push_cast;linear_combination hk
  · exfalso;apply g0;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'+8*hw')
  · exfalso;apply g1;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'+8*hw')
  · exfalso;apply g2;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-11*hv'-14*hw')
  · exfalso;apply g3;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+12*hv'-14*hw')
  · exfalso;apply g4;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'-5*hw')
  · exfalso;apply g5;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'-5*hw')
  · exfalso;apply g6;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-3*hv'+5*hw')
  · exfalso;apply g7;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+4*hv'+5*hw')
  · exfalso;apply g8;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+12*hv'+14*hw')
  · exfalso;apply g9;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-11*hv'+14*hw')
  · exfalso;apply g10;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-9*hv'-8*hw')
  · exfalso;apply g11;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+10*hv'-8*hw')
  · exfalso;apply g12;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-13*hv'-6*hw')
  · exfalso;apply g13;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+14*hv'-6*hw')
  · exfalso;apply g14;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+17*hv'+9*hw')
  · exfalso;apply g15;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-16*hv'+9*hw')
  · exfalso;apply g16;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'-11*hw')
  · exfalso;apply g17;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'-11*hw')
  · exfalso;apply g18;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-7*hv'+11*hw')
  · exfalso;apply g19;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+8*hv'+11*hw')
  · exfalso;apply g20;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-16*hv'-9*hw')
  · exfalso;apply g21;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+17*hv'-9*hw')
  · exfalso;apply g22;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'+14*hv'+6*hw')
  · exfalso;apply g23;apply unscale (q:=37) hs';push_cast
    linear_combination hk - s*(hu'-13*hv'+6*hw')
  · constructor
    · apply unscale (q:=37) hs;linear_combination hk.1
    · apply unscale (q:=37) hs;linear_combination hk.2

theorem distinct7_37 {M : ℤ} (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 7, v^2= -3*M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,z,he⟩ := hs
  have hnz : a≠0 ∨ b≠0 := by
    by_contra! h
    exact hexc ⟨z,by simpa [h.1,h.2] using he⟩
  obtain ⟨x,y,heq,hxy⟩ := strip (p:=37) (by decide) (fun x y => x^2+x*y+y^2)
    (by intros;ring) spin37 _ a b le_rfl hnz
  have h : z^2+22*(x^2+x*y+y^2)=M := by rw [heq,he]
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 h hn
  rcases planes7_7 h hp with hd|hd|hd|hd|hd|hd|hd|hd
  · exact f0 hd
  · exact f1 hd
  · exact f2 hd
  · exact f3 hd
  · exact f4 hd
  · exact f5 hd
  · obtain ⟨hx,hy⟩ := force7_37 h hn hq hqn hd
    exact hxy.elim (fun g => g hx) (fun g => g hy)
  · obtain ⟨hy,hx⟩ := force7_37 (x:=y) (y:=x) (z:=z) (by linear_combination h)
      hn hq hqn (by obtain ⟨k,hk⟩ := hd;exact ⟨-2*k+y,by linear_combination -2*hk⟩)
    exact hxy.elim (fun g => g hx) (fun g => g hy)

end TwoPrimes

/- Two consecutive neighbors give a recurrence perpendicular to the rotation axis. -/

namespace TwoPrimes

theorem traceZero {p t : ℤ} (hp : 1<p) (ht : IsCoprime p t)
    (S : ℤ → ℤ → ℤ → Prop) (L : ℤ → ℤ → ℤ → ℤ)
    (step : ∀ x y z, S x y z →
      ∃ a b c d e f, S a b c ∧ S d e f ∧ t*L x y z=p*(L a b c+L d e f)) :
    ∀ x y z, S x y z → L x y z=0 := by
  have hd : ∀ k : ℕ, ∀ x y z, S x y z → p^k ∣ L x y z := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro x y z h
      obtain ⟨a,b,c,d,e,f,h₁,h₂,h₃⟩ := step x y z h
      apply ht.pow_left.dvd_of_dvd_mul_left
      rw [h₃,pow_succ']
      exact mul_dvd_mul_left _ (dvd_add (ih a b c h₁) (ih d e f h₂))
  intro x y z h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd (L x y z).natAbs x y z h)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)

theorem pushPoint {q : ℕ} [Fact q.Prime] {M p : ℤ} (hp : (p:ZMod q)≠0)
    {P : ZMod q → ZMod q → ZMod q → Prop}
    (ok : ∀ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M →
      ∀ s : ZMod q, s≠0 → P (s*x) (s*y) (s*z))
    {s : ZMod q} (hs : s≠0) (A B C : ℤ) (ha : p ∣ A) (hb : p ∣ B) (hc : p ∣ C)
    (h : C^2+22*(A^2+A*B+B^2)=p^2*M) :
    P (s*A) (s*B) (s*C) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  have he : c^2+22*(a^2+a*b+b^2)=M := by
    have hp' : p≠0 := by intro e;rw [e,Int.cast_zero] at hp;contradiction
    apply mul_left_cancel₀ (pow_ne_zero 2 hp')
    linear_combination h
  simp only [Int.cast_mul,←mul_assoc]
  exact ok a b c he _ (mul_ne_zero hs hp)

end TwoPrimes

/- Two distinct self planes at 31. -/

namespace TwoPrimes

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 7000 in
theorem planes31_31 {x y z M : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hs : ∃ v : ZMod 31, v^2= -3*M) :
    31 ∣ x-7*y-6*z ∨ 31 ∣ x+8*y-6*z ∨ 31 ∣ x-9*y-8*z ∨
    31 ∣ x+10*y-8*z ∨ 31 ∣ x+4*y+7*z ∨ 31 ∣ x-3*y+7*z ∨
    31 ∣ x-3*y-7*z ∨ 31 ∣ x+4*y-7*z ∨ 31 ∣ x+10*y+8*z ∨
    31 ∣ x-9*y+8*z ∨ 31 ∣ x+8*y+6*z ∨ 31 ∣ x-7*y+6*z ∨
    31 ∣ x-8*y-12*z ∨ 31 ∣ x+9*y-12*z ∨ 31 ∣ x-4*y-14*z ∨
    31 ∣ x+5*y-14*z ∨ 31 ∣ x+7*y+9*z ∨ 31 ∣ x-6*y+9*z ∨
    31 ∣ x-6*y-9*z ∨ 31 ∣ x+7*y-9*z ∨ 31 ∣ x+5*y+14*z ∨
    31 ∣ x-4*y+14*z ∨ 31 ∣ x+9*y+12*z ∨ 31 ∣ x-8*y+12*z ∨
    31 ∣ x+6*y ∨ 31 ∣ x-5*y ∨ 31 ∣ x+2*y+11*z ∨
    31 ∣ x-y+11*z ∨ 31 ∣ x-15*y-10*z ∨ 31 ∣ x-y-11*z ∨
    31 ∣ x+2*y-11*z ∨ 31 ∣ x-15*y+10*z := by
  have table : ∀ (i : Bool) (y z : ZMod 31),
      let x : ZMod 31 := if i then 1 else 0
      let h := -3*(z^2+22*(x^2+x*y+y^2))
      h^16=h →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      x+6*y=0 ∨ x-5*y=0 ∨ x+2*y+11*z=0 ∨ x-y+11*z=0 ∨
      x-15*y-10*z=0 ∨ x-y-11*z=0 ∨ x+2*y-11*z=0 ∨ x-15*y+10*z=0 := by decide +kernel
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨s,i,hu,hi,h⟩ := chart (r:=16) (by decide) he hs
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31⟩ := hb
  rcases key h with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk
  · apply b0;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b1;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b2;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b3;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b4;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b5;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b6;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b7;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b8;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b9;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b10;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b11;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b12;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b13;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b14;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b15;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b16;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b17;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b18;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b19;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b20;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b21;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b22;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b23;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b24;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b25;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b26;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b27;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b28;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b29;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b30;apply unscale (q:=31) hu;push_cast;linear_combination hk
  · apply b31;apply unscale (q:=31) hu;push_cast;linear_combination hk

theorem choose31 {M : ℤ} (hp : ∃ v : ZMod 31, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧
      (31 ∣ a+6*b ∨ 31 ∣ a+2*b+11*c) := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  rcases planes31_31 he hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact (f6 h).elim
  · exact (f7 h).elim
  · exact (f8 h).elim
  · exact (f9 h).elim
  · exact (f10 h).elim
  · exact (f11 h).elim
  · exact (f12 h).elim
  · exact (f13 h).elim
  · exact (f14 h).elim
  · exact (f15 h).elim
  · exact (f16 h).elim
  · exact (f17 h).elim
  · exact (f18 h).elim
  · exact (f19 h).elim
  · exact (f20 h).elim
  · exact (f21 h).elim
  · exact (f22 h).elim
  · exact (f23 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,z,by linear_combination he,by omega⟩
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,z,by linear_combination he,by omega⟩
  · exact ⟨y,x,z,by linear_combination he,by omega⟩
  · exact ⟨-x-y,x,-z,by linear_combination he,by omega⟩
  · exact ⟨x,y,-z,by linear_combination he,by omega⟩
  · exact ⟨y,x,-z,by linear_combination he,by omega⟩

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem second31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 31 ∣ M) (h : 31 ∣ x+2*y+11*z) :
    31 ∣ x+6*y ∨ 31 ∣ x-5*y ∨ 31 ∣ x-y+11*z ∨
    31 ∣ x-15*y-10*z ∨ 31 ∣ x-y-11*z ∨ 31 ∣ x+2*y-11*z ∨
    31 ∣ x-15*y+10*z := by
  have table : ∀ x y z : ZMod 31, x+2*y+11*z=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      x+6*y=0 ∨ x-5*y=0 ∨ x-y+11*z=0 ∨ x-15*y-10*z=0 ∨
      x-y-11*z=0 ∨ x+2*y-11*z=0 ∨ x-15*y+10*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 31 ∣ t ↔ (t:ZMod 31)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact f12 hc
  · exact f13 hc
  · exact f14 hc
  · exact f15 hc
  · exact f16 hc
  · exact f17 hc
  · exact f18 hc
  · exact f19 hc
  · exact f20 hc
  · exact f21 hc
  · exact f22 hc
  · exact f23 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

end TwoPrimes

/- The surviving pair of planes at 17 when 37 splits. -/

namespace TwoPrimes

set_option maxHeartbeats 2000000 in
theorem safe37 {M : ℤ} (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (a b c : ℤ) (he : c^2+22*(a^2+a*b+b^2)=M)
    (s : ZMod 37) (hs : s≠0) :
    let x := s*a
    let y := s*b
    let z := s*c
    x+10*y+8*z≠0 ∧ x-9*y+8*z≠0 ∧ x-11*y-14*z≠0 ∧ x+12*y-14*z≠0 ∧
    x+4*y-5*z≠0 ∧ x-3*y-5*z≠0 ∧ x-3*y+5*z≠0 ∧ x+4*y+5*z≠0 ∧
    x+12*y+14*z≠0 ∧ x-11*y+14*z≠0 ∧ x-9*y-8*z≠0 ∧ x+10*y-8*z≠0 ∧
    x-13*y-6*z≠0 ∧ x+14*y-6*z≠0 ∧ x+17*y+9*z≠0 ∧ x-16*y+9*z≠0 ∧
    x+8*y-11*z≠0 ∧ x-7*y-11*z≠0 ∧ x-7*y+11*z≠0 ∧ x+8*y+11*z≠0 ∧
    x-16*y-9*z≠0 ∧ x+17*y-9*z≠0 ∧ x+14*y+6*z≠0 ∧ x-13*y+6*z≠0 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden37 he hn
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro heq;apply f0;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f1;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f2;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f3;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f4;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f5;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f6;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f7;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f8;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f9;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f10;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f11;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f12;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f13;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f14;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f15;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f16;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f17;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f18;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f19;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f20;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f21;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f22;apply unscale (q:=37) hs;push_cast;linear_combination heq
  · intro heq;apply f23;apply unscale (q:=37) hs;push_cast;linear_combination heq

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 5000 in
theorem restrict17_37 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 17 ∣ M) (hq : ∃ v : ZMod 37, v^2= -3*M) (hm : ¬ 37 ∣ M)
    (h : 17 ∣ y+6*z) :
    (17 ∣ x+6*z ∧ 37 ∣ -x+y ∧ 37 ∣ 3*x+z) ∨
    (17 ∣ x+y-6*z ∧ 37 ∣ -18*x+y ∧ 37 ∣ 17*x+z) := by
  let P (x y z : ZMod 37) : Prop :=
      x+10*y+8*z≠0 ∧ x-9*y+8*z≠0 ∧ x-11*y-14*z≠0 ∧ x+12*y-14*z≠0 ∧
      x+4*y-5*z≠0 ∧ x-3*y-5*z≠0 ∧ x-3*y+5*z≠0 ∧ x+4*y+5*z≠0 ∧
      x+12*y+14*z≠0 ∧ x-11*y+14*z≠0 ∧ x-9*y-8*z≠0 ∧ x+10*y-8*z≠0 ∧
      x-13*y-6*z≠0 ∧ x+14*y-6*z≠0 ∧ x+17*y+9*z≠0 ∧ x-16*y+9*z≠0 ∧
      x+8*y-11*z≠0 ∧ x-7*y-11*z≠0 ∧ x-7*y+11*z≠0 ∧ x+8*y+11*z≠0 ∧
      x-16*y-9*z≠0 ∧ x+17*y-9*z≠0 ∧ x+14*y+6*z≠0 ∧ x-13*y+6*z≠0
  have table : ∀ (i : Bool) (y z : ZMod 37),
      let x : ZMod 37 := if i then 1 else 0
      let d := -3*(z^2+22*(x^2+x*y+y^2))
      d^19=d → d≠0 → P x y z → P (17*x+6*y+2*z) (-17*x-11*y+2*z) (66*y+5*z) →
      (P (17*x+11*y+2*z) (-17*x-6*y+2*z) (-66*y+5*z) → False) ∧
      (P (6*x+17*y+2*z) (-11*x-17*y+2*z) (66*x+5*z) → -x+y=0 ∧ 3*x+z=0) ∧
      (P (6*x-11*y+2*z) (-11*x+6*y+2*z) (66*x+66*y+5*z) → False) ∧
      (P (11*x+17*y+2*z) (-6*x-17*y+2*z) (-66*x+5*z) → False) ∧
      (P (11*x-6*y+2*z) (-6*x+11*y+2*z) (-66*x-66*y+5*z) → -18*x+y=0 ∧ 17*x+z=0) := by
    unfold P
    decide +kernel
  have h3 : (3:ZMod 37)≠0 := by decide
  have hpq : ((17:ℤ):ZMod 37)≠0 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h₁⟩ := chart (r:=19) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=37) he hm hs).resolve_right h3
  have move0 (h₀ : 17 ∣ y+6*z) : P (17*(s*x)+6*(s*y)+2*(s*z)) (-17*(s*x)-11*(s*y)+2*(s*z)) (66*(s*y)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (17*x+6*y+2*z) (-17*x-11*y+2*z) (66*y+5*z)
      ⟨6*a+x-2*z,by linear_combination 6*ha⟩
      ⟨6*a-x-y-2*z,by linear_combination 6*ha⟩
      ⟨-2*a+4*y+z,by linear_combination -2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  have move1 (h₀ : 17 ∣ y-6*z) : P (17*(s*x)+11*(s*y)+2*(s*z)) (-17*(s*x)-6*(s*y)+2*(s*z)) (-66*(s*y)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (17*x+11*y+2*z) (-17*x-6*y+2*z) (-66*y+5*z)
      ⟨-6*a+x+y-2*z,by linear_combination -6*ha⟩
      ⟨-6*a-x-2*z,by linear_combination -6*ha⟩
      ⟨2*a-4*y+z,by linear_combination 2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  have move2 (h₀ : 17 ∣ x+6*z) : P (6*(s*x)+17*(s*y)+2*(s*z)) (-11*(s*x)-17*(s*y)+2*(s*z)) (66*(s*x)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (6*x+17*y+2*z) (-11*x-17*y+2*z) (66*x+5*z)
      ⟨6*a+y-2*z,by linear_combination 6*ha⟩
      ⟨6*a-x-y-2*z,by linear_combination 6*ha⟩
      ⟨-2*a+4*x+z,by linear_combination -2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  have move3 (h₀ : 17 ∣ x+y+6*z) : P (6*(s*x)-11*(s*y)+2*(s*z)) (-11*(s*x)+6*(s*y)+2*(s*z)) (66*(s*x)+66*(s*y)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (6*x-11*y+2*z) (-11*x+6*y+2*z) (66*x+66*y+5*z)
      ⟨6*a-y-2*z,by linear_combination 6*ha⟩
      ⟨6*a-x-2*z,by linear_combination 6*ha⟩
      ⟨-2*a+4*x+4*y+z,by linear_combination -2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  have move4 (h₀ : 17 ∣ x-6*z) : P (11*(s*x)+17*(s*y)+2*(s*z)) (-6*(s*x)-17*(s*y)+2*(s*z)) (-66*(s*x)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (11*x+17*y+2*z) (-6*x-17*y+2*z) (-66*x+5*z)
      ⟨-6*a+x+y-2*z,by linear_combination -6*ha⟩
      ⟨-6*a-y-2*z,by linear_combination -6*ha⟩
      ⟨2*a-4*x+z,by linear_combination 2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  have move5 (h₀ : 17 ∣ x+y-6*z) : P (11*(s*x)-6*(s*y)+2*(s*z)) (-6*(s*x)+11*(s*y)+2*(s*z)) (-66*(s*x)-66*(s*y)+5*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=17) (q:=37) hpq
      (safe37 hn) hs (11*x-6*y+2*z) (-6*x+11*y+2*z) (-66*x-66*y+5*z)
      ⟨-6*a+x-2*z,by linear_combination -6*ha⟩
      ⟨-6*a+y-2*z,by linear_combination -6*ha⟩
      ⟨2*a-4*x-4*y+z,by linear_combination 2*ha⟩
      (by linear_combination 289*he)
    convert key using 1 <;> push_cast <;> ring
  obtain ⟨d1,d2,d3,d4,d5⟩ := key h₁ hzero (safe37 hn x y z he s hs) (move0 h)
  rcases second17 he hn hpn h with h₂|h₂|h₂|h₂|h₂
  · exact (d1 (move1 h₂)).elim
  · obtain ⟨ha,hb⟩ := d2 (move2 h₂)
    left
    refine ⟨h₂,?_,?_⟩
    · apply unscale (q:=37) hs;push_cast;linear_combination ha
    · apply unscale (q:=37) hs;push_cast;linear_combination hb
  · exact (d3 (move3 h₂)).elim
  · exact (d4 (move4 h₂)).elim
  · obtain ⟨ha,hb⟩ := d5 (move5 h₂)
    right
    refine ⟨h₂,?_,?_⟩
    · apply unscale (q:=37) hs;push_cast;linear_combination ha
    · apply unscale (q:=37) hs;push_cast;linear_combination hb

end TwoPrimes

/- Two planes at 19 or 31 against 37. -/

namespace TwoPrimes

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 5000 in
theorem restrict19_37 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 19 ∣ M) (hq : ∃ v : ZMod 37, v^2= -3*M) (hm : ¬ 37 ∣ M)
    (h : 19 ∣ x+2*y+10*z) :
    (19 ∣ x-y-9*z ∧ 37 ∣ y ∧ 37 ∣ 2*x+z) ∨
    (19 ∣ x-9*y-5*z ∧ 37 ∣ x+y ∧ 37 ∣ -2*x+z) := by
  let P (x y z : ZMod 37) : Prop :=
      x+10*y+8*z≠0 ∧ x-9*y+8*z≠0 ∧ x-11*y-14*z≠0 ∧ x+12*y-14*z≠0 ∧
      x+4*y-5*z≠0 ∧ x-3*y-5*z≠0 ∧ x-3*y+5*z≠0 ∧ x+4*y+5*z≠0 ∧
      x+12*y+14*z≠0 ∧ x-11*y+14*z≠0 ∧ x-9*y-8*z≠0 ∧ x+10*y-8*z≠0 ∧
      x-13*y-6*z≠0 ∧ x+14*y-6*z≠0 ∧ x+17*y+9*z≠0 ∧ x-16*y+9*z≠0 ∧
      x+8*y-11*z≠0 ∧ x-7*y-11*z≠0 ∧ x-7*y+11*z≠0 ∧ x+8*y+11*z≠0 ∧
      x-16*y-9*z≠0 ∧ x+17*y-9*z≠0 ∧ x+14*y+6*z≠0 ∧ x-13*y+6*z≠0
  have table : ∀ (i : Bool) (y z : ZMod 37),
      let x : ZMod 37 := if i then 1 else 0
      let d := -3*(z^2+22*(x^2+x*y+y^2))
      d^19=d → d≠0 → P x y z → P (8*x-3*y+4*z) (-19*x) (44*x+88*y+3*z) →
      (P (21*x+16*y) (-5*x-21*y) (19*z) → False) ∧
      (P (21*x+5*y) (-5*x+16*y) (19*z) → False) ∧
      (P (8*x+11*y+4*z) (-19*x-19*y) (44*x-44*y+3*z) → y=0 ∧ 2*x+z=0) ∧
      (P (11*x+8*y+4*z) (-19*x-19*y) (-44*x+44*y+3*z) → False) ∧
      (P (11*x+3*y+4*z) (-19*x) (-44*x-88*y+3*z) → False) ∧
      (P (-3*x+8*y+4*z) (-19*y) (88*x+44*y+3*z) → False) ∧
      (P (3*x+11*y+4*z) (-19*y) (-88*x-44*y+3*z) → x+y=0 ∧ -2*x+z=0) := by
    unfold P
    decide +kernel
  have h3 : (3:ZMod 37)≠0 := by decide
  have hpq : ((19:ℤ):ZMod 37)≠0 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h₁⟩ := chart (r:=19) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=37) he hm hs).resolve_right h3
  have move0 (h₀ : 19 ∣ x+2*y+10*z) : P (8*(s*x)-3*(s*y)+4*(s*z)) (-19*(s*x)) (44*(s*x)+88*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (8*x-3*y+4*z) (-19*x) (44*x+88*y+3*z)
      ⟨8*a-y-4*z,by linear_combination 8*ha⟩
      ⟨-x,by ring⟩
      ⟨6*a+2*x+4*y-3*z,by linear_combination 6*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move1 (h₀ : 19 ∣ x+8*y) : P (21*(s*x)+16*(s*y)) (-5*(s*x)-21*(s*y)) (19*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (21*x+16*y) (-5*x-21*y) (19*z)
      ⟨2*a+x,by linear_combination 2*ha⟩
      ⟨-5*a+y,by linear_combination -5*ha⟩
      ⟨z,by ring⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move2 (h₀ : 19 ∣ x-7*y) : P (21*(s*x)+5*(s*y)) (-5*(s*x)+16*(s*y)) (19*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (21*x+5*y) (-5*x+16*y) (19*z)
      ⟨2*a+x+y,by linear_combination 2*ha⟩
      ⟨-5*a-y,by linear_combination -5*ha⟩
      ⟨z,by ring⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move3 (h₀ : 19 ∣ x-y-9*z) : P (8*(s*x)+11*(s*y)+4*(s*z)) (-19*(s*x)-19*(s*y)) (44*(s*x)-44*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (8*x+11*y+4*z) (-19*x-19*y) (44*x-44*y+3*z)
      ⟨8*a+y+4*z,by linear_combination 8*ha⟩
      ⟨-x-y,by ring⟩
      ⟨6*a+2*x-2*y+3*z,by linear_combination 6*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move4 (h₀ : 19 ∣ x-y+9*z) : P (11*(s*x)+8*(s*y)+4*(s*z)) (-19*(s*x)-19*(s*y)) (-44*(s*x)+44*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (11*x+8*y+4*z) (-19*x-19*y) (-44*x+44*y+3*z)
      ⟨-8*a+x+4*z,by linear_combination -8*ha⟩
      ⟨-x-y,by ring⟩
      ⟨-6*a-2*x+2*y+3*z,by linear_combination -6*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move5 (h₀ : 19 ∣ x+2*y+9*z) : P (11*(s*x)+3*(s*y)+4*(s*z)) (-19*(s*x)) (-44*(s*x)-88*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (11*x+3*y+4*z) (-19*x) (-44*x-88*y+3*z)
      ⟨-8*a+x+y+4*z,by linear_combination -8*ha⟩
      ⟨-x,by ring⟩
      ⟨-6*a-2*x-4*y+3*z,by linear_combination -6*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move6 (h₀ : 19 ∣ x-9*y+5*z) : P (-3*(s*x)+8*(s*y)+4*(s*z)) (-19*(s*y)) (88*(s*x)+44*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (-3*x+8*y+4*z) (-19*y) (88*x+44*y+3*z)
      ⟨-3*a-y+z,by linear_combination -3*ha⟩
      ⟨-y,by ring⟩
      ⟨-7*a+5*x-y+2*z,by linear_combination -7*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  have move7 (h₀ : 19 ∣ x-9*y-5*z) : P (3*(s*x)+11*(s*y)+4*(s*z)) (-19*(s*y)) (-88*(s*x)-44*(s*y)+3*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=19) (q:=37) hpq
      (safe37 hn) hs (3*x+11*y+4*z) (-19*y) (-88*x-44*y+3*z)
      ⟨3*a+2*y+z,by linear_combination 3*ha⟩
      ⟨-y,by ring⟩
      ⟨7*a-5*x+y+2*z,by linear_combination 7*ha⟩
      (by linear_combination 361*he)
    convert key using 1 <;> push_cast <;> ring
  obtain ⟨d1,d2,d3,d4,d5,d6,d7⟩ := key h₁ hzero (safe37 hn x y z he s hs) (move0 h)
  rcases second19 he hn hpn h with h₂|h₂|h₂|h₂|h₂|h₂|h₂
  · exact (d1 (move1 h₂)).elim
  · exact (d2 (move2 h₂)).elim
  · obtain ⟨ha,hb⟩ := d3 (move3 h₂)
    left
    refine ⟨h₂,?_,?_⟩
    · apply unscale (q:=37) hs;linear_combination ha
    · apply unscale (q:=37) hs;push_cast;linear_combination hb
  · exact (d4 (move4 h₂)).elim
  · exact (d5 (move5 h₂)).elim
  · exact (d6 (move6 h₂)).elim
  · obtain ⟨ha,hb⟩ := d7 (move7 h₂)
    right
    refine ⟨h₂,?_,?_⟩
    · apply unscale (q:=37) hs;push_cast;linear_combination ha
    · apply unscale (q:=37) hs;push_cast;linear_combination hb

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 5000 in
theorem restrict31_37 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hpn : ¬ 31 ∣ M) (hq : ∃ v : ZMod 37, v^2= -3*M) (hm : ¬ 37 ∣ M)
    (h : 31 ∣ x+2*y+11*z) :
    False := by
  let P (x y z : ZMod 37) : Prop :=
      x+10*y+8*z≠0 ∧ x-9*y+8*z≠0 ∧ x-11*y-14*z≠0 ∧ x+12*y-14*z≠0 ∧
      x+4*y-5*z≠0 ∧ x-3*y-5*z≠0 ∧ x-3*y+5*z≠0 ∧ x+4*y+5*z≠0 ∧
      x+12*y+14*z≠0 ∧ x-11*y+14*z≠0 ∧ x-9*y-8*z≠0 ∧ x+10*y-8*z≠0 ∧
      x-13*y-6*z≠0 ∧ x+14*y-6*z≠0 ∧ x+17*y+9*z≠0 ∧ x-16*y+9*z≠0 ∧
      x+8*y-11*z≠0 ∧ x-7*y-11*z≠0 ∧ x-7*y+11*z≠0 ∧ x+8*y+11*z≠0 ∧
      x-16*y-9*z≠0 ∧ x+17*y-9*z≠0 ∧ x+14*y+6*z≠0 ∧ x-13*y+6*z≠0
  have table : ∀ (i : Bool) (y z : ZMod 37),
      let x : ZMod 37 := if i then 1 else 0
      let d := -3*(z^2+22*(x^2+x*y+y^2))
      d^19=d → d≠0 → P x y z → P (9*x-13*y+6*z) (-31*x) (66*x+132*y+13*z) →
      (P (35*x+24*y) (-11*x-35*y) (31*z) → False) ∧
      (P (35*x+11*y) (-11*x+24*y) (31*z) → False) ∧
      (P (9*x+22*y+6*z) (-31*x-31*y) (66*x-66*y+13*z) → False) ∧
      (P (-13*x+9*y+6*z) (-31*y) (132*x+66*y+13*z) → False) ∧
      (P (22*x+9*y+6*z) (-31*x-31*y) (-66*x+66*y+13*z) → False) ∧
      (P (22*x+13*y+6*z) (-31*x) (-66*x-132*y+13*z) → False) ∧
      (P (13*x+22*y+6*z) (-31*y) (-132*x-66*y+13*z) → False) := by
    unfold P
    decide +kernel
  have h3 : (3:ZMod 37)≠0 := by decide
  have hpq : ((31:ℤ):ZMod 37)≠0 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨s,i,hs,hi,h₁⟩ := chart (r:=19) (by decide) he hq
  have key := table i (s*y) (s*z)
  dsimp only at key
  rw [hi] at key
  have hzero := (nonzero (q:=37) he hm hs).resolve_right h3
  have move0 (h₀ : 31 ∣ x+2*y+11*z) : P (9*(s*x)-13*(s*y)+6*(s*z)) (-31*(s*x)) (66*(s*x)+132*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (9*x-13*y+6*z) (-31*x) (66*x+132*y+13*z)
      ⟨9*a-y-3*z,by linear_combination 9*ha⟩
      ⟨-x,by ring⟩
      ⟨4*a+2*x+4*y-z,by linear_combination 4*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move1 (h₀ : 31 ∣ x+6*y) : P (35*(s*x)+24*(s*y)) (-11*(s*x)-35*(s*y)) (31*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (35*x+24*y) (-11*x-35*y) (31*z)
      ⟨4*a+x,by linear_combination 4*ha⟩
      ⟨-11*a+y,by linear_combination -11*ha⟩
      ⟨z,by ring⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move2 (h₀ : 31 ∣ x-5*y) : P (35*(s*x)+11*(s*y)) (-11*(s*x)+24*(s*y)) (31*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (35*x+11*y) (-11*x+24*y) (31*z)
      ⟨4*a+x+y,by linear_combination 4*ha⟩
      ⟨-11*a-y,by linear_combination -11*ha⟩
      ⟨z,by ring⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move3 (h₀ : 31 ∣ x-y+11*z) : P (9*(s*x)+22*(s*y)+6*(s*z)) (-31*(s*x)-31*(s*y)) (66*(s*x)-66*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (9*x+22*y+6*z) (-31*x-31*y) (66*x-66*y+13*z)
      ⟨9*a+y-3*z,by linear_combination 9*ha⟩
      ⟨-x-y,by ring⟩
      ⟨4*a+2*x-2*y-z,by linear_combination 4*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move4 (h₀ : 31 ∣ x-15*y-10*z) : P (-13*(s*x)+9*(s*y)+6*(s*z)) (-31*(s*y)) (132*(s*x)+66*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (-13*x+9*y+6*z) (-31*y) (132*x+66*y+13*z)
      ⟨-13*a-6*y-4*z,by linear_combination -13*ha⟩
      ⟨-y,by ring⟩
      ⟨8*a+4*x+6*y+3*z,by linear_combination 8*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move5 (h₀ : 31 ∣ x-y-11*z) : P (22*(s*x)+9*(s*y)+6*(s*z)) (-31*(s*x)-31*(s*y)) (-66*(s*x)+66*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (22*x+9*y+6*z) (-31*x-31*y) (-66*x+66*y+13*z)
      ⟨-9*a+x-3*z,by linear_combination -9*ha⟩
      ⟨-x-y,by ring⟩
      ⟨-4*a-2*x+2*y-z,by linear_combination -4*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move6 (h₀ : 31 ∣ x+2*y-11*z) : P (22*(s*x)+13*(s*y)+6*(s*z)) (-31*(s*x)) (-66*(s*x)-132*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (22*x+13*y+6*z) (-31*x) (-66*x-132*y+13*z)
      ⟨-9*a+x+y-3*z,by linear_combination -9*ha⟩
      ⟨-x,by ring⟩
      ⟨-4*a-2*x-4*y-z,by linear_combination -4*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  have move7 (h₀ : 31 ∣ x-15*y+10*z) : P (13*(s*x)+22*(s*y)+6*(s*z)) (-31*(s*y)) (-132*(s*x)-66*(s*y)+13*(s*z)) := by
    obtain ⟨a,ha⟩ := h₀
    have key := pushPoint (P:=P) (p:=31) (q:=37) hpq
      (safe37 hn) hs (13*x+22*y+6*z) (-31*y) (-132*x-66*y+13*z)
      ⟨13*a+7*y-4*z,by linear_combination 13*ha⟩
      ⟨-y,by ring⟩
      ⟨-8*a-4*x-6*y+3*z,by linear_combination -8*ha⟩
      (by linear_combination 961*he)
    convert key using 1 <;> push_cast <;> ring
  obtain ⟨d1,d2,d3,d4,d5,d6,d7⟩ := key h₁ hzero (safe37 hn x y z he s hs) (move0 h)
  rcases second31 he hn hpn h with h₂|h₂|h₂|h₂|h₂|h₂|h₂
  · exact (d1 (move1 h₂)).elim
  · exact (d2 (move2 h₂)).elim
  · exact (d3 (move3 h₂)).elim
  · exact (d4 (move4 h₂)).elim
  · exact (d5 (move5 h₂)).elim
  · exact (d6 (move6 h₂)).elim
  · exact (d7 (move7 h₂)).elim

end TwoPrimes

/- The other binary line at 31. -/

namespace TwoPrimes

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 4000 in
theorem secondFlat31 {M x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    (hm : ¬ 31 ∣ M) (h : 31 ∣ x+6*y) :
    31 ∣ x-5*y ∨ 31 ∣ x+2*y+11*z ∨ 31 ∣ x-y+11*z ∨
    31 ∣ x-15*y-10*z ∨ 31 ∣ x-y-11*z ∨ 31 ∣ x+2*y-11*z ∨
    31 ∣ x-15*y+10*z := by
  have table : ∀ x y z : ZMod 31, x+6*y=0 → z^2+22*(x^2+x*y+y^2)≠0 →
      x-7*y-6*z=0 ∨ x+8*y-6*z=0 ∨ x-9*y-8*z=0 ∨ x+10*y-8*z=0 ∨
      x+4*y+7*z=0 ∨ x-3*y+7*z=0 ∨ x-3*y-7*z=0 ∨ x+4*y-7*z=0 ∨
      x+10*y+8*z=0 ∨ x-9*y+8*z=0 ∨ x+8*y+6*z=0 ∨ x-7*y+6*z=0 ∨
      x-8*y-12*z=0 ∨ x+9*y-12*z=0 ∨ x-4*y-14*z=0 ∨ x+5*y-14*z=0 ∨
      x+7*y+9*z=0 ∨ x-6*y+9*z=0 ∨ x-6*y-9*z=0 ∨ x+7*y-9*z=0 ∨
      x+5*y+14*z=0 ∨ x-4*y+14*z=0 ∨ x+9*y+12*z=0 ∨ x-8*y+12*z=0 ∨
      x-5*y=0 ∨ x+2*y+11*z=0 ∨ x-y+11*z=0 ∨ x-15*y-10*z=0 ∨
      x-y-11*z=0 ∨ x+2*y-11*z=0 ∨ x-15*y+10*z=0 := by decide +kernel
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23⟩ := forbidden31 he hn
  by_contra hb
  push Not at hb
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hb
  rw [←he] at hm
  have cast (t : ℤ) : 31 ∣ t ↔ (t:ZMod 31)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).symm
  simp only [cast] at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 b0 b1 b2 b3 b4 b5 b6
  push_cast at hm h f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 b0 b1 b2 b3 b4 b5 b6
  rcases table x y z h hm with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact f0 hc
  · exact f1 hc
  · exact f2 hc
  · exact f3 hc
  · exact f4 hc
  · exact f5 hc
  · exact f6 hc
  · exact f7 hc
  · exact f8 hc
  · exact f9 hc
  · exact f10 hc
  · exact f11 hc
  · exact f12 hc
  · exact f13 hc
  · exact f14 hc
  · exact f15 hc
  · exact f16 hc
  · exact f17 hc
  · exact f18 hc
  · exact f19 hc
  · exact f20 hc
  · exact f21 hc
  · exact f22 hc
  · exact f23 hc
  · exact b0 hc
  · exact b1 hc
  · exact b2 hc
  · exact b3 hc
  · exact b4 hc
  · exact b5 hc
  · exact b6 hc

end TwoPrimes

/- At 17 the surviving axis has norm 75. -/

namespace TwoPrimes

set_option maxHeartbeats 2000000 in
theorem exclude17_37 {M : ℤ} (hm : M%24=1)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) (hpn : ¬ 17 ∣ M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (x₀ y₀ z₀ : ℤ) (he₀ : z₀^2+22*(x₀^2+x₀*y₀+y₀^2)=M)
    (hp₀ : 17 ∣ y₀+6*z₀) : False := by
  let S (x y z : ℤ) : Prop := z^2+22*(x^2+x*y+y^2)=M ∧
    17 ∣ y+6*z ∧ 37 ∣ -x+y ∧ 37 ∣ 3*x+z
  have seed : ∃ x y z, S x y z := by
    let x := x₀
    let y := y₀
    let z := z₀
    rcases restrict17_37 he₀ hn hpn hq hqn hp₀ with ⟨-,ha,hb⟩|⟨-,ha,hb⟩
    · exact ⟨x,y,z,he₀,hp₀,ha,hb⟩
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨k,hk⟩ := hp₀
    refine ⟨-x-y,y,z,?_,?_,?_,?_⟩
    · dsimp only [x,y,z];linear_combination he₀
    · exact ⟨k,by linear_combination hk⟩
    · exact ⟨2*i+x,by linear_combination 2*hi⟩
    · exact ⟨-3*i+j-2*x,by linear_combination -3*hi+hj⟩
  have flip (x y z : ℤ) (h : S x y z) : S (y) (x) (z) := by
    obtain ⟨he,hc,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    rcases restrict17_37 he hn hpn hq hqn hc with ⟨⟨k,hk⟩,-,-⟩|⟨-,⟨a,ha⟩,⟨b,hb⟩⟩
    · exact ⟨by linear_combination he,⟨k,by linear_combination hk⟩,
      ⟨-i,by linear_combination -hi⟩,
      ⟨3*i+j,by linear_combination 3*hi+hj⟩⟩
    exact (avoids he hqn
      ⟨-13*i+13*a+6*x,by linear_combination -13*hi+13*ha⟩
      ⟨-12*i+13*a+6*x,by linear_combination -12*hi+13*ha⟩
      ⟨2*i+j-2*a-x,by linear_combination 2*hi+hj-2*ha⟩).elim
  have move (x y z : ℤ) (h : S x y z) :
      ∃ a b c : ℤ, S a b c ∧ 17*x+6*y+2*z=17*a ∧ 5*y-4*z=17*b ∧ -66*y-5*z=17*c := by
    obtain ⟨he,⟨k,hk⟩,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    obtain ⟨a,ha⟩ : (17:ℤ) ∣ 17*x+6*y+2*z := ⟨6*k+x-2*z,by linear_combination 6*hk⟩
    obtain ⟨b,hb⟩ : (17:ℤ) ∣ 5*y-4*z := ⟨5*k-2*z,by linear_combination 5*hk⟩
    obtain ⟨c,hc⟩ : (17:ℤ) ∣ -66*y-5*z := ⟨2*k-4*y-z,by linear_combination 2*hk⟩
    refine ⟨a,b,c,⟨?_,?_,?_,?_⟩,ha,hb,hc⟩
    · apply mul_left_cancel₀ (by decide : (17:ℤ)^2≠0)
      rw [show (17:ℤ)^2*(c^2+22*(a^2+a*b+b^2))=(17*c)^2+
        22*((17*a)^2+(17*a)*(17*b)+(17*b)^2) by ring,←ha,←hb,←hc]
      linear_combination 289*he
    · rw [show b+6*c=-23*y-2*z by
        apply mul_left_cancel₀ (by decide : (17:ℤ)≠0)
        linear_combination -(hb+6*hc)]
      exact ⟨-6*k-y+2*z,by linear_combination -6*hk⟩
    · have h' : (37:ℤ) ∣ -17*x-y-6*z :=
        ⟨-i-6*j,by linear_combination -hi-6*hj⟩
      rw [show -17*x-y-6*z=17*(-a+b) by linear_combination -ha+hb] at h'
      exact ((show Prime (37:ℤ) by norm_num).dvd_or_dvd h').resolve_left (by norm_num)
    · have h' : (37:ℤ) ∣ 51*x-48*y+z :=
        ⟨-11*i+j+x-y,by linear_combination -11*hi+hj⟩
      rw [show 51*x-48*y+z=17*(3*a+c) by linear_combination 3*ha+hc] at h'
      exact ((show Prime (37:ℤ) by norm_num).dvd_or_dvd h').resolve_left (by norm_num)
  obtain ⟨x,y,z,h⟩ := seed
  have h1 : -x+y=0 := by
    refine traceZero (p:=17) (t:=-16) (by decide) (Int.isCoprime_iff_nat_coprime.mpr (by decide))
      S (fun x y z => -x+y) ?_ x y z h
    intro x y z hx
    obtain ⟨a,b,c,hA,ha,hb,hc⟩ := move x y z hx
    obtain ⟨d,e,f,hB,hd,he,hf⟩ := move (y) (x) (z) (flip x y z hx)
    refine ⟨b,a,c,d,e,f,flip a b c hA,hB,?_⟩
    linear_combination (ha-hb)+(-hd+he)
  have h2 : 3*x+z=0 := by
    refine traceZero (p:=17) (t:=-16) (by decide) (Int.isCoprime_iff_nat_coprime.mpr (by decide))
      S (fun x y z => 3*x+z) ?_ x y z h
    intro x y z hx
    obtain ⟨a,b,c,hA,ha,hb,hc⟩ := move x y z hx
    obtain ⟨d,e,f,hB,hd,he,hf⟩ := move (y) (x) (z) (flip x y z hx)
    refine ⟨b,a,c,d,e,f,flip a b c hA,hB,?_⟩
    linear_combination (3*hb+hc)+(3*hd+hf)
  have h₀ : 75*x^2=M := by
    have hh := h.1
    rw [show y=x by omega,show z= -3*x by omega] at hh
    linear_combination hh
  omega

theorem distinct17_37 {M : ℤ} (hm : M%24=1)
    (hp : ∃ v : ZMod 17, v^2= -3*M) (hpn : ¬ 17 ∣ M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose17 hp hn he
  exact exclude17_37 hm hn hpn hq hqn x y z h hp

end TwoPrimes

/- At 19 the mixed axis has norm 26. The remaining planes at 19 and 31 are binary. -/

namespace TwoPrimes

set_option maxHeartbeats 2000000 in
theorem exclude19_37 {M : ℤ} (hm : M%24=1)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M) (hpn : ¬ 19 ∣ M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (x₀ y₀ z₀ : ℤ) (he₀ : z₀^2+22*(x₀^2+x₀*y₀+y₀^2)=M)
    (hp₀ : 19 ∣ x₀+2*y₀+10*z₀) : False := by
  let S (x y z : ℤ) : Prop := z^2+22*(x^2+x*y+y^2)=M ∧
    19 ∣ x+2*y+10*z ∧ 37 ∣ y ∧ 37 ∣ 2*x+z
  have seed : ∃ x y z, S x y z := by
    let x := x₀
    let y := y₀
    let z := z₀
    rcases restrict19_37 he₀ hn hpn hq hqn hp₀ with ⟨-,ha,hb⟩|⟨-,ha,hb⟩
    · exact ⟨x,y,z,he₀,hp₀,ha,hb⟩
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨k,hk⟩ := hp₀
    refine ⟨x,-x-y,-z,?_,?_,?_,?_⟩
    · dsimp only [x,y,z];linear_combination he₀
    · exact ⟨-k,by linear_combination -hk⟩
    · exact ⟨-i,by linear_combination -hi⟩
    · exact ⟨-j,by linear_combination -hj⟩
  have flip (x y z : ℤ) (h : S x y z) : S (-x-y) (y) (-z) := by
    obtain ⟨he,hc,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    rcases restrict19_37 he hn hpn hq hqn hc with ⟨⟨k,hk⟩,-,-⟩|⟨-,⟨a,ha⟩,⟨b,hb⟩⟩
    · exact ⟨by linear_combination he,⟨-k-z,by linear_combination -hk⟩,
      ⟨i,by linear_combination hi⟩,
      ⟨-2*i-j,by linear_combination -2*hi-hj⟩⟩
    exact (avoids he hqn
      ⟨-i+a,by linear_combination -hi+ha⟩
      ⟨i,by linear_combination hi⟩
      ⟨2*i+j-2*a,by linear_combination 2*hi+hj-2*ha⟩).elim
  have move (x y z : ℤ) (h : S x y z) :
      ∃ a b c : ℤ, S a b c ∧ -19*x=19*a ∧ 8*x-3*y+4*z=19*b ∧ 44*x+88*y+3*z=19*c := by
    obtain ⟨he,⟨k,hk⟩,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    obtain ⟨a,ha⟩ : (19:ℤ) ∣ -19*x := ⟨-x,by ring⟩
    obtain ⟨b,hb⟩ : (19:ℤ) ∣ 8*x-3*y+4*z := ⟨8*k-y-4*z,by linear_combination 8*hk⟩
    obtain ⟨c,hc⟩ : (19:ℤ) ∣ 44*x+88*y+3*z := ⟨6*k+2*x+4*y-3*z,by linear_combination 6*hk⟩
    refine ⟨a,b,c,⟨?_,?_,?_,?_⟩,ha,hb,hc⟩
    · apply mul_left_cancel₀ (by decide : (19:ℤ)^2≠0)
      rw [show (19:ℤ)^2*(c^2+22*(a^2+a*b+b^2))=(19*c)^2+
        22*((19*a)^2+(19*a)*(19*b)+(19*b)^2) by ring,←ha,←hb,←hc]
      linear_combination 361*he
    · rw [show a+2*b+10*c=23*x+46*y+2*z by
        apply mul_left_cancel₀ (by decide : (19:ℤ)≠0)
        linear_combination -(ha+2*hb+10*hc)]
      exact ⟨4*k+x+2*y-2*z,by linear_combination 4*hk⟩
    · have h' : (37:ℤ) ∣ 8*x-3*y+4*z :=
        ⟨-3*i+4*j,by linear_combination -3*hi+4*hj⟩
      rw [show 8*x-3*y+4*z=19*(b) by linear_combination hb] at h'
      exact ((show Prime (37:ℤ) by norm_num).dvd_or_dvd h').resolve_left (by norm_num)
    · have h' : (37:ℤ) ∣ 6*x+88*y+3*z :=
        ⟨14*i+3*j+2*y,by linear_combination 14*hi+3*hj⟩
      rw [show 6*x+88*y+3*z=19*(2*a+c) by linear_combination 2*ha+hc] at h'
      exact ((show Prime (37:ℤ) by norm_num).dvd_or_dvd h').resolve_left (by norm_num)
  obtain ⟨x,y,z,h⟩ := seed
  have h1 : y=0 := by
    refine traceZero (p:=19) (t:=-14) (by decide) (Int.isCoprime_iff_nat_coprime.mpr (by decide))
      S (fun x y z => y) ?_ x y z h
    intro x y z hx
    obtain ⟨a,b,c,hA,ha,hb,hc⟩ := move x y z hx
    obtain ⟨d,e,f,hB,hd,he,hf⟩ := move (-x-y) (y) (-z) (flip x y z hx)
    refine ⟨-a-b,b,-c,d,e,f,flip a b c hA,hB,?_⟩
    linear_combination (hb)+(he)
  have h2 : 2*x+z=0 := by
    refine traceZero (p:=19) (t:=-14) (by decide) (Int.isCoprime_iff_nat_coprime.mpr (by decide))
      S (fun x y z => 2*x+z) ?_ x y z h
    intro x y z hx
    obtain ⟨a,b,c,hA,ha,hb,hc⟩ := move x y z hx
    obtain ⟨d,e,f,hB,hd,he,hf⟩ := move (-x-y) (y) (-z) (flip x y z hx)
    refine ⟨-a-b,b,-c,d,e,f,flip a b c hA,hB,?_⟩
    linear_combination (-2*ha-2*hb-hc)+(2*hd+hf)
  have h₀ : 26*x^2=M := by
    have hh := h.1
    rw [h1,show z= -2*x by omega] at hh
    linear_combination hh
  omega

theorem distinct19_37 {M : ℤ} (hm : M%24=1)
    (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 19, v^2= -3*M) (hpn : ¬ 19 ∣ M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose19 hp hn he
  have stop : ∀ u v w : ℤ, w^2+22*(u^2+u*v+v^2)=M → 19 ∣ u+2*v+10*w → False :=
    exclude19_37 hm hn hpn hq hqn
  rcases hp with hp|hp
  · refine noFlat (p:=19) (k:=8) (by decide) (by norm_num) (by norm_num)
      hexc spin19 ?_ h hp
    intro x y z he hd
    rcases secondFlat19 he hn hpn hd with h₂|h₂|h₂|h₂|h₂|h₂|h₂
    · obtain ⟨a,ha⟩ := hd
      obtain ⟨b,hb⟩ := h₂
      exact ⟨⟨3*a-2*b-2*y,by linear_combination 3*ha-2*hb⟩,
        ⟨-5*a+5*b+4*y,by linear_combination -5*ha+5*hb⟩⟩
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (-x-y) (x) (z) (by linear_combination he)
        ⟨s+z,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (x) (y) (z) (by linear_combination he)
        ⟨s+z,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (-x-y) (x) (-z) (by linear_combination he)
        ⟨s-z,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (x) (y) (-z) (by linear_combination he)
        ⟨s-z,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (y) (x) (z) (by linear_combination he)
        ⟨2*s+y,by linear_combination 2*hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (y) (x) (-z) (by linear_combination he)
        ⟨2*s+y,by linear_combination 2*hs⟩).elim
  exact stop x y z h hp

theorem distinct31_37 {M : ℤ}
    (hexc : ¬∃ t : ℤ, t^2=M)
    (hp : ∃ v : ZMod 31, v^2= -3*M) (hpn : ¬ 31 ∣ M)
    (hq : ∃ v : ZMod 37, v^2= -3*M) (hqn : ¬ 37 ∣ M)
    (hs : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=M) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=M := by
  by_contra hn
  obtain ⟨a,b,c,he⟩ := hs
  obtain ⟨x,y,z,h,hp⟩ := choose31 hp hn he
  have stop : ∀ u v w : ℤ, w^2+22*(u^2+u*v+v^2)=M → 31 ∣ u+2*v+11*w → False :=
    (fun _ _ _ he' ht => restrict31_37 he' hn hpn hq hqn ht)
  rcases hp with hp|hp
  · refine noFlat (p:=31) (k:=6) (by decide) (by norm_num) (by norm_num)
      hexc spin31 ?_ h hp
    intro x y z he hd
    rcases secondFlat31 he hn hpn hd with h₂|h₂|h₂|h₂|h₂|h₂|h₂
    · obtain ⟨a,ha⟩ := hd
      obtain ⟨b,hb⟩ := h₂
      exact ⟨⟨-8*a+9*b+3*y,by linear_combination -8*ha+9*hb⟩,
        ⟨-14*a+14*b+5*y,by linear_combination -14*ha+14*hb⟩⟩
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (x) (y) (z) (by linear_combination he)
        ⟨s,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (-x-y) (x) (z) (by linear_combination he)
        ⟨s,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (y) (x) (z) (by linear_combination he)
        ⟨2*s+y+z,by linear_combination 2*hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (-x-y) (x) (-z) (by linear_combination he)
        ⟨s,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (x) (y) (-z) (by linear_combination he)
        ⟨s,by linear_combination hs⟩).elim
    · obtain ⟨s,hs⟩ := h₂
      exact (stop (y) (x) (-z) (by linear_combination he)
        ⟨2*s+y-z,by linear_combination 2*hs⟩).elim
  exact stop x y z h hp

end TwoPrimes

/- Remaining one-variable sieves. -/

open TwoPrimes

theorem chooseSeven' {M : ℤ} (hs : ∃ v : ZMod 7, v^2= -3*M)
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=M)
    {x y z : ℤ} (he : z^2+22*(x^2+x*y+y^2)=M) :
    ∃ a b c : ℤ, c^2+22*(a^2+a*b+b^2)=M ∧ 7 ∣ a-2*b := by
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := forbidden7 he hn
  rcases planes7_7 he hs with h|h|h|h|h|h|h|h
  · exact (f0 h).elim
  · exact (f1 h).elim
  · exact (f2 h).elim
  · exact (f3 h).elim
  · exact (f4 h).elim
  · exact (f5 h).elim
  · exact ⟨x,y,z,by linear_combination he,by omega⟩
  · exact ⟨x,-x-y,z,by linear_combination he,by omega⟩

theorem companionSeven {k : ℕ}
    (hn : ¬∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=((7*(264*k+151):ℕ):ℤ))
    (h : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=((7*(264*k+151):ℕ):ℤ)) :
    ∃ a b c : ℤ, 7*c^2+22*(a^2+a*b+b^2)=264*(k:ℤ)+151 := by
  obtain ⟨x,y,z,he⟩ := h
  have h₀ : ∃ v : ZMod 7, v^2= -3*((7*(264*k+151):ℕ):ℤ) := by
    refine ⟨0,?_⟩
    push_cast
    rw [show (7:ZMod 7)=0 by decide]
    ring
  obtain ⟨a,b,c,hG,⟨t,ht⟩⟩ := chooseSeven' h₀ hn he
  push_cast at hG
  rw [show a=7*t+2*b by omega] at hG
  have hc : (7:ℤ) ∣ c^2 :=
    ⟨264*(k:ℤ)+151-22*(7*t^2+5*t*b+b^2),by linear_combination hG⟩
  obtain ⟨r,rfl⟩ := (show Prime (7:ℤ) by norm_num).dvd_of_dvd_pow hc
  refine ⟨t,2*t+b,r,?_⟩
  apply mul_left_cancel₀ (show (7:ℤ)≠0 by decide)
  linear_combination hG

theorem sifted {n : ℕ}
    (h : ∃ t : ℤ, ∃ r : ℕ, (r:ℤ)=12*(n:ℤ)+1+54*t-66*t^2 ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=264*(n:ℤ)+265 := by
  obtain ⟨t,r,hr,h⟩ := h
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_iff.mpr h
  rw [hab] at hr
  push_cast at hr
  exact ⟨(a:ℤ)+b,(a:ℤ)-b,22*t-9,by linear_combination 22*hr⟩

theorem nonSquare {M : ℕ} (hm : 1<M) (hs : Squarefree M) :
    ¬∃ t : ℤ, t^2=(M:ℤ) := by
  rintro ⟨t,h⟩
  have h₁ : t.natAbs^2=M := by
    rw [←Int.natAbs_pow,h]
    simp
  have hn : t.natAbs≠1 := by intro e;rw [e] at h₁;omega
  rw [←h₁] at hs
  have := (Nat.squarefree_pow_iff hn (by decide : 2≠0)).mp hs
  omega

/-- After removing the square factors and the easier split cases, 7 can
divide the level exactly once. Divide out 7 in the companion form. -/
def H1 : Prop :=
  ∀ k : ℕ, 142857143 ≤ k →
    let M := 7*(264*k+151)
    let root := fun p : ℕ => ∃ v : ZMod p, v^2= -3*(M:ℤ)
    let split := fun p : ℕ => root p ∧ ¬(p:ℤ) ∣ (M:ℤ)
    Squarefree M → (M%5=1 ∨ M%5=4) →
    ¬root 17 → ¬root 23 →
    ¬split 13 → ¬split 19 → ¬split 31 → ¬split 37 →
    (∃ a b c : ℤ, 7*c^2+22*(a^2+a*b+b^2)=264*(k:ℤ)+151) →
    ∃ t : ℤ, ∃ r : ℕ, (r:ℤ)=84*(k:ℤ)+37+54*t-66*t^2 ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

/-- Otherwise 7 is inert. At most one of the five auxiliary primes
17, 19, 23, 31 and 37 can split. There are extra conditions involving
13 and the primes dividing the level. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    let M := 264*n+265
    let root := fun p : ℕ => ∃ v : ZMod p, v^2= -3*(M:ℤ)
    let split := fun p : ℕ => root p ∧ ¬(p:ℤ) ∣ (M:ℤ)
    Squarefree M → (M%5=1 ∨ M%5=4) → (M%7=3 ∨ M%7=5 ∨ M%7=6) →
    ¬(root 17 ∧ root 23) → ¬(root 23 ∧ root 37) →
    ¬(split 13 ∧ split 31) →
    (∀ p ∈ ({17,19,23,31,37} : Finset ℕ), ∀ q ∈ ({17,19,23,31,37} : Finset ℕ),
      p<q → ¬(split p ∧ split q)) →
    (∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=(M:ℤ)) →
    ∃ t : ℤ, ∃ r : ℕ, (r:ℤ)=12*(n:ℤ)+1+54*t-66*t^2 ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

open ElevenThree

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_2_R2_H2_R1.H3 := by
  intro h₁ h₂ n
  left
  by_contra hn
  have leftOver := mt (diagonal n) hn
  push Not at leftOver
  obtain ⟨hb,hs,h50,h52,h53,h71,h72,h74⟩ := leftOver
  let M := 264*n+265
  have heq : (M:ℤ)=264*(n:ℤ)+265 := by unfold M;push_cast;rfl
  rw [←heq] at hn
  have hr : M%24=1 := by unfold M;omega
  have hj : M%11=1 := by unfold M;omega
  have h5 : M%5=1 ∨ M%5=4 := by
    clear * - M n h50 h52 h53
    have a : n%5=1 ∨ n%5=4 := by omega
    unfold M
    rw [Nat.add_mod,Nat.mul_mod]
    rcases a with h|h <;> rw [h] <;> decide
  have h11 : ¬11 ∣ (M:ℤ) := by omega
  have hm : (M:ℤ)%24=1 := by omega
  have hexc := nonSquare (M:=M) (by unfold M;omega) hs
  rcases allSeeds hr (Or.inl hj) with ⟨x,y,z,h,-⟩|⟨x,y,z,h,-⟩
  · exact hn ⟨x,y,z,h⟩
  have hg : ∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=(M:ℤ) := ⟨x,y,z,h⟩
  apply hn
  rw [heq]
  apply sifted
  by_cases h7 : M%7=0
  · obtain ⟨k,hk⟩ : ∃ k, n=7*k+3 := by
      clear * - n h7
      unfold M at h7
      rw [Nat.add_mod,Nat.mul_mod] at h7
      have h : ∀ j : Fin 7, (264%7*j.val+265%7)%7=0 → j.val=3 := by decide
      have h₃ := h ⟨n%7,by omega⟩ (by simpa only [Nat.mod_add_mod] using h7)
      dsimp only at h₃
      exact ⟨n/7,by omega⟩
    have hM : M=7*(264*k+151) := by unfold M;rw [hk];ring
    have h0 : ∃ v : ZMod 7, v^2= -3*(M:ℤ) := by
      refine ⟨0,?_⟩
      rw [hM]
      push_cast
      rw [show (7:ZMod 7)=0 by decide]
      ring
    have hh := h₁ k (by omega)
    dsimp only at hh
    rw [←hM] at hh
    have hG := companionSeven (k:=k) (by rwa [←hM]) (by rwa [←hM])
    obtain ⟨t,r,ht,he⟩ := hh hs h5
      (fun hp => hn (pair17_7 hp h0 hg)) (fun hp => hn (pair23_7 hp h0 hg))
      (fun hp => hn (distinct7_13 hexc h0 hp.1 hp.2 hg))
      (fun hp => hn (distinct7_19 hexc h0 hp.1 hp.2 hg))
      (fun hp => hn (distinct7_31 hexc h0 hp.1 hp.2 hg))
      (fun hp => hn (distinct7_37 hexc h0 hp.1 hp.2 hg)) hG
    refine ⟨t,r,?_,he⟩
    rw [hk];push_cast;linear_combination ht
  have h7' : M%7=3 ∨ M%7=5 ∨ M%7=6 := by unfold M at h7 ⊢;omega
  refine h₂ n hb hs h5 h7'
    (fun hp => hn (pair17_23 hp.1 hp.2 hg))
    (fun hp => hn (pair23_37 hp.1 hp.2 hg))
    (fun hp => hn (distinct13_31 h11 hexc hp.1.1 hp.1.2 hp.2.1 hp.2.2 hg)) ?_ hg
  intro p hp q hq hlt hpair
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
    try norm_num at hlt
  · exact hn (distinct17_19 hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (pair17_23 hpair.1.1 hpair.2.1 hg)
  · exact hn (distinct17_31 hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (distinct17_37 hm hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (distinct23_19 h11 hpair.2.1 hpair.2.2 hpair.1.1 hpair.1.2 hg)
  · exact hn (distinct19_31 h11 hexc hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (distinct19_37 hm hexc hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (distinct23_31 h11 hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)
  · exact hn (pair23_37 hpair.1.1 hpair.2.1 hg)
  · exact hn (distinct31_37 hexc hpair.1.1 hpair.1.2 hpair.2.1 hpair.2.2 hg)

end OMA.R_OeisA253187_conjecture_2_R2_H2_R1_H3_R1
