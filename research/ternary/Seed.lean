import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1

/-!
# The progression 264n + 265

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

/-- Six entries of an integral symmetric Gram matrix in traditional order. -/
def form (a b c d e f x y z : ℤ) :=
  a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

def dual (a b c d e f : ℤ) :=
  form (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (d*f-b*e) (d*e-c*f)

def Shape (A B a b c d e f : ℤ) : Prop :=
    (a=B ∧ b=A ∧ c=A ∧ d=0 ∧ e=0 ∧ f=0) ∨
    (a=1 ∧ b=22 ∧ c=22 ∧ (d=11 ∨ d= -11) ∧ e=0 ∧ f=0)

instance (A B a b c d e f : ℤ) : Decidable (Shape A B a b c d e f) := by
  unfold Shape
  infer_instance

def every (l r : ℤ) (fn : ℤ → Bool) : Bool :=
  (List.range (r-l+1).toNat).all fun i => fn (i+l)

def test (p : Prop) [Decidable p] (fn : Unit → Bool) : Bool :=
  if p then fn () else true

def squareMod (j k x : ℤ) : Bool :=
  (List.range j.toNat).any fun n => x%j == (k*(n:ℤ)^2)%j

def minor (A B t : ℤ) : Bool := decide (t%A=0) && squareMod B 1 t

/-- For a reduced form write T = ab − f², U = ac − e² and H = ad − ef.
The determinant identity TU = a A² B + H² determines U from a, T, H.
The remaining entries are recovered by exact division. -/
def scan (A B k : ℤ) : Bool :=
  every 1 9 fun a =>
  test (squareMod A k a = true) fun _ =>
  every 1 66 fun T =>
  test (3*a^2 ≤ 4*T ∧ 3*T^2 ≤ 4*a*(A^2*B) ∧ minor A B T = true) fun _ =>
  every (-(T/2)) (T/2) fun H =>
  let v := a*(A^2*B)+H^2
  test (v%T=0 ∧ minor A B (v/T) = true) fun _ =>
  every (-(a/2)) (a/2) fun f =>
  test ((T+f^2)%a=0) fun _ =>
  every (-(a/2)) (a/2) fun e =>
  test ((v/T+e^2)%a=0 ∧ (H+e*f)%a=0) fun _ =>
  decide (Shape A B a ((T+f^2)/a) ((v/T+e^2)/a) ((H+e*f)/a) e f)

set_option maxHeartbeats 1600000 in
theorem table11 : scan 11 3 1 = true := by decide +kernel

theorem atValue {l r : ℤ} {p : ℤ → Bool} (h : every l r p = true)
    (x : ℤ) (h₁ : l ≤ x) (h₂ : x ≤ r) : p x = true := by
  have h := List.all_eq_true.mp h (x-l).toNat (List.mem_range.mpr (by omega))
  rwa [show ((x-l).toNat:ℤ) + l = x by omega] at h

theorem onTest {p : Prop} [Decidable p] {fn : Unit → Bool} (h : test p fn = true)
    (hp : p) : fn () = true := by
  simpa [test,hp] using h

theorem sqMod {j k x t : ℤ} (hj : 0<j) (h : x ≡ k*t^2 [ZMOD j]) :
    squareMod j k x = true := by
  have hn : 0≤t%j := Int.emod_nonneg _ hj.ne'
  have hl : t%j<j := Int.emod_lt_of_pos _ hj
  apply List.any_eq_true.mpr
  refine ⟨(t%j).toNat, List.mem_range.mpr (by omega),?_⟩
  apply beq_iff_eq.mpr
  rw [Int.toNat_of_nonneg hn]
  have hr : t ≡ t%j [ZMOD j] := by simp [Int.ModEq]
  exact (h.trans ((Int.ModEq.refl _).mul (hr.pow 2))).eq

/-- These two local restrictions are transported by integral basis changes. -/
def Local (A B k a b c d e f : ℤ) : Prop :=
  (∀ x y z : ℤ, squareMod A k (form a b c d e f x y z) = true) ∧
  (∀ x y z : ℤ, minor A B (dual a b c d e f x y z) = true)

theorem bounds {a T D : ℤ} (ha : 0<a) (hT : 0<T) (hD : D≤363)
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

set_option maxHeartbeats 1200000 in
theorem terminal {A B k a b c d e f : ℤ}
    (hc : scan A B k = true) (hbd : A^2*B≤363) (ha : 0<a)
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
  have hc := onTest (atValue hc a ha ha') haM
  have hc := onTest (atValue hc T hT hT') ⟨h₁,h₂,hTM⟩
  have hc := atValue hc H (by unfold T H;omega) (by unfold T H;omega)
  dsimp only at hc
  rw [hi,Int.mul_emod_right,Int.mul_ediv_cancel_left _ hT.ne'] at hc
  have hc := onTest hc ⟨rfl,hUM⟩
  have hc := atValue hc f (by omega) (by omega)
  rw [show T+f^2=a*b by unfold T;ring,Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  have hc := atValue (onTest hc rfl) e (by omega) (by omega)
  rw [show U+e^2=a*c by unfold U;ring, show H+e*f=a*d by unfold H;ring,
    Int.mul_emod_right,Int.mul_emod_right,Int.mul_ediv_cancel_left _ ha.ne',
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  exact of_decide_eq_true (onTest hc ⟨rfl,rfl⟩)

def primitive (x y z : ℤ) : Prop := ∃ r s t : ℤ, r*x+s*y+t*z=1

def Prepared (A B m : ℤ) : Prop :=
  (∃ x y z : ℤ, A*(x^2+y^2)+B*z^2=m ∧ primitive x y z) ∨
  (∃ x y z : ℤ, z^2+22*(x^2+x*y+y^2)=m ∧ primitive x y z)

theorem fromShape {A B a b c d e f : ℤ}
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

-- The rounding lemma and two descent moves below are adapted from
-- @northwind-forge, https://github.com/lefttosolve2/open-math-agents/pull/210530.
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1800000 in
/-- Reduce H, then f and e, using upper triangular changes of basis.
The leading minors are fixed and both local conditions are retained. -/
theorem normalize {A B k a b c d e f : ℤ}
    (hc : scan A B k = true) (hbd : A^2*B≤363) (ha : 0<a)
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

theorem shorter {a T u r : ℤ} (ha : 0<a) (hT : 0<T)
    (h : 4*T<3*a^2) (hr : -a≤2*r ∧ 2*r≤a)
    (hu : a*u=T+r^2) : 0<u ∧ u<a := by
  have : 4*r^2≤a^2 := by nlinarith [hr.1,hr.2]
  constructor
  · apply (mul_pos_iff_of_pos_left ha).mp
    nlinarith [sq_nonneg r]
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith

set_option maxHeartbeats 950000 in
/-- The descent measure is the sum of the first two leading minors.
The two swaps act on the adjoint by their inverse transposes. -/
theorem descent {A B k : ℤ} (hc : scan A B k = true)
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

set_option maxHeartbeats 800000 in
/-- A form representing m whose leading minors are 2Ap and A²D and
whose determinant is A²B. The square identity for the adjoint is what
selects the right forms at B. -/
theorem construct {A B k m D p t s u : ℤ}
    (hc : scan A B k = true) (hbd : A^2*B≤363)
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
      rw [minor,Bool.and_eq_true]
      exact ⟨decide_eq_true (Int.dvd_iff_emod_eq_zero.mp hA),sqMod hb hV⟩
  have hT : 2*A*p*(A*s)-(A*t)^2=A^2*D := by linear_combination -A^2*ht
  have key := descent hc (by positivity) hbd _ (2*A*p) (A*s) m A 0 (A*t)
    (by positivity) (by rw [hT];positivity)
    (by linear_combination m*hT - A^2*he) hl le_rfl 0 0 1 ⟨0,0,1,by decide⟩
  simpa [form] using key

open scoped NumberTheorySymbols

theorem build (A B k R m r u : ℕ)
    (hc : scan A B k = true) (hbd : (A:ℤ)^2*B≤363)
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

theorem seed {m : ℕ} (hm : m%24=1)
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

end ElevenThree
