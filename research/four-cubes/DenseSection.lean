import Mathlib
import InfiniteBillion

/-!
# Zariski density on a fixed-sum section of the four-cube equation

Write S for the ordinary sum and n for the sum of cubes. Starting with
one nondegenerate mixed pairing in either exceptional residue class, a
Pell move gives large positive x and z and large negative y and w. Pair
x with z and y with w for a second move. The first move varies both pair
sums. On each resulting fiber the second varies both differences. The
four residues modulo any fixed M are preserved, and all absolute values
can be distinct and larger than any prescribed bound.

Let U = x+z, R = x-z, Y = y-w, V = S-U. The two equations imply
  3V Y² = 4n - U³ - V³ - 3U R².
After multiplying by a power of 3V any polynomial restricts to A+YB with
A and B polynomials in U and R. If it vanishes on the integer points in
question, interpolation twice forces the identity
  3V A² = (4n - U³ - V³ - 3U R²) B².
If B is nonzero, the leading coefficients in R give opposite parities
of vanishing order at U = 0 since S is nonzero. Thus A and B vanish.
Interchanging the pairs handles V = 0.

The result is for the surface cut out by BOTH equations. See DenseSection,
denseOfStart (no size limit on n) and denseThroughBillion (unconditional).
-/

namespace CubeSurface
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

-- The inner variable is the sum U, the outer variable the difference R.
abbrev Two (K : Type*) [Field K] := (Polynomial K)[X]

def atPair (u r : K) : Two K →+* K :=
  (evalRingHom r).comp (mapRingHom (evalRingHom u))

@[simp] theorem atPair_C (u r : K) (a : K[X]) :
    atPair u r (C a) = eval u a := by simp [atPair]

@[simp] theorem atPair_X (u r : K) :
    atPair u r X = r := by simp [atPair]

def coef (S : K) : Two K := C (3*(C S-X))

def rhs (S n : K) : Two K :=
  C (4*C n-X^3-(C S-X)^3) - C (3*X)*X^2

@[simp] theorem valCoef (u r S : K) :
    atPair u r (coef S) = 3*(S-u) := by simp [coef]

@[simp] theorem valRhs (u r S n : K) :
    atPair u r (rhs S n) = 4*n-u^3-(S-u)^3-3*u*r^2 := by simp [rhs]

variable [CharZero K]

private theorem leadRhs (S n : K) :
    (rhs S n).leadingCoeff = -(3*X) := by
  have h : (3*X:K[X])≠0 := mul_ne_zero (by norm_num) X_ne_zero
  unfold rhs
  rw [leadingCoeff_sub_of_degree_lt',leadingCoeff_C_mul_X_pow]
  rw [degree_C_mul_X_pow _ h]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

-- Taking leading coefficients in R would force a square to have odd
-- vanishing order at U=0. This works over every characteristic-zero field.
theorem noSquare (S n : K) (hS : S≠0) (A B : Two K)
    (eq : coef S * A^2=rhs S n * B^2) : A=0 ∧ B=0 := by
  have nz : (3:K[X])≠0 := by norm_num
  have h : C S - X ≠ (0:K[X]) := by
    intro h
    have e := congrArg (fun p : K[X] => p.coeff 0) h
    simp [hS] at e
  have ec := congrArg leadingCoeff eq
  rw [leadingCoeff_mul,leadingCoeff_mul,coef,leadingCoeff_C,leadRhs,
    leadingCoeff_pow,leadingCoeff_pow] at ec
  have hb : B=0 := by
    by_contra hb
    have lb := leadingCoeff_ne_zero.mpr hb
    have ha : A.leadingCoeff≠0 := by
      intro hl
      rw [hl,zero_pow (by decide : 2≠0),mul_zero] at ec
      exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero nz X_ne_zero))
        (pow_ne_zero 2 lb)) ec.symm
    have v : (3*(C S-X)).natTrailingDegree=0 := by
      apply natTrailingDegree_eq_zero.mpr
      right
      rw [coeff_zero_eq_eval_zero]
      simp [hS]
    have w : (-(3*X):K[X]).natTrailingDegree=1 := by
      rw [← neg_mul,natTrailingDegree_mul (neg_ne_zero.mpr nz) X_ne_zero,natTrailingDegree_X]
      have h₀ : (-(3:K[X])).natTrailingDegree=0 := by
        rw [natTrailingDegree_eq_zero]
        right
        norm_num
      omega
    have order := congrArg natTrailingDegree ec
    rw [natTrailingDegree_mul (mul_ne_zero nz h) (pow_ne_zero 2 ha),
        natTrailingDegree_mul (neg_ne_zero.mpr (mul_ne_zero nz X_ne_zero)) (pow_ne_zero 2 lb),
        v,w,pow_two,pow_two,natTrailingDegree_mul ha ha,natTrailingDegree_mul lb lb] at order
    omega
  refine ⟨?_,hb⟩
  by_contra ha
  rw [hb,zero_pow (by decide : 2≠0),mul_zero] at eq
  exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero nz h)) (pow_ne_zero 2 ha) eq


/-- Both pair sums and both differences can be made large. For the sums
one first chooses a fiber, then the differences can be arbitrarily large
on that same fiber. -/
def Many (T : ℤ → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ b : ℤ, ∃ u v : ℤ, b < |u| ∧ b < |v| ∧
    ∀ c : ℤ, ∃ x y z w : ℤ, T x y z w ∧ x+z=u ∧ y+w=v ∧ c < |x-z| ∧ c < |y-w|

theorem Many.swap {T : ℤ → ℤ → ℤ → ℤ → Prop} (h : Many T) :
    Many (fun x y z w => T y x w z) := by
  intro b
  obtain ⟨u,v,hu,hv,f⟩ := h b
  refine ⟨v,u,hv,hu,?_⟩
  intro c
  obtain ⟨x,y,z,w,t,e₁,e₂,r,s⟩ := f c
  exact ⟨y,x,w,z,t,e₂,e₁,s,r⟩

private theorem zeroMany (p : K[X]) (h : ∀ b : ℤ, ∃ x : ℤ, b < |x| ∧ eval (x:K) p=0) :
    p=0 := by
  let S := {x : ℤ | eval (x:K) p=0}
  have inf : S.Infinite := by
    apply Set.Infinite.of_image (fun x : ℤ => |x|)
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨x,hx,h0⟩ := h b
    exact ⟨|x|,⟨x,h0,rfl⟩,hx⟩
  apply eq_zero_of_infinite_isRoot
  apply ((Set.infinite_image_iff (Int.cast_injective (α:=K)).injOn).mpr inf).mono
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem zeroOnMany {T : ℤ → ℤ → ℤ → ℤ → Prop} (h : Many T) (p : Two K)
    (van : ∀ x y z w, T x y z w → atPair ((x+z:ℤ):K) ((x-z:ℤ):K) p=0) :
    p=0 := by
  ext i : 1
  rw [coeff_zero]
  apply zeroMany
  intro b
  obtain ⟨u,_,hu,_,f⟩ := h b
  have specialize : p.map (evalRingHom (u:K))=0 := by
    apply zeroMany
    intro c
    obtain ⟨x,y,z,w,t,e,_,hx,_⟩ := f c
    refine ⟨x-z,hx,?_⟩
    rw [← e]
    exact van x y z w t
  refine ⟨u,hu,?_⟩
  have e := congrArg (fun q : K[X] => q.coeff i) specialize
  change (evalRingHom (u:K)) (p.coeff i)=0
  simpa only [coeff_map,coeff_zero] using e

end
end CubeSurface

namespace CubeSurface
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

-- U=x+z, R=x-z and Y=y-w. The cubic equation is quadratic in Y.
theorem conic (S n x y z w : K) (hs : x+y+z+w=S) (hn : x^3+y^3+z^3+w^3=n) :
    atPair (x+z) (x-z) (coef S) * (y-w)^2 = atPair (x+z) (x-z) (rhs S n) := by
  rw [valCoef,valRhs,← hs,← hn]
  ring

def Normal (S n : K) (F : MvPolynomial (Fin 4) K) : Prop :=
  ∃ (k : ℕ) (A B : Two K), ∀ x y z w : K, x+y+z+w=S → x^3+y^3+z^3+w^3=n →
    atPair (x+z) (x-z) (coef S) ^ k * MvPolynomial.eval ![x,y,z,w] F =
    atPair (x+z) (x-z) A + (y-w) * atPair (x+z) (x-z) B

private theorem normalAdd {S n : K} {f g : MvPolynomial (Fin 4) K}
    (hf : Normal S n f) (hg : Normal S n g) : Normal S n (f+g) := by
  obtain ⟨j,A,B,ha⟩ := hf
  obtain ⟨k,C',D,hb⟩ := hg
  refine ⟨j+k,(coef S)^k*A+(coef S)^j*C',(coef S)^k*B+(coef S)^j*D,?_⟩
  intro x y z w hs hn
  specialize ha x y z w hs hn
  specialize hb x y z w hs hn
  simp only [map_add,map_mul,map_pow,pow_add]
  linear_combination (atPair (x+z) (x-z) (coef S))^k * ha +
    (atPair (x+z) (x-z) (coef S))^j * hb

private theorem normalMul {S n : K} {f g : MvPolynomial (Fin 4) K}
    (hf : Normal S n f) (hg : Normal S n g) : Normal S n (f*g) := by
  obtain ⟨j,A,B,ha⟩ := hf
  obtain ⟨k,C',D,hb⟩ := hg
  refine ⟨j+k+1,coef S*A*C'+rhs S n*B*D,coef S*(A*D+B*C'),?_⟩
  intro x y z w hs hn
  specialize ha x y z w hs hn
  specialize hb x y z w hs hn
  have e := conic S n x y z w hs hn
  have p := congrArg₂ (fun a b : K => a*b) ha hb
  simp only [map_add,map_mul,pow_add,pow_one]
  linear_combination (atPair (x+z) (x-z) (coef S)) * p +
    (atPair (x+z) (x-z) B * atPair (x+z) (x-z) D) * e

variable [CharZero K]

private theorem normalVar (S n : K) (i : Fin 4) : Normal S n (MvPolynomial.X i) := by
  let h : Two K := C (C ((2:K)⁻¹))
  fin_cases i
  · refine ⟨0,h*(C X + X),0,?_⟩
    intro x y z w hs hn
    simp [h]
    ring
  · refine ⟨0,h*(C (C S)-C X),h,?_⟩
    intro x y z w hs hn
    rw [← hs]
    simp [h]
    ring
  · refine ⟨0,h*(C X-X),0,?_⟩
    intro x y z w hs hn
    simp [h]
    ring
  · refine ⟨0,h*(C (C S)-C X),-h,?_⟩
    intro x y z w hs hn
    rw [← hs]
    simp [h]
    ring

theorem normalize (S n : K) (F : MvPolynomial (Fin 4) K) : Normal S n F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,C (C a),0,?_⟩
    intro x y z w hs hn
    simp
  | add f g hf hg => exact normalAdd hf hg
  | mul_X f i hf => exact normalMul hf (normalVar _ _ i)


private theorem normalZero {S n : ℤ} (hS : S≠0) {T : ℤ → ℤ → ℤ → ℤ → Prop}
    (many : Many T)
    (valid : ∀ x y z w, T x y z w → x+y+z+w=S ∧ x^3+y^3+z^3+w^3=n)
    (F : MvPolynomial (Fin 4) K)
    (van : ∀ x y z w, T x y z w → MvPolynomial.eval ![(x:K),y,z,w] F=0)
    (x y z w : K) (hs : x+y+z+w=(S:K)) (hn : x^3+y^3+z^3+w^3=(n:K))
    (hy : y+w ≠ 0) : MvPolynomial.eval ![x,y,z,w] F=0 := by
  obtain ⟨k,A,B,h⟩ := normalize (S:K) (n:K) F
  have id : coef (S:K)*A^2 - rhs (S:K) (n:K)*B^2=0 := by
    apply zeroOnMany many
    intro a b c d mem
    have l := valid a b c d mem
    have es : (a:K)+b+c+d=(S:K) := by exact_mod_cast l.1
    have en : (a:K)^3+(b:K)^3+(c:K)^3+(d:K)^3=(n:K) := by exact_mod_cast l.2
    have e := h a b c d es en
    rw [van a b c d mem,mul_zero] at e
    simp only [Int.cast_add,Int.cast_sub,map_mul,map_pow,map_sub]
    rw [← conic _ _ _ _ _ _ es en]
    have t := eq_neg_of_add_eq_zero_left e.symm
    rw [t]
    ring
  have hS' : (S:K)≠0 := by exact_mod_cast hS
  obtain ⟨ha,hb⟩ := noSquare _ _ hS' A B (sub_eq_zero.mp id)
  specialize h x y z w hs hn
  have unit : atPair (x+z) (x-z) (coef (S:K)) ≠ 0 := by
    rw [valCoef,show (S:K)-(x+z)=y+w by rw [← hs]; ring]
    exact mul_ne_zero (by norm_num) hy
  rw [ha,hb,map_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ unit)

private def exchange : Fin 4 → Fin 4 := ![1,0,3,2]

omit [CharZero K] in
private theorem evalExchange (F : MvPolynomial (Fin 4) K) (x y z w : K) :
    MvPolynomial.eval ![x,y,z,w] (MvPolynomial.rename exchange F) =
      MvPolynomial.eval ![y,x,w,z] F := by
  rw [MvPolynomial.eval_rename]
  have e : ![x,y,z,w] ∘ exchange = ![y,x,w,z] := by funext i; fin_cases i <;> rfl
  rw [e]

/-- When the pair sums and the differences vary as in Many, the integral
points are Zariski dense in the section defined by the two equations. -/
theorem polynomialIdentity {S n : ℤ} (hS : S≠0) {T : ℤ → ℤ → ℤ → ℤ → Prop}
    (many : Many T)
    (valid : ∀ x y z w, T x y z w → x+y+z+w=S ∧ x^3+y^3+z^3+w^3=n)
    (F : MvPolynomial (Fin 4) K)
    (van : ∀ x y z w, T x y z w → MvPolynomial.eval ![(x:K),y,z,w] F=0)
    (x y z w : K) (hs : x+y+z+w=(S:K)) (hn : x^3+y^3+z^3+w^3=(n:K)) :
    MvPolynomial.eval ![x,y,z,w] F=0 := by
  by_cases h : y+w≠0
  · exact normalZero hS many valid F van _ _ _ _ hs hn h
  have h' : x+z≠0 := by
    have : (S:K)≠0 := by exact_mod_cast hS
    push Not at h
    intro e
    apply this
    rw [← hs,show x+y+z+w=x+z+(y+w) by ring,e,h,add_zero]
  rw [← evalExchange F y x w z]
  refine normalZero (n:=n) hS many.swap ?_ _ ?_ _ _ _ _ ?_ ?_ h'
  · intro a b c d mem
    obtain ⟨e,f⟩ := valid b a d c mem
    exact ⟨by omega,by omega⟩
  · intro a b c d mem
    rw [evalExchange]
    exact van b a d c mem
  · rw [← hs]
    ring
  · rw [← hn]
    ring

end
end CubeSurface

namespace CubeSurface
open MixedPairs

-- The coordinates after a Pell move, in the order in which they were
-- supplied. Keeping this order will matter when congruences are prescribed.
private def Spread (a b c d B M : ℤ) : Prop :=
  ∃ x y z w : ℤ, x^3+y^3+z^3+w^3=a^3+b^3+c^3+d^3 ∧ x+y=a+b ∧ z+w=c+d ∧
    x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧ z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
    B < |x| ∧ B < |y| ∧ B < |z| ∧ B < |w| ∧ B < |x-y| ∧ B < |z-w| ∧
    [|x|,|y|,|z|,|w|].Nodup

private theorem swapFirst {a b c d B M : ℤ} (s : Spread a b c d B M) :
    Spread b a c d B M := by
  obtain ⟨x,y,z,w,e,h,k,hx,hy,hz,hw,ax,ay,az,aw,p,q,ne⟩ := s
  refine ⟨y,x,z,w,by linear_combination e,by omega,k,hy,hx,hz,hw,ay,ax,az,aw,
    by rwa [abs_sub_comm],q,?_⟩
  exact (List.Perm.swap _ _ _).nodup_iff.mp ne

private theorem swapLast {a b c d B M : ℤ} (s : Spread a b c d B M) :
    Spread a b d c B M := by
  obtain ⟨x,y,z,w,e,h,k,hx,hy,hz,hw,ax,ay,az,aw,p,q,ne⟩ := s
  refine ⟨x,y,w,z,by linear_combination e,h,by omega,hx,hy,hw,hz,ax,ay,aw,az,p,
    by rwa [abs_sub_comm],?_⟩
  exact ((List.Perm.swap _ _ _).cons _ |>.cons _).nodup_iff.mp ne

private theorem ordered (a b c d n B M : ℤ) (h : a^3+b^3+c^3+d^3=n)
    (res : n%9=4 ∨ n%9=5) (u : 0<a+b) (v : c+d<0) (ha : b<a) (hc : d≤c)
    (hb : 0≤B) (hm : 0<M) : Spread a b c d B M := by
  obtain ⟨x,y,z,w,e,f,g,hx,hy,hz,hw,px,ny,pz,nw,ne⟩ :=
    large a b c d u v ha.le hc (by omega) (nonsquare a b c d n h.symm res) B M hm
  refine ⟨x,y,z,w,e,f,g,hx,hy,hz,hw,?_,?_,?_,?_,?_,?_,ne⟩
  · exact lt_of_lt_of_le px (le_abs_self _)
  · exact lt_of_lt_of_le (by omega : B < -y) (neg_le_abs _)
  · exact lt_of_lt_of_le pz (le_abs_self _)
  · exact lt_of_lt_of_le (by omega : B < -w) (neg_le_abs _)
  · exact lt_of_lt_of_le (by omega : B < x-y) (le_abs_self _)
  · exact lt_of_lt_of_le (by omega : B < z-w) (le_abs_self _)

private theorem spread (a b c d n B M : ℤ) (h : a^3+b^3+c^3+d^3=n)
    (res : n%9=4 ∨ n%9=5) (u : 0<a+b) (v : c+d<0) (ha : a≠b)
    (hb : 0≤B) (hm : 0<M) : Spread a b c d B M := by
  rcases lt_or_gt_of_ne ha with p|p <;> rcases le_total d c with q|q
  · exact swapFirst (ordered b a c d n B M (by omega) res (by omega) v p q hb hm)
  · exact swapFirst (swapLast (ordered b a d c n B M (by omega) res (by omega) (by omega) p q hb hm))
  · exact ordered a b c d n B M h res u v p q hb hm
  · exact swapLast (ordered a b d c n B M (by omega) res u (by omega) p q hb hm)

def Allowed (a b c d B M x y z w : ℤ) : Prop :=
  x+y+z+w=a+b+c+d ∧ x^3+y^3+z^3+w^3=a^3+b^3+c^3+d^3 ∧
  x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧ z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
  B < |x| ∧ B < |y| ∧ B < |z| ∧ B < |w| ∧ [|x|,|y|,|z|,|w|].Nodup

theorem manyPell (a b c d n B M : ℤ) (eq : a^3+b^3+c^3+d^3=n) (res : n%9=4 ∨ n%9=5)
    (u : 0<a+b) (v : c+d<0) (ha : b≤a) (hc : d≤c) (gap : 0<a-b+(c-d))
    (hm : 0<M) : Many (Allowed a b c d B M) := by
  intro H
  obtain ⟨x,y,z,w,e,f,g,hx,hy,hz,hw,px,ny,pz,nw,ne⟩ :=
    large a b c d u v ha hc gap (nonsquare _ _ _ _ _ eq.symm res) (max H 0) M hm
  refine ⟨x+z,y+w,lt_of_lt_of_le (by omega : H<x+z) (le_abs_self _),
    lt_of_lt_of_le (by omega : H< -(y+w)) (neg_le_abs _),?_⟩
  intro L
  let R := max 0 (max B L)
  have hne : x≠z := by
    intro h
    subst x
    simp at ne
  obtain ⟨p,r,q,s,he,hpr,hqs,hp,hr,hq,hs,ap,ar,aq,as',dif,gap',dist⟩ :=
    spread x z y w n R M (by omega) res (by omega) (by omega) hne (by unfold R; omega) hm
  have bnd : B≤R ∧ L≤R := by unfold R; omega
  refine ⟨p,q,r,s,⟨by omega,by omega,hp.trans hx,hq.trans hy,hr.trans hz,hs.trans hw,
    by omega,by omega,by omega,by omega,?_⟩,hpr,hqs,by omega,by omega⟩
  exact ((List.Perm.swap _ _ _).cons _).nodup_iff.mp dist


/-- On a suitable fixed-sum section, large integral points with distinct
absolute values in a given residue class are Zariski dense. Any polynomial
vanishing on them vanishes at all points of that section, even over
an arbitrary characteristic-zero field. -/
def DenseSection (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=n ∧ a+b+c+d≠0 ∧
    ∀ B M : ℤ, 0<M → ∀ (K : Type*) [Field K] [CharZero K] (F : MvPolynomial (Fin 4) K),
      (∀ x y z w : ℤ, Allowed a b c d B M x y z w →
        MvPolynomial.eval ![(x:K),y,z,w] F=0) →
      ∀ x y z w : K, x+y+z+w=((a+b+c+d:ℤ):K) → x^3+y^3+z^3+w^3=(n:K) →
        MvPolynomial.eval ![x,y,z,w] F=0

/-- The implication from a mixed pairing has no size limit. -/
theorem denseOfStart (n : ℤ) (res : n%9=4 ∨ n%9=5) (h : Start n) :
    DenseSection n := by
  obtain ⟨a,b,c,d,eq,u,v,ha,hc,gap⟩ := h
  have hS : a+b+c+d≠0 := by
    intro he
    apply nonsquare a b c d n eq res
    exact ⟨a+b,by rw [show -(c+d)=a+b by omega]⟩
  refine ⟨a,b,c,d,eq.symm,hS,?_⟩
  intro B M hm K _ _ F van
  apply polynomialIdentity (n:=n) hS (manyPell a b c d n B M eq.symm res u v ha hc gap hm) _ F van
  intro x y z w h
  exact ⟨h.1,h.2.1.trans eq.symm⟩

/-- The unconditional certificate supplies such a section for both
exceptional classes, of either sign, through one billion. -/
theorem denseThroughBillion (n : ℤ) (bound : n.natAbs≤1000000000)
    (res : n%9=4 ∨ n%9=5) : DenseSection n :=
  denseOfStart n res (startThrough n bound res)

#print axioms denseOfStart
#print axioms denseThroughBillion

end CubeSurface
