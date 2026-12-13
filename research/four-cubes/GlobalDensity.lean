import SieveInfinity

/-!
# From unbounded ordinary sums to density on the full cubic threefold

Theorem denseOfMoving needs a family of mixed pairings with ordinary
sums escaping every bound. A finite pigeonhole argument fixes a residue
class modulo any prescribed positive integer. Each of infinitely many
ordinary sums gives a dense section by the two Pell moves in DenseSection.

To interpolate between sections, hold x and z fixed, put v=y+w and
k=y³+w³, and use 3v (y-w)² = 4k-v³. Over the algebraic closure and away
from finitely many v, both square roots occur in the relevant sections.
A univariate polynomial vanishing at infinitely many parameters is zero.
Swapping the coordinates treats v=0, and injectivity of the map to the
algebraic closure gives the result over any characteristic-zero field.

Theorem moving supplies the premise under the explicitly stated, OPEN
Hypothesis116 on prime values of polynomials of degrees 1, 1, 6. Hence
conditionalDensity is conditional. The separate denseThroughBillion
in DenseSection.lean is unconditional and concerns a fixed-sum section.
-/

namespace SieveInfinity

/-- The ordinary sum of the bases can escape every bound, even with
the signs and ordering needed for the mixed Pell construction. -/
def MovingSums (n : ℤ) : Prop :=
  ∀ L : ℕ, ∃ S : ℤ, L<S.natAbs ∧ SectionSeed n S

private theorem growsPlus (n : ℤ) (q L : ℕ) (pos : 0<n) (big : L+3<q) :
    L < (-n+2*(n*(q:ℤ)^2)).natAbs := by
  have h : (L:ℤ)+3<q := by omega
  have t : 0≤2*(q:ℤ)^2-1 := by nlinarith
  have g := mul_le_mul_of_nonneg_right (show 1≤n by omega) t
  have : (L:ℤ)< -n+2*(n*(q:ℤ)^2) := by nlinarith
  omega

private theorem growsMinus (n : ℤ) (q L : ℕ) (pos : 0<n) (big : L+3<q) :
    L < (-(n*(q:ℤ)^2)+2*n).natAbs := by
  have h : (L:ℤ)+3<q := by omega
  have t : 0≤(q:ℤ)^2-2 := by nlinarith
  have g := mul_le_mul_of_nonneg_right (show 1≤n by omega) t
  have : -(n*(q:ℤ)^2)+2*n < -(L:ℤ) := by nlinarith
  omega

private theorem positiveMoving (H : Hypothesis116) (n : ℕ) (res : n%9=4 ∨ n%9=5) :
    MovingSums (n:ℤ) := by
  have sift {P : ℕ} (pp : P.Prime) (r : P%8=1 ∨ P%8=7) :
      ∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P) := by
    intro p mem bad
    rw [pp.primeFactors,Finset.mem_singleton] at mem
    omega
  intro L
  obtain ⟨first,second⟩ := generateFamilies (W:=Nat.Prime) H (L+3)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases odd : n%2=1
    · obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,r⟩ := first n 4 (.inl ⟨res,odd,rfl⟩)
      have z := oddOrFour n 4 q d P pq (.inl ⟨odd,rfl⟩) e size sq
        (primePassesOrderTest q d pq pd (by omega)) (sift pp (.inl r))
      exact ⟨_,growsPlus n q L (by omega) lt,z⟩
    by_cases cube : n%8=0
    · obtain ⟨S,hS,h⟩ := ih (n/8) (by omega) (by omega)
      rw [show (n:ℤ)=8*((n/8:ℕ):ℤ) by omega]
      exact ⟨2*S,by omega,h.double⟩
    let t := n/2
    have et : (n:ℤ)=2*(t:ℤ) := by unfold t; omega
    have rt : t%9=2 ∨ t%9=7 := by unfold t; omega
    rw [et]
    by_cases twice : t%2=1
    · obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,r⟩ := second t rt twice
      have z := twiceOdd t q d P pq twice e size sq
        (primePassesOrderTest q d pq pd (by omega)) (sift pp (.inr r))
      exact ⟨_,growsMinus (2*t) q L (by omega) lt,z⟩
    · have h : t%4=2 := by unfold t at *; omega
      obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,r⟩ := first t 1 (.inr ⟨rt,h,rfl⟩)
      have z := oddOrFour t 1 q d P pq (.inr ⟨h,rfl⟩) e size sq
        (primePassesOrderTest q d pq pd (by omega)) (sift pp (.inl r))
      exact ⟨_,growsPlus (2*t) q L (by omega) lt,z⟩

theorem moving (H : Hypothesis116) (n : ℤ) (res : n%9=4 ∨ n%9=5) :
    MovingSums n := by
  rcases le_total 0 n with pos|neg
  · rw [show n=(n.toNat:ℤ) by omega]
    exact positiveMoving H _ (by omega)
  · intro L
    obtain ⟨S,hS,h⟩ := positiveMoving H (-n).toNat (by omega) L
    rw [show n= -((-n).toNat:ℤ) by omega]
    exact ⟨-S,by simpa using hS,h.flip⟩

#print axioms moving
end SieveInfinity

namespace CubeSurface
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

-- Fix x,z and vary the other pair with y³+w³=k. The parameter v=y+w
-- determines (y-w)² wherever v is nonzero.
private def Slice (x z k : K) (F : MvPolynomial (Fin 4) K) : Prop :=
  ∃ (j : ℕ) (A B : K[X]), ∀ y w : K, y^3+w^3=k →
    (3*(y+w))^j * MvPolynomial.eval ![x,y,z,w] F =
    eval (y+w) A + (y-w)*eval (y+w) B

private theorem sliceAdd {x z k : K} {F G : MvPolynomial (Fin 4) K}
    (hf : Slice x z k F) (hg : Slice x z k G) : Slice x z k (F+G) := by
  obtain ⟨j,A,B,h⟩ := hf
  obtain ⟨l,P,Q,g⟩ := hg
  refine ⟨j+l,(3*X)^l*A+(3*X)^j*P,(3*X)^l*B+(3*X)^j*Q,?_⟩
  intro y w e
  specialize h y w e
  specialize g y w e
  simp only [map_add,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,pow_add]
  linear_combination (3*(y+w))^l*h+(3*(y+w))^j*g

private theorem sliceMul {x z k : K} {F G : MvPolynomial (Fin 4) K}
    (hf : Slice x z k F) (hg : Slice x z k G) : Slice x z k (F*G) := by
  obtain ⟨j,A,B,h⟩ := hf
  obtain ⟨l,P,Q,g⟩ := hg
  refine ⟨j+l+1,(3*X)*A*P+(C (4*k)-X^3)*B*Q,3*X*(A*Q+B*P),?_⟩
  intro y w e
  specialize h y w e
  specialize g y w e
  have f : 3*(y+w)*(y-w)^2=4*k-(y+w)^3 := by rw [← e]; ring
  have prod := congrArg₂ (fun a b : K => a*b) h g
  simp only [map_mul,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_sub,eval_C,pow_add,pow_one]
  linear_combination 3*(y+w)*prod+(eval (y+w) B*eval (y+w) Q)*f

variable [CharZero K]

private theorem sliceVar (x z k : K) (i : Fin 4) : Slice x z k (MvPolynomial.X i) := by
  fin_cases i
  · refine ⟨0,C x,0,?_⟩
    intros
    simp
  · refine ⟨0,C (2:K)⁻¹*X,C (2:K)⁻¹,?_⟩
    intros
    simp
    ring
  · refine ⟨0,C z,0,?_⟩
    intros
    simp
  · refine ⟨0,C (2:K)⁻¹*X,-C (2:K)⁻¹,?_⟩
    intros
    simp
    ring

private theorem slice (x z k : K) (F : MvPolynomial (Fin 4) K) : Slice x z k F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,0,?_⟩
    intros
    simp
  | add f g hf hg => exact sliceAdd hf hg
  | mul_X f i hf => exact sliceMul hf (sliceVar _ _ _ _)

variable [IsAlgClosed K]

-- A second interpolation in the ordinary sum of the bases.
private theorem across (n : K) (s : Set K) (hs : s.Infinite) (F : MvPolynomial (Fin 4) K)
    (van : ∀ x y z w : K, x+y+z+w ∈ s → x^3+y^3+z^3+w^3=n → MvPolynomial.eval ![x,y,z,w] F=0)
    (x y z w : K) (eq : x^3+y^3+z^3+w^3=n) (good : y+w≠0) : MvPolynomial.eval ![x,y,z,w] F=0 := by
  let k := y^3+w^3
  obtain ⟨j,A,B,h⟩ := slice x z k F
  let T : Set K := (fun t : K => t-(x+z)) '' s
  have ht : T.Infinite := (Set.infinite_image_iff (show Function.Injective
    (fun t : K => t-(x+z)) from fun a b h => sub_left_inj.mp h).injOn).mpr hs
  let D : K[X] := C (4*k)-X^3
  have nz : D≠0 := by
    intro e
    have f := congrArg (fun p : K[X] => p.coeff 3) e
    simp [D] at f
  have many := (ht.sdiff (Set.finite_singleton 0)).sdiff (finite_setOfPred_isRoot nz)
  have both : ∀ v ∈ (T \ {0}) \ {v | D.IsRoot v}, A.IsRoot v ∧ B.IsRoot v := by
    intro v hv
    obtain ⟨⟨⟨t,mem,htv⟩,v0⟩,d⟩ := hv
    have vv : v≠0 := v0
    have den : 3*v≠0 := mul_ne_zero (by norm_num) vv
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((4*k-v^3)/(3*v)) (by decide : 0<(2:ℕ))
    have e : 3*v*r^2=4*k-v^3 := by rw [hr,mul_div_cancel₀ _ den]
    have rn : r≠0 := by
      intro r0
      apply d
      change eval v D=0
      simp [D,← e,r0]
    have test (q : K) (hq : 3*v*q^2=4*k-v^3) : eval v A + q*eval v B=0 := by
      let a := (v+q)/2
      let b := (v-q)/2
      have ab : a+b=v := by unfold a b; ring
      have diff : a-b=q := by unfold a b; ring
      have cubes : a^3+b^3=k := by
        unfold a b
        linear_combination hq/4
      have tmem : x+a+z+b ∈ s := by
        rw [show x+a+z+b=t by linear_combination ab-htv]
        exact mem
      have te : x^3+a^3+z^3+b^3=n := by unfold k at cubes; linear_combination eq+cubes
      have g := h a b cubes
      rw [van _ _ _ _ tmem te,mul_zero,ab,diff] at g
      exact g.symm
    have plus := test r e
    have minus := test (-r) (by rw [neg_sq]; exact e)
    have vB : eval v B=0 := by
      apply (mul_eq_zero.mp _).resolve_left rn
      linear_combination (plus-minus)/2
    exact ⟨by change eval v A=0; rw [vB,mul_zero,add_zero] at plus; exact plus,vB⟩
  have ha := eq_zero_of_infinite_isRoot A (many.mono (fun v hv => (both v hv).1))
  have hb := eq_zero_of_infinite_isRoot B (many.mono (fun v hv => (both v hv).2))
  specialize h y w rfl
  rw [ha,hb,eval_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (mul_ne_zero (by norm_num) good))


private def swapCoordinates : Fin 4 → Fin 4 := ![1,0,3,2]

omit [CharZero K] [IsAlgClosed K] in
private theorem evalSwap (F : MvPolynomial (Fin 4) K) (x y z w : K) :
    MvPolynomial.eval ![x,y,z,w] (MvPolynomial.rename swapCoordinates F) =
      MvPolynomial.eval ![y,x,w,z] F := by
  rw [MvPolynomial.eval_rename]
  have e : ![x,y,z,w] ∘ swapCoordinates = ![y,x,w,z] := by funext i; fin_cases i <;> rfl
  rw [e]

theorem interpolate (n : K) (nz : n≠0) (s : Set K) (hs : s.Infinite) (F : MvPolynomial (Fin 4) K)
    (van : ∀ x y z w : K, x+y+z+w ∈ s → x^3+y^3+z^3+w^3=n → MvPolynomial.eval ![x,y,z,w] F=0)
    (x y z w : K) (eq : x^3+y^3+z^3+w^3=n) : MvPolynomial.eval ![x,y,z,w] F=0 := by
  by_cases h : y+w≠0
  · exact across n s hs F van x y z w eq h
  have h' : x+z≠0 := by
    intro hx
    apply nz
    push Not at h
    rw [← eq,show z= -x by linear_combination hx,show w= -y by linear_combination h]
    ring
  rw [← evalSwap F y x w z]
  apply across n s hs _ _ _ _ _ _ (by linear_combination eq) h'
  intro a b c d mem e
  rw [evalSwap]
  exact van b a d c (by rw [show b+a+d+c=a+b+c+d by ring]; exact mem) (by linear_combination e)

end
end CubeSurface

namespace SieveInfinity

open MixedPairs CubeSurface

private def SeedData (n S a b c d : ℤ) : Prop :=
  n=a^3+b^3+c^3+d^3 ∧ S=a+b+c+d ∧ 0<a+b ∧ c+d<0 ∧ b≤a ∧ d≤c ∧ 0<a-b+(c-d)

private def Compatible (n S M a b c d : ℤ) : Prop :=
  ∃ x y z w : ℤ, SeedData n S x y z w ∧ x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧
    z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M]

private theorem frequent (n : ℤ) (h : MovingSums n) (M : ℕ) (hm : 0<M) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=n ∧ {S | Compatible n S M a b c d}.Infinite := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let fiber (r : ZMod M × ZMod M × ZMod M × ZMod M) : Set ℤ :=
    {S | ∃ a b c d : ℤ, SeedData n S a b c d ∧ (a:ZMod M)=r.1 ∧
      (b:ZMod M)=r.2.1 ∧ (c:ZMod M)=r.2.2.1 ∧ (d:ZMod M)=r.2.2.2}
  have inf : {S | SectionSeed n S}.Infinite := by
    apply Set.Infinite.of_image Int.natAbs
    apply Set.infinite_of_forall_exists_gt
    intro L
    obtain ⟨S,hs,z⟩ := h L
    exact ⟨_,⟨S,z,rfl⟩,hs⟩
  have sub : {S | SectionSeed n S} ⊆ ⋃ r, fiber r := by
    rintro S ⟨a,b,c,d,seed⟩
    exact Set.mem_iUnion.mpr ⟨(a,b,c,d),⟨a,b,c,d,seed,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨r,hr⟩ : ∃ r, (fiber r).Infinite := by
    by_contra! no
    exact inf ((Set.finite_iUnion no).subset sub)
  obtain ⟨S,a,b,c,d,data,ha,hb,hc,hd⟩ := hr.nonempty
  refine ⟨a,b,c,d,data.1.symm,hr.mono ?_⟩
  rintro t ⟨x,y,z,w,seed,hx,hy,hz,hw⟩
  exact ⟨x,y,z,w,seed,(ZMod.intCast_eq_intCast_iff _ _ _).mp (hx.trans ha.symm),
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hy.trans hb.symm),
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hz.trans hc.symm),
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hw.trans hd.symm)⟩

/-- A congruence condition without any condition on the ordinary sum. -/
def Point (n M a b c d B x y z w : ℤ) : Prop :=
  x^3+y^3+z^3+w^3=n ∧
  x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧ z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
  B < |x| ∧ B < |y| ∧ B < |z| ∧ B < |w| ∧ [|x|,|y|,|z|,|w|].Nodup

private theorem overClosed (n : ℤ) (res : n%9=4 ∨ n%9=5) (M a b c d B : ℤ) (hm : 0<M)
    (inf : {S | Compatible n S M a b c d}.Infinite)
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (F : MvPolynomial (Fin 4) K)
    (van : ∀ x y z w : ℤ, Point n M a b c d B x y z w → MvPolynomial.eval ![(x:K),y,z,w] F=0)
    (x y z w : K) (eq : x^3+y^3+z^3+w^3=(n:K)) : MvPolynomial.eval ![x,y,z,w] F=0 := by
  have nz : (n:K)≠0 := by exact_mod_cast (show n≠0 by omega)
  have big := (Set.infinite_image_iff (Int.cast_injective (α:=K)).injOn).mpr inf
  refine interpolate (n:K) nz _ big F ?_ _ _ _ _ eq
  rintro i j k l ⟨S,⟨A,D,C,E,⟨he,sum,hu,hv,hA,hC,gap⟩,ha,hb,hc,hd⟩,val⟩ cube
  have ns : S≠0 := by
    intro e
    exact nonsquare _ _ _ _ _ he res ⟨A+D,by rw [show -(C+E)=A+D by omega]⟩
  refine polynomialIdentity (n:=n) ns (manyPell _ _ _ _ n B M he.symm res hu hv hA hC gap hm)
    ?_ F ?_ i j k l val.symm cube
  · intro r t u v hr
    exact ⟨hr.1.trans sum.symm,hr.2.1.trans he.symm⟩
  · rintro r t u v ⟨_,h0,h1,h2,h3,h4,rest⟩
    exact van r t u v ⟨h0.trans he.symm,h1.trans ha,h2.trans hb,h3.trans hc,h4.trans hd,rest⟩

private theorem eval_cast {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (F : MvPolynomial (Fin 4) K) (x y z w : K) :
    MvPolynomial.eval ![f x,f y,f z,f w] (MvPolynomial.map f F) =
      f (MvPolynomial.eval ![x,y,z,w] F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg => simp [hf,hg]
  | mul_X F i hf =>
    simp only [map_mul,hf,MvPolynomial.map_X,MvPolynomial.eval_X]
    fin_cases i <;> rfl

/-- For each modulus one residue class of quadruples suffices, even
after excluding every bounded coordinate and all repeated magnitudes. -/
def GlobalDensity (n : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=n ∧
    ∀ (B : ℤ) (K : Type*) [Field K] [CharZero K] (F : MvPolynomial (Fin 4) K),
      (∀ x y z w : ℤ, Point n M a b c d B x y z w → MvPolynomial.eval ![(x:K),y,z,w] F=0) →
      ∀ x y z w : K, x^3+y^3+z^3+w^3=(n:K) → MvPolynomial.eval ![x,y,z,w] F=0

theorem denseOfMoving (n : ℤ) (res : n%9=4 ∨ n%9=5) (moving : MovingSums n) :
    GlobalDensity n := by
  intro M hm
  obtain ⟨a,b,c,d,e,inf⟩ := frequent n moving M hm
  refine ⟨a,b,c,d,e,?_⟩
  intro B K _ _ F van x y z w eq
  let f := algebraMap K (AlgebraicClosure K)
  apply f.injective
  rw [map_zero,← eval_cast]
  refine overClosed n res M a b c d B (by omega) inf _ _ ?_ _ _ _ _ ?_
  · intro i j k l h
    have hc := eval_cast f F i j k l
    rw [van _ _ _ _ h,map_zero] at hc
    simpa only [map_intCast] using hc
  · rw [← map_pow,← map_pow,← map_pow,← map_pow,← map_add,← map_add,← map_add,eq,map_intCast]

/-- Restricted Hypothesis H implies density on the entire affine
threefold, with no restriction on the ordinary sum or on the target size. -/
theorem conditionalDensity (H : Hypothesis116) (n : ℤ) (res : n%9=4 ∨ n%9=5) : GlobalDensity n :=
  denseOfMoving n res (moving H n res)

#print axioms denseOfMoving
#print axioms conditionalDensity
end SieveInfinity
