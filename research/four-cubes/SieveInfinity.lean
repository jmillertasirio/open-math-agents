import Mathlib
import DenseSection
import AllBillion

/-!
# From a simultaneous sieve to infinitude and density

This strengthens the construction in the reduction of mse-2751881,
https://github.com/lefttosolve2/open-math-agents/pull/280462.
We keep the signs of the two pair sums and one nonzero difference.
The same arithmetic hypotheses now imply that every integer has infinitely
many representations, and yield the density conclusion in both exceptional
classes. The conditional theorem still assumes an unproved prime-value
conjecture. No size bound occurs there.

The open steps H1 and H2 require a prime q and two factor tests. They do
not require simultaneous primes. The following additional results locate
the remaining difficulty.

* finiteVersions proves both steps with every factor test restricted to
  primes up to any fixed bound L. In fact q, d and P may all exceed L and
  both d and P can avoid all prime divisors up to L. The candidate can
  depend on L, so this does not settle the steps.
* schinzelGivesPatterns proves both steps assuming only the degrees (1,1,6)
  case of Schinzel and Sierpiński's Hypothesis H. The file checks polynomial
  integrality, irreducibility, positive leading coefficients and every local
  condition. The prime-value hypothesis remains open.

Construction. Negate the bases for negative inputs and double the bases to
restore each factor of eight. Write n = t for odd n, n = 2t otherwise.

1. For odd n or n = 4 mod 8 set k = 4 or 1, respectively. Use
   27 P = 8 t² q⁶ - (t² + k). Prescribe pair sums -n and 2nq².
2. For twice an odd number use 54 P = t² q⁶ - (8 t² - 1). The pair
   sums are now -nq² and 2n. This switches which coordinate is constrained.

A norm in the ring of integers of ℚ(√2) and the projective order test
at d = (q ± 1)/2 give P = x² - 2(qy)². Inserting x and y in the two
pairs proves the reduction. The order test only uses prime divisors of d.
For the analytic results choose q in a progression making P a nonzero
square modulo q by quadratic reciprocity. Then q, d, P are the values of
two linear polynomials and a sextic. A norm argument proves the sextic
irreducible. For the unconditional bounded sieve, impose finitely many
congruences and apply Dirichlet's theorem to the first polynomial.

This file is independent of the odd-input reduction in PR 280192. The
proofs share parts of the norm construction and finite conic argument.
-/

namespace SieveInfinity

open MixedPairs

private lemma anisotropic (a b : ℤ) (h : a^2 = 2*b^2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp at h
    exact ⟨h,rfl⟩
  exfalso
  have hr : ((a : ℝ) / b)^2 = 2 := by
    rw [div_pow, div_eq_iff (by exact pow_ne_zero 2 (by exact_mod_cast hb))]
    exact_mod_cast h
  have hs := Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs.trans hr.symm) with e|e
  · exact irrational_sqrt_two.ne_rational a b e
  · exact irrational_sqrt_two.ne_rational (-a) b (by simpa [neg_div] using e)

-- Two points of the square grid give a small nonzero norm divisible by N.
theorem norm_of_root (N : ℕ) (pos : 0 < N) (root : IsSquare (2 : ZMod N)) :
    ∃ x y : ℤ, (N : ℤ) = x^2 - 2*y^2 := by
  let _ : NeZero N := ⟨pos.ne'⟩
  by_cases sq : N.sqrt * N.sqrt = N
  · exact ⟨N.sqrt, 0, by simp [pow_two, ← Nat.cast_mul, sq]⟩
  obtain ⟨r, hr⟩ := root
  let f : Fin (N.sqrt+1) × Fin (N.sqrt+1) → ZMod N :=
    fun t => (t.1.val : ZMod N) + r * t.2.val
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt N)
  let a : ℤ := (u.1.val : ℤ) - v.1.val
  let b : ℤ := (u.2.val : ℤ) - v.2.val
  have bound (i j : Fin (N.sqrt+1)) : ((i.val:ℤ) - j.val)^2 < (N:ℤ) := by
    have h : (N.sqrt : ℤ) * N.sqrt < (N:ℤ) := by
      exact_mod_cast lt_of_le_of_ne (Nat.sqrt_le N) sq
    have l : -(N.sqrt : ℤ) ≤ (i.val:ℤ) - j.val := by omega
    have g : (i.val:ℤ) - j.val ≤ N.sqrt := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr l)]
  have ha : a^2 < (N:ℤ) := bound _ _
  have hb : b^2 < (N:ℤ) := bound _ _
  have dz : a^2 - 2*b^2 ≠ 0 := by
    intro h
    obtain ⟨z,w⟩ := anisotropic a b (sub_eq_zero.mp h)
    unfold a at z
    unfold b at w
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have dv : (N:ℤ) ∣ a^2 - 2*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have e : (a : ZMod N) = -(r * b) := by
      unfold a b
      push_cast
      unfold f at eq
      linear_combination eq
    push_cast
    rw [e, hr]
    ring
  obtain ⟨k,hk⟩ := dv
  have hk1 : -2 < k := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ N)
    nlinarith [sq_nonneg a]
  have hk2 : k < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ N)
    nlinarith [sq_nonneg b]
  have nz : k ≠ 0 := by intro h; simp [h] at hk; contradiction
  have km : k = -1 := by omega
  rw [km] at hk
  exact ⟨a + 2*b, a+b, by linear_combination hk⟩

theorem norm_mul (a b : ℕ) (ha : ∃ x y : ℤ, (a:ℤ) = x^2 - 2*y^2)
    (hb : ∃ x y : ℤ, (b:ℤ) = x^2 - 2*y^2) :
    ∃ x y : ℤ, (↑(a*b:ℕ):ℤ) = x^2 - 2*y^2 := by
  obtain ⟨x,y,hx⟩ := ha
  obtain ⟨z,w,hz⟩ := hb
  exact ⟨x*z+2*y*w,x*w+y*z,by rw [Nat.cast_mul,hx,hz]; ring⟩

theorem norm_neg {N : ℤ} (hn : ∃ x y : ℤ, N = x^2 - 2*y^2) :
    ∃ x y : ℤ, -N = x^2 - 2*y^2 := by
  obtain ⟨x,y,h⟩ := hn
  exact ⟨x+2*y,x+y,by rw [h]; ring⟩

theorem norm_of_even {N : ℤ} (cond : ∀ p ∈ N.natAbs.primeFactors,
    p % 8 = 3 ∨ p % 8 = 5 → Even (padicValNat p N.natAbs)) :
    ∃ x y : ℤ, N = x^2 - 2*y^2 := by
  by_cases hz : N = 0
  · exact ⟨0,0,by simp [hz]⟩
  have hu : ∃ x y : ℤ, ((1:ℕ):ℤ) = x^2 - 2*y^2 := ⟨1,0,by norm_num⟩
  have hN : ∃ x y : ℤ, (N.natAbs:ℤ) = x^2 - 2*y^2 := by
    have prod := Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hz)
    rw [prod] -- rewrite just the norm on the goal
    refine Finset.prod_induction _ (fun m : ℕ => ∃ x y : ℤ, (m:ℤ) = x^2 - 2*y^2) norm_mul hu ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨pp⟩
    by_cases inert : p % 8 = 3 ∨ p % 8 = 5
    · rw [Nat.factorization_def _ pp]
      obtain ⟨m,hm⟩ := cond p hp inert
      exact ⟨(p:ℤ)^m,0,by simp [hm,pow_add,pow_two]⟩
    have base : ∃ x y : ℤ, (p:ℤ) = x^2 - 2*y^2 := by
      by_cases h2 : p = 2
      · exact ⟨2,1,by norm_num [h2]⟩
      have hodd := pp.mod_two_eq_one_iff_ne_two.mpr h2
      exact norm_of_root p pp.pos ((ZMod.exists_sq_eq_two_iff h2).mpr (by omega))
    induction N.natAbs.factorization p with
    | zero => simpa only [pow_zero] using hu
    | succ e ih => rw [pow_succ]; exact norm_mul _ _ ih base
  rcases Int.natAbs_eq_iff.mp (rfl : N.natAbs = N.natAbs) with e|e
  · exact e.symm ▸ hN
  · exact e.symm ▸ norm_neg hN

-- Over an odd prime field the norm-one conic has at most q+1 points.
-- When 2 splits, evaluation at a square root embeds it in the multiplicative group.
theorem conicBound (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) :
    Fintype.card {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} ≤ 2*d := by
  have two : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  rcases size with ⟨_,h⟩|⟨h7,h⟩
  · let f : {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} → Option (ZMod q) :=
      fun w => if w.val.1 + 1 = 0 then none else some (w.val.2 / (w.val.1 + 1))
    have inj : Function.Injective f := by
      rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,e⟩,hc⟩ eq
      change a^2 - 2*b^2 = 1 at ha
      change c^2 - 2*e^2 = 1 at hc
      simp only [f] at eq
      suffices a = c ∧ b = e by simp [this.1,this.2]
      split_ifs at eq with u v v
      · have bz : b^2 = 0 := by
          apply mul_left_cancel₀ two
          linear_combination (a-1)*u - ha
        have ez : e^2 = 0 := by
          apply mul_left_cancel₀ two
          linear_combination (c-1)*v - hc
        exact ⟨by linear_combination u-v, (sq_eq_zero_iff.mp bz).trans (sq_eq_zero_iff.mp ez).symm⟩
      · have s := (div_eq_div_iff u v).mp (Option.some.inj eq)
        have d2 : (a-1)*(c+1) = (c-1)*(a+1) := by
          apply mul_left_cancel₀ (mul_ne_zero u v)
          linear_combination (c+1)^2*ha - (a+1)^2*hc + 2*(b*(c+1)+e*(a+1))*s
        have ac : a=c := by
          apply mul_left_cancel₀ two
          linear_combination d2
        exact ⟨ac,mul_right_cancel₀ u (by rwa [← ac] at s)⟩
    simpa only [Fintype.card_option,ZMod.card,h] using Fintype.card_le_of_injective f inj
  · obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inr h7)
    have rn : r ≠ 0 := by intro e; rw [e,zero_mul] at hr; exact two hr
    have pair (a b : ZMod q) (h : a^2 - 2*b^2 = 1) : (a+r*b)*(a-r*b) = 1 := by
      rw [hr] at h
      linear_combination h
    let f : {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} → (ZMod q)ˣ :=
      fun w => Units.mk0 (w.val.1 + r*w.val.2) (left_ne_zero_of_mul (by rw [pair _ _ w.property]; exact one_ne_zero))
    have inj : Function.Injective f := by
      rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,e⟩,hc⟩ eq
      have h1 : a+r*b = c+r*e := congrArg Units.val eq
      have ha' := pair a b ha
      have hc' := pair c e hc
      rw [← h1] at hc'
      have h2 := mul_left_cancel₀ (left_ne_zero_of_mul (ha'.symm ▸ one_ne_zero)) (ha'.trans hc'.symm)
      have ac : a=c := by apply mul_left_cancel₀ two; linear_combination h1+h2
      have be : b=e := by apply mul_left_cancel₀ rn; linear_combination h1-ac
      simp [ac,be]
    simpa only [ZMod.card_units,h] using Fintype.card_le_of_injective f inj

private lemma pellPower (i : ℕ) :
    ((⟨3,2⟩:Zsqrtd 2)^i).norm = 1 := by
  induction i with
  | zero => rw [pow_zero,Zsqrtd.norm_one]
  | succ i ih => rw [pow_succ,Zsqrtd.norm_mul,ih]; decide

private lemma pellResidue (i : ℕ) :
    ((⟨3,2⟩:Zsqrtd 2)^i).re % 2 = 1 ∧
    ((⟨3,2⟩:Zsqrtd 2)^i).im % 4 = (2*(i:ℤ))%4 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    simp only [Int.natCast_succ]
    omega

private lemma detPell (i k : ℕ) :
    let u := (⟨3,2⟩:Zsqrtd 2)
    (u^i).re * (u^(i+k)).im - (u^i).im * (u^(i+k)).re = (u^k).im := by
  intro u
  have h : (u^i).norm = 1 := pellPower i
  rw [Zsqrtd.norm_def] at h
  rw [pow_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  linear_combination (u^k).im * h

-- Distinct powers up to sign fill the conic. The test stops at the half order.
theorem fullOrbit (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (cycle : ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im)
    (x y : ZMod q) (norm : x^2 - 2*y^2 = 1) :
    ∃ i : ℕ, i < d ∧
      (((⟨3,2⟩:Zsqrtd 2)^i).re : ZMod q)*y = (((⟨3,2⟩:Zsqrtd 2)^i).im : ZMod q)*x := by
  let u := (⟨3,2⟩:Zsqrtd 2)
  let A := fun i : ℕ => ((u^i).re : ZMod q)
  let B := fun i : ℕ => ((u^i).im : ZMod q)
  have h (i : ℕ) : A i ^2 - 2 * B i ^2 = 1 := by
    have e : (u^i).norm = 1 := pellPower i
    rw [Zsqrtd.norm_def] at e
    unfold A B
    rw [pow_two,pow_two,← mul_assoc]
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using congrArg (fun z : ℤ => (z : ZMod q)) e
  have sep (i j : Fin d) (e : A i * B j = B i * A j) : i = j := by
    have sep' (a b : Fin d) (lt : a < b) (s : A a * B b = B a * A b) : False := by
      apply cycle (b.val-a.val) (by omega) (by omega)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have id := detPell a.val (b.val-a.val)
      dsimp only at id
      rw [Nat.add_sub_of_le (by omega : a.val ≤ b.val)] at id
      rw [← id]
      push_cast
      exact sub_eq_zero.mpr s
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep' i j lt e).elim
    · exact eq
    · exact (sep' j i gt (by linear_combination -e)).elim
  let f : Fin d × Bool → {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} :=
    fun z => if z.2 then ⟨(A z.1, B z.1), h _⟩
      else ⟨(-A z.1,-B z.1), by simpa only [neg_sq] using h z.1⟩
  have two : (2:ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have v := congrArg Subtype.val he
    have ij : i=j := by
      apply sep
      cases b <;> cases c <;> simp [f] at v <;> first | rw [← v.1,← v.2]; ring | rw [v.1,v.2]; ring
    subst j
    have no (a : ZMod q) (t : -a=a) : a=0 := by
      apply mul_left_cancel₀ two
      linear_combination -t
    cases b <;> cases c
    · rfl
    · simp only [f,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at v
      have e := h i
      simp [no _ v.1,no _ v.2] at e
    · have v' := v.symm
      simp only [f,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at v'
      have e := h i
      simp [no _ v'.1,no _ v'.2] at e
    · rfl
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm] at card
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
             exact le_antisymm card (conicBound q d size)⟩
  obtain ⟨⟨i,b⟩,e⟩ := bij.2 ⟨(x,y),norm⟩
  refine ⟨i,i.isLt,?_⟩
  change A i*y = B i*x
  have s := congrArg Subtype.val e
  cases b <;> simp [f] at s <;> rw [← s.1,← s.2] <;> ring

-- A full projective cycle gives both a rotation into the real axis and a
-- stabilizer whose second coefficient has exactly one factor of two.
theorem rotation (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (cycle : ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im)
    (x y : ℤ) (sq : IsSquare ((x^2-2*y^2:ℤ) : ZMod q))
    (nz : ((x^2-2*y^2:ℤ) : ZMod q) ≠ 0) :
    (∃ z w : ℤ, x^2-2*y^2 = z^2-2*w^2 ∧ (q:ℤ) ∣ w) ∧
    (∃ a b : ℤ, a^2-2*b^2=1 ∧ a%2=1 ∧ b%4=2 ∧ (q:ℤ) ∣ b) := by
  let u := (⟨3,2⟩:Zsqrtd 2)
  have h (i : ℕ) : (u^i).re^2-2*(u^i).im^2=1 := by
    have h' : (u^i).norm = 1 := pellPower i
    rw [Zsqrtd.norm_def] at h'
    linear_combination h'
  constructor
  · obtain ⟨r,hr⟩ := sq
    have rn : r ≠ 0 := left_ne_zero_of_mul (hr ▸ nz)
    have eq : ((x:ZMod q)/r)^2-2*((y:ZMod q)/r)^2=1 := by
      push_cast at hr
      field_simp
      linear_combination hr
    obtain ⟨i,_,e⟩ := fullOrbit q d size cycle _ _ eq
    refine ⟨(u^i).re*x-2*(u^i).im*y, (u^i).re*y-(u^i).im*x, ?_, ?_⟩
    · linear_combination -(x^2-2*y^2)*(h i)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      field_simp at e
      exact sub_eq_zero.mpr e
  · have eq : ((u^d).re : ZMod q)^2-2*((u^d).im : ZMod q)^2=1 := by
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_one] using
        congrArg (fun z : ℤ => (z:ZMod q)) (h d)
    obtain ⟨i,lt,e⟩ := fullOrbit q d size cycle _ _ eq
    have dvd : (q:ℤ) ∣ (u^(d-i)).im := by
      have id := detPell i (d-i)
      dsimp only at id
      rw [Nat.add_sub_of_le (by omega : i ≤ d)] at id
      rw [← id,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr e
    have iz : i=0 := by
      by_contra hi
      exact cycle (d-i) (by omega) (by omega) dvd
    rw [iz,Nat.sub_zero] at dvd
    obtain ⟨a,b⟩ := pellResidue d
    refine ⟨(u^d).re,(u^d).im,h d,a,?_,dvd⟩
    unfold u
    omega

-- The norm-one unit 3+2√2 is (1+√2)². In the quadratic algebra modulo q,
-- Frobenius sends √2 to ±√2. Thus the squared unit has order dividing d.
-- Test one exponent for each prime divisor of d to certify the full order.
theorem factorCycle (q d : ℕ) [Fact q.Prime]
    (tests : ∀ p ∈ d.primeFactors, ¬(q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im)
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) :
    ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im := by
  let R := QuadraticAlgebra (ZMod q) 2 0
  let _ : CharP R q := by
    constructor
    intro m
    change (m : QuadraticAlgebra (ZMod q) 2 0) = 0 ↔ q ∣ m
    rw [← QuadraticAlgebra.C_natCast, QuadraticAlgebra.C_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  let w : R := ⟨0,1⟩
  have w2 : w^2 = 2 := by
    change ((⟨0,1⟩ : QuadraticAlgebra (ZMod q) 2 0)^2) = 2
    ext <;> simp [pow_two, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  let f : Zsqrtd 2 →+* R := Zsqrtd.lift ⟨w, by simpa [pow_two] using w2⟩
  let u : Zsqrtd 2 := ⟨3,2⟩
  have eq : f u = (1+w)^2 := by
    change ((3:ℤ):R) + ((2:ℤ):R)*w = _
    push_cast
    linear_combination -w2
  have two : (2:ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have frob : (1+w)^q = 1 + (QuadraticAlgebra.C ((2:ZMod q)^(q/2)) : R) * w := by
    rw [add_pow_char,one_pow,QuadraticAlgebra.C_pow,QuadraticAlgebra.C_ofNat]
    congr 1
    calc
      _ = w^(2*(q/2)+1) := by rw [show 2*(q/2)+1=q by omega]
      _ = _ := by rw [pow_succ,pow_mul,w2]
  have ret : (f u ^ 2) ^ d = 1 := by
    rw [pow_right_comm,eq,← pow_mul (1+w) 2 d]
    rcases size with ⟨r,e⟩|⟨r,e⟩
    · have z : (2:ZMod q)^(q/2) = -1 := by
        rcases ZMod.pow_div_two_eq_neg_one_or_one q two with h|h
        · have bad := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp
            ((ZMod.euler_criterion q two).mpr h)
          omega
        · exact h
      rw [e,pow_succ (1+w) q,frob,z,QuadraticAlgebra.C_neg,QuadraticAlgebra.C_one]
      have v : (1 + -1*w)*(1+w) = -1 := by linear_combination -w2
      rw [v]; norm_num
    · have z := (ZMod.euler_criterion q two).mp
        ((ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (.inr r))
      have inv : (1+w)*(w-1) = 1 := by linear_combination w2
      rw [z,QuadraticAlgebra.C_one,one_mul] at frob
      have v : (1+w)^(2*d) = 1 := by
        calc
          _ = (1+w)^(2*d) * ((1+w)*(w-1)) := by rw [inv,mul_one]
          _ = 1 := by rw [← mul_assoc,← pow_succ,show 2*d+1=q by omega,frob,inv]
      rw [v,one_pow]
  have im (z : Zsqrtd 2) : (f z).im = (z.im:ZMod q) := by
    change ((↑z.re + ↑z.im * ⟨0,1⟩ : QuadraticAlgebra (ZMod q) 2 0)).im = _
    simp [QuadraticAlgebra.im_intCast]
  have ord : orderOf (f u ^ 2) = d := by
    obtain ⟨k,e⟩ := orderOf_dvd_of_pow_eq_one ret
    by_contra bad
    have ne : k≠1 := by rintro rfl; rw [mul_one] at e; exact bad e.symm
    obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd ne
    have dp : p∣d := by rw [e]; exact dvd_mul_of_dvd_right dv _
    have period : orderOf (f u ^ 2) ∣ d/p := by
      apply Nat.dvd_div_of_mul_dvd
      rw [e,mul_comm p]
      exact mul_dvd_mul_left _ dv
    have id := orderOf_dvd_iff_pow_eq_one.mp period
    rw [← pow_mul,← map_pow] at id
    apply tests p (Nat.mem_primeFactors.mpr ⟨pp,dp,by omega⟩)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((u^(2*(d/p))).im:ZMod q)=0
    rw [← im,id,QuadraticAlgebra.im_one]
  intro i pos lt div
  have r : f (u^i) = (((u^i).re:ℤ):R) := by
    change (((u^i).re:ℤ):R) + (((u^i).im:ℤ):R)*w = _
    obtain ⟨z, hz⟩ := div
    rw [show (u^i).im = (q:ℤ)*z from hz,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero R q]
    simp
  have n : (u^i).norm = 1 := by
    clear * - i u
    induction i with
    | zero => rw [pow_zero,Zsqrtd.norm_one]
    | succ i ih => rw [pow_succ,Zsqrtd.norm_mul,ih]; decide
  rw [Zsqrtd.norm_def] at n
  have sq : (f u ^ 2)^i = 1 := by
    rw [pow_right_comm,← map_pow,r]
    have hn := congrArg (fun z : ℤ => (z:R)) n
    obtain ⟨z,hz⟩ := div
    rw [show (u^i).im = (q:ℤ)*z from hz] at hn
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero R q] at hn
    simpa [pow_two] using hn
  have dv := orderOf_dvd_of_pow_eq_one sq
  rw [ord] at dv
  exact (not_le_of_gt lt) (Nat.le_of_dvd pos dv)

theorem primePassesOrderTest (q d : ℕ) (qp : q.Prime) (dp : d.Prime)
    (large : 3<q) :
    ∀ p ∈ d.primeFactors, ¬(q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im := by
  intro p hp
  rw [dp.primeFactors,Finset.mem_singleton] at hp
  rw [hp,Nat.div_self dp.pos,mul_one]
  change ¬ (q:ℤ) ∣ ((12:ℕ):ℤ)
  rw [Int.ofNat_dvd,show 12=2*2*3 by decide,qp.dvd_mul,qp.dvd_mul]
  rintro ((h|h)|h)
  · exact (Nat.le_of_dvd (by decide) h).not_gt (by omega)
  · exact (Nat.le_of_dvd (by decide) h).not_gt (by omega)
  · exact (Nat.le_of_dvd (by decide) h).not_gt large

/-- A mixed seed with prescribed ordinary sum S. -/
def SectionSeed (n S : ℤ) : Prop :=
  ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ S=a+b+c+d ∧
    0<a+b ∧ c+d<0 ∧ b≤a ∧ d≤c ∧ 0<a-b+(c-d)

theorem SectionSeed.start {n S : ℤ} (h : SectionSeed n S) : Start n := by
  obtain ⟨a,b,c,d,eq,_,p,q,r⟩ := h
  exact ⟨a,b,c,d,eq,p,q,r⟩

theorem SectionSeed.flip {n S : ℤ} (h : SectionSeed n S) : SectionSeed (-n) (-S) := by
  obtain ⟨a,b,c,d,eq,s,p,q,hb,hd,ne⟩ := h
  exact ⟨-d,-c,-b,-a,by rw [eq]; ring,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem SectionSeed.double {n S : ℤ} (h : SectionSeed n S) : SectionSeed (8*n) (2*S) := by
  obtain ⟨a,b,c,d,eq,s,p,q,hb,hd,ne⟩ := h
  exact ⟨2*a,2*b,2*c,2*d,by rw [eq]; ring,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem fromPairs {a b c d n S : ℤ} (hs : S=a+b+c+d) (h : 0<a+b) (k : c+d<0)
    (ne : a≠b ∨ c≠d) (eq : n=a^3+b^3+c^3+d^3) : SectionSeed n S := by
  refine ⟨max a b,min a b,max c d,min c d,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  rcases le_total a b with ha|ha <;> rcases le_total c d with hc|hc <;>
    simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,ha,hc] <;> rw [eq] <;> ring

theorem pairedCubes (n s v x y : ℤ) (par : s%2=x%2) (ns : s<0) (pv : 0<v)
    (ne : x≠0 ∨ y≠0) (eq : 4*n=s^3+27*s*x^2+8*v*(v^2+27*y^2)) :
    SectionSeed n (s+2*v) := by
  let a := (s+3*x)/2
  let b := (s-3*x)/2
  have ha : 2*a=s+3*x := by unfold a; omega
  have hb : 2*b=s-3*x := by unfold b; omega
  apply fromPairs (a:=v+3*y) (b:=v-3*y) (c:=a) (d:=b) (by omega) (by omega) (by omega) (by omega)
  apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
  rw [show 8*((v+3*y)^3+(v-3*y)^3+a^3+b^3) =
      (2*a)^3+(2*b)^3+8*((v+3*y)^3+(v-3*y)^3) by ring,ha,hb]
  linear_combination 2*eq

private theorem firstNonzero (P q : ℕ) (x y : ℤ) (sq : (P:ZMod q) ≠ 0)
    (eq : (P:ℤ)=x^2-2*((q:ℤ)*y)^2) : x≠0 := by
  have hP : 0<P := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.cast_zero] at sq; contradiction)
  have hp : (0:ℤ)<P := by exact_mod_cast hP
  intro hx
  rw [hx] at eq
  nlinarith only [hp,eq,sq_nonneg ((q:ℤ)*y)]

theorem siftedRotation (q d P : ℕ) (pq : q.Prime)
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (sq : IsSquare (P:ZMod q) ∧ (P:ZMod q) ≠ 0)
    (period : ∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im)
    (sieve : ∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P)) :
    ∃ x y : ℤ, (P:ℤ)=x^2-2*((q:ℤ)*y)^2 := by
  let _ : Fact q.Prime := ⟨pq⟩
  obtain ⟨x,y,e⟩ := norm_of_even (N := (P:ℤ)) (by simpa only [Int.natAbs_natCast] using sieve)
  have h : IsSquare ((P:ℤ):ZMod q) ∧ ((P:ℤ):ZMod q)≠0 := by simpa only [Int.cast_natCast] using sq
  rw [e] at h
  obtain ⟨⟨z,_,u,⟨t,ht⟩⟩,_⟩ := rotation q d size (factorCycle q d period size) x y h.1 h.2
  exact ⟨z,t,by rw [e,u,ht]⟩

theorem oddOrFour (t k q d P : ℕ) (pq : q.Prime)
    (type : t%2=1 ∧ k=4 ∨ t%4=2 ∧ k=1)
    (eq : 8*t^2*q^6=t^2+k+27*P)
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (sq : IsSquare (P:ZMod q) ∧ (P:ZMod q) ≠ 0)
    (period : ∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im)
    (sieve : ∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P)) :
    let n := if k=4 then (t:ℤ) else 2*t
    SectionSeed n (-n+2*(n*q^2)) := by
  have r8 : (t^2+k)%8=5 := by
    rw [Nat.add_mod,pow_two,Nat.mul_mod t t]
    rcases type with ⟨odd,rfl⟩ | ⟨ev,rfl⟩
    · rcases show t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 by omega with h|h|h|h <;> rw [h]
    · rcases show t%8=2 ∨ t%8=6 by omega with h|h <;> rw [h]
  have rp : P%8=1 := by
    rw [mul_assoc] at eq
    omega
  obtain ⟨x,y,e⟩ := siftedRotation q d P pq size sq period sieve
  have nx := firstNonzero P q x y sq.2 e
  have hq : (0:ℤ)<q := by exact_mod_cast pq.pos
  have ht : (0:ℤ)<t := by omega
  have E : 8*(t:ℤ)^2*q^6=(t:ℤ)^2+k+27*P := by exact_mod_cast eq
  rw [e] at E
  rcases type with ⟨odd,rfl⟩ | ⟨ev,rfl⟩
  · have par : x%2=1 ∧ y%2=0 := by
      have tab : ∀ a b : Fin 8, ((a.val:ℤ)^2-2*(b.val:ℤ)^2)%8=1 →
          (a.val:ℤ)%2=1 ∧ (b.val:ℤ)%2=0 := by decide
      let z := (q:ℤ)*y
      have m : ((x%8)^2-2*(z%8)^2)%8=1 := by
        have h : (x^2-2*z^2)%8=1 := by unfold z; rw [← e]; omega
        rw [← h]
        simp only [pow_two, Int.mul_emod, Int.sub_emod, Int.emod_emod]
      have g := tab ⟨(x%8).toNat,by omega⟩ ⟨(z%8).toNat,by omega⟩
      simp only [Int.toNat_of_nonneg (by omega : 0 ≤ x%8),
        Int.toNat_of_nonneg (by omega : 0 ≤ z%8)] at g
      specialize g m
      have even : z%2=0 := by omega
      unfold z at even
      rw [Int.mul_emod,show (q:ℤ)%2=1 by omega,one_mul] at even
      omega
    norm_num at E ⊢
    apply pairedCubes t (-t) (t*q^2) x (y/2) (by omega) (by omega) (by positivity) (.inl nx)
    rw [← show 2*(y/2)=y by omega] at E
    linear_combination -(t:ℤ)*E
  · norm_num at E ⊢
    apply pairedCubes (2*t) (-(2*t)) (2*t*q^2) (2*x) y (by omega) (by omega) (by positivity) (.inl (by omega))
    linear_combination -8*(t:ℤ)*E

theorem twiceOdd (t q d P : ℕ) (pq : q.Prime)
    (odd : t%2=1) (eq : t^2*q^6=8*t^2-1+54*P)
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (sq : IsSquare (P:ZMod q) ∧ (P:ZMod q) ≠ 0)
    (period : ∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im)
    (sieve : ∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P)) :
    SectionSeed (2*(t:ℤ)) (-(2*(t:ℤ)*q^2)+2*(2*(t:ℤ))) := by
  have pos : 1≤8*t^2 := by
    have ht : 0<t := by omega
    nlinarith
  obtain ⟨x,y,e⟩ := siftedRotation q d P pq size sq period sieve
  have nx := firstNonzero P q x y sq.2 e
  have hq : (0:ℤ)<q := by exact_mod_cast pq.pos
  have ht : (0:ℤ)<t := by omega
  have E : (t:ℤ)^2*q^6=8*(t:ℤ)^2-1+54*P := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub pos,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add] using
      congrArg (fun z : ℕ => (z:ℤ)) eq
  rw [e] at E
  apply pairedCubes (2*t) (-(2*t*q^2)) (2*t) (4*y) x (by ring_nf; omega) (by simp only [neg_lt_zero]; positivity) (by omega) (.inr nx)
  linear_combination 8*(t:ℤ)*E

-- For odd inputs and inputs congruent to 4 modulo 8.
def H1 : Prop :=
  ∀ t k : ℕ, (((t%9=4 ∨ t%9=5) ∧ t%2=1 ∧ k=4) ∨
      ((t%9=2 ∨ t%9=7) ∧ t%4=2 ∧ k=1)) →
    ∃ q d P : ℕ, q.Prime ∧ 8*t^2*q^6=t^2+k+27*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

-- For twice an odd number.
def H2 : Prop :=
  ∀ t : ℕ, (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

theorem positiveFromPatterns (first : H1) (second : H2) (n : ℕ) (res : n%9=4 ∨ n%9=5) :
    Start (n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases odd : n%2=1
    · obtain ⟨q,d,P,pq,e,size,sq,period,sieve⟩ := first n 4 (.inl ⟨res,odd,rfl⟩)
      simpa using SectionSeed.start (oddOrFour n 4 q d P pq (.inl ⟨odd,rfl⟩) e size sq period sieve)
    by_cases cube : n%8=0
    · obtain ⟨a,b,c,d,e,hu,hv,ha,hc,gap⟩ := ih (n/8) (by omega) (by omega)
      refine ⟨2*a,2*b,2*c,2*d,?_,by omega,by omega,by omega,by omega,by omega⟩
      rw [show (n:ℤ)=8*((n/8:ℕ):ℤ) by omega,e]
      ring
    let t := n/2
    have et : (n:ℤ)=2*(t:ℤ) := by unfold t; omega
    have rt : t%9=2 ∨ t%9=7 := by unfold t; omega
    rw [et]
    by_cases twice : t%2=1
    · obtain ⟨q,d,P,pq,e,size,sq,period,sieve⟩ := second t rt twice
      exact (twiceOdd t q d P pq twice e size sq period sieve).start
    · have h : t%4=2 := by unfold t at *; omega
      obtain ⟨q,d,P,pq,e,size,sq,period,sieve⟩ := first t 1 (.inr ⟨rt,h,rfl⟩)
      simpa using SectionSeed.start (oddOrFour t 1 q d P pq (.inr ⟨h,rfl⟩) e size sq period sieve)

theorem main : H1 → H2 → ∀ n : ℤ, (n%9=4 ∨ n%9=5) → Start n := by
  intro first second n res
  rcases le_total 0 n with pos|neg
  · have e : n=(n.toNat:ℤ) := by omega
    rw [e]
    exact positiveFromPatterns first second _ (by omega)
  · have h := flip (positiveFromPatterns first second (-n).toNat (by omega))
    rwa [show -((-n).toNat:ℤ)=n by omega] at h

private theorem removeSquare (q : ℕ) [Fact q.Prime] (P x t : ℤ)
    (eq : (P:ZMod q)*(t:ZMod q)^2 = (x:ZMod q)) (jac : jacobiSym x q = 1) :
    IsSquare (P:ZMod q) ∧ (P:ZMod q) ≠ 0 := by
  have sq := ZMod.isSquare_of_jacobiSym_eq_one jac
  have nz : (x:ZMod q) ≠ 0 := by
    intro zero
    rw [← jacobiSym.legendreSym.to_jacobiSym,(legendreSym.eq_zero_iff q x).mpr zero] at jac
    contradiction
  rw [← eq] at sq nz
  have key := sq.div (IsSquare.sq (t:ZMod q))
  rw [mul_div_cancel_right₀ _ (right_ne_zero_of_mul nz)] at key
  exact ⟨key,left_ne_zero_of_mul nz⟩

-- For q = 13 mod 24 and q = 1 mod b, both -3 and b are squares.
theorem squarePlus (a b q P : ℕ) [Fact q.Prime] (b4 : b%4=1)
    (r : q%24=13) (cong : (q:ℤ) ≡ 1 [ZMOD b])
    (eq : a*q^6 = b + 27*P) :
    IsSquare ((P:ℤ):ZMod q) ∧ ((P:ℤ):ZMod q) ≠ 0 := by
  apply removeSquare q P (-3*b) 9
  · have e := congrArg (fun n : ℕ => (n:ZMod q)) eq
    push_cast at e ⊢
    rw [ZMod.natCast_self] at e
    norm_num at e
    linear_combination -3*e
  · have odd : Odd q := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.mul_left,
      jacobiSym.quadratic_reciprocity_one_mod_four b4 odd,
      jacobiSym.mod_left' cong, jacobiSym.one_left, mul_one,
      jacobiSym.mod_right (-3) odd]
    rw [show q%(4*Int.natAbs (-3)) = 1 by norm_num; omega]
    norm_num

-- For the second form use q = -4 or 4 modulo b, respectively.
-- Here b = 3 modulo 4 and its symbol is -1 in either case.
theorem squareMinus (a b q P : ℕ) [Fact q.Prime] (b4 : b%4=3)
    (r : (q%24=13 ∧ (q:ℤ) ≡ -4 [ZMOD b]) ∨ (q%24=23 ∧ (q:ℤ) ≡ 4 [ZMOD b]))
    (eq : a*q^6 = b + 54*P) :
    IsSquare ((P:ℤ):ZMod q) ∧ ((P:ℤ):ZMod q) ≠ 0 := by
  apply removeSquare q P (-6*b) 18
  · have e := congrArg (fun n : ℕ => (n:ZMod q)) eq
    push_cast at e ⊢
    rw [ZMod.natCast_self] at e
    norm_num at e
    linear_combination -6*e
  · have bo : Odd b := Nat.odd_iff.mpr (by omega)
    have odd : Odd q := Nat.odd_iff.mpr (by omega)
    have four : jacobiSym 4 b = 1 := by
      rw [show (4:ℤ)=2^2 by decide]
      apply jacobiSym.sq_one'
      change Nat.gcd 2 b = 1
      rw [Nat.gcd_rec,show b%2=1 by omega]
      rfl
    rw [jacobiSym.mul_left, jacobiSym.mod_right (-6) odd]
    rcases r with ⟨r,c⟩|⟨r,c⟩
    · rw [show q%(4*Int.natAbs (-6))=13 by exact r,
          jacobiSym.quadratic_reciprocity_one_mod_four' bo (by omega : q%4=1),
          jacobiSym.mod_left' c,show (-4:ℤ)=-1*4 by decide,jacobiSym.mul_left,four,
          jacobiSym.at_neg_one bo,ZMod.χ₄_nat_three_mod_four b4]
      norm_num
    · rw [show q%(4*Int.natAbs (-6))=23 by exact r,
          jacobiSym.quadratic_reciprocity_three_mod_four b4 (by omega : q%4=3),
          jacobiSym.mod_left' c, four]
      norm_num

section Binomial

open Polynomial AdjoinRoot

-- For reduced positive fractions, a square must have square numerator and
-- denominator, and a cube must have a cube denominator.
theorem ratioTest (a b : ℕ) (ha : 0<a) (cop : a.Coprime b)
    (sq : (∀ m : ℕ, m^2≠a) ∨ (∀ m : ℕ, m^2≠b))
    (cu : a%9=2 ∨ a%9=4 ∨ a%9=5) :
    (∀ x : ℚ, x^2 ≠ (b:ℚ)/a) ∧ (∀ x : ℚ, x^3 ≠ (b:ℚ)/a) := by
  have h : (0:ℤ) < a := by omega
  have c : (b:ℤ).natAbs.Coprime (a:ℤ).natAbs := cop.symm
  have den := Rat.den_div_eq_of_coprime h c
  have num := Rat.num_div_eq_of_coprime h c
  push_cast at den num
  constructor
  · intro x e
    rw [← e,Rat.den_pow] at den
    rw [← e,Rat.num_pow] at num
    rcases sq with sa|sb
    · exact sa x.den (by omega)
    · apply sb x.num.natAbs
      simpa [Int.natAbs_pow] using congrArg Int.natAbs num
  · intro x e
    rw [← e,Rat.den_pow] at den
    have g : x.den^3=a := by omega
    have r := (Nat.mod_modEq x.den 9).pow 3
    change (x.den%9)^3%9=x.den^3%9 at r
    rw [g] at r
    have tab : ∀ m : Fin 9, m.val^3%9=0 ∨ m.val^3%9=1 ∨ m.val^3%9=8 := by decide
    have t := tab ⟨x.den%9,by omega⟩
    dsimp only at t
    omega

-- A norm argument for a sextic binomial after an affine substitution.
-- If a factor has degree e, the norm of the substituted root raised to the
-- sixth power equals r^e. Therefore 2 and 3 must both divide e.
theorem degreeSix (f g : ℚ[X]) (a D r : ℚ) (nz : a≠0)
    (deg : f.natDegree=6) (form : C D*f=C a*(g^6-C r))
    (no : (∀ x : ℚ, x^2≠r) ∧ (∀ x : ℚ, x^3≠r)) :
    Irreducible f := by
  have pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have nu : ¬ IsUnit f := by rw [isUnit_iff_degree_eq_zero]; exact ne_of_gt pos
  have z : f≠0 := by intro e; simp [e] at deg
  obtain ⟨p,irr,dv⟩ := WfDvdMonoid.exists_irreducible_factor nu z
  let t := eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) g
  have key : (Algebra.norm ℚ t)^6 = r^p.natDegree := by
    have dv' : p ∣ C a * (g^6-C r) := by rw [← form]; exact dvd_mul_of_dvd_right dv _
    have unit : IsUnit (C a : ℚ[X]) := (isUnit_iff_ne_zero.mpr nz).map C
    have dvd : p ∣ g^6-C r := (unit.dvd_mul_left).mp dv'
    have ep := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ dvd (AdjoinRoot.eval₂_root p)
    rw [eval₂_sub,eval₂_pow,eval₂_C,sub_eq_zero] at ep
    unfold t
    rw [← map_pow,ep,← AdjoinRoot.algebraMap_eq,Algebra.norm_algebraMap,
      (powerBasis irr.ne_zero).finrank,powerBasis_dim irr.ne_zero]
  have even : 2 ∣ p.natDegree := by
    by_contra h
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
    exact no.1 _ ((pow_mem_range_pow_of_coprime cop r).mp
      ⟨(Algebra.norm ℚ t)^3,by dsimp only; rw [← pow_mul]; exact key⟩).choose_spec
  have three : 3 ∣ p.natDegree := by
    by_contra h
    have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr h).symm
    exact no.2 _ ((pow_mem_range_pow_of_coprime cop r).mp
      ⟨(Algebra.norm ℚ t)^2,by dsimp only; rw [← pow_mul]; exact key⟩).choose_spec
  have low := natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible irr)
  exact (associated_of_dvd_of_natDegree_le dv z (by omega)).irreducible irr

end Binomial

-- For a ≡ b ≠ 0 modulo 9, with 3 not dividing a, there is an r ≡ 1 mod 3
-- such that a r^6 - b has exactly three factors of 3.
set_option maxHeartbeats 1000000 in
private theorem sixthResidue (a b : ℕ) (eq : a%9=b%9) (nz : b%3≠0) :
    ∃ r : ℕ, r%3=1 ∧ r<81 ∧ a*r^6 ≡ b+27 [MOD 81] := by
  have tab : ∀ x y : Fin 81, x.val%9=y.val%9 → y.val%3≠0 →
      ∃ i : Fin 9, x.val*(1+3*i.val)^6%81=(y.val+27)%81 := by decide +kernel
  obtain ⟨i,h⟩ := tab ⟨a%81,by omega⟩ ⟨b%81,by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨1+3*i.val,by omega,by omega,?_⟩
  exact (((Nat.mod_modEq a 81).mul_right _).symm.trans h).trans
    ((Nat.mod_modEq b 81).add_right 27)

theorem startProgression (a b c : ℕ) (v : ℤ) (eq : a%9=b%9) (nz : b%3≠0)
    (bo : b%2=1) (cc : c=13 ∨ c=23) :
    ∃ r : ℕ, r%24=c ∧ (r:ℤ) ≡ v [ZMOD b] ∧ a*r^6 ≡ b+27 [MOD 81] := by
  obtain ⟨z,hz,lt,ez⟩ := sixthResidue a b eq nz
  obtain ⟨w,hw,ew⟩ : ∃ w : ℕ, w%3=c%3 ∧ a*w^6 ≡ b+27 [MOD 81] := by
    rcases cc with rfl|rfl
    · exact ⟨z,hz,ez⟩
    · refine ⟨81-z,by omega,?_⟩
      have h : ((81-z:ℕ):ℤ) ≡ -(z:ℤ) [ZMOD 81] := by unfold Int.ModEq; omega
      have u := h.pow 6
      rw [show (-(z:ℤ))^6=(z:ℤ)^6 by ring] at u
      have e : (81-z)^6 ≡ z^6 [MOD 81] := by
        rw [← Int.natCast_modEq_iff,Nat.cast_pow,Nat.cast_pow]
        exact u
      exact (e.mul_left a).trans ez
  obtain ⟨u,h₁,h₂⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 8 81) c w
  have co : Nat.Coprime 648 b := by
    have two := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr bo)
    have three := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣b)
    exact (two.pow_left 3).mul_left (three.pow_left 4)
  obtain ⟨r,h₃,h₄⟩ := Nat.chineseRemainder co u (v%b).toNat
  have eight := (Nat.ModEq.of_dvd (by decide : 8 ∣ 648) h₃).trans h₁
  have mod81 := (Nat.ModEq.of_dvd (by decide : 81 ∣ 648) h₃).trans h₂
  refine ⟨r,?_,?_,((mod81.pow 6).mul_left a).trans ew⟩
  · unfold Nat.ModEq at mod81 eight
    omega
  · rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at h₄
    unfold Int.ModEq at h₄ ⊢
    rwa [Int.emod_emod] at h₄

-- Away from 2 and 3, at any prime p not dividing b, the variable q can be
-- set to s or 2s. The two sixth powers differ by 63. Only p=7 needs a
-- separate check. At a divisor of b the fixed class v already works.
theorem regularPoint (p a b r : ℕ) (s v : ℤ) [Fact p.Prime] (large : 3<p)
    (cop : a.Coprime b) (seven : a%7≠b%7)
    (cong : (r:ℤ) ≡ v [ZMOD b]) (sv : s=1 ∧ (v=1 ∨ v= -4) ∨ s= -1 ∧ v=4) :
    ∃ x : ZMod p, let q := 648*(b:ZMod p)*x+r; q≠0 ∧ q+(s:ZMod p)≠0 ∧ (a:ZMod p)*q^6≠b := by
  have two : (2:ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have three : (3:ZMod p) ≠ 0 := by
    have h : ¬p∣3 := fun d => (Nat.le_of_dvd (by decide) d).not_gt large
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have four : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact pow_ne_zero _ two
  by_cases hb : (b:ZMod p)=0
  · have db := (ZMod.natCast_eq_zero_iff b p).mp hb
    have ha : (a:ZMod p)≠0 := by
      intro e
      have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp e) db
      rw [cop.gcd_eq_one] at d
      have := Nat.eq_one_of_dvd_one d
      omega
    have eq : (r:ZMod p) = (v:ZMod p) := by
      have h := (ZMod.intCast_eq_intCast_iff r v p).mpr (cong.of_dvd (Int.ofNat_dvd.mpr db))
      simpa only [Int.cast_natCast] using h
    have nz : (v:ZMod p) ≠ 0 ∧ (v:ZMod p)+(s:ZMod p)≠0 := by
      rcases sv with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
      · norm_num; exact two
      · push_cast
        rw [show (-(4:ZMod p))+1= -3 by ring]
        exact ⟨neg_ne_zero.mpr four,neg_ne_zero.mpr three⟩
      · push_cast
        rw [show (4:ZMod p)+ -1=3 by ring]
        exact ⟨four,three⟩
    refine ⟨0,?_⟩
    simpa only [mul_zero,zero_add,eq,hb] using
      And.intro nz.1 (And.intro nz.2 (mul_ne_zero ha (pow_ne_zero 6 nz.1)))
  have modnz : 648*(b:ZMod p)≠0 := by
    rw [show (648:ZMod p)=2^3*3^4 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)) hb
  have linear (y : ZMod p) :
      648*(b:ZMod p)*((y-r)/(648*b))+r = y := by
    rw [mul_div_cancel₀ _ modnz,sub_add_cancel]
  have unit : (s:ZMod p) ≠ 0 ∧ (s:ZMod p)^6=1 := by
    rcases sv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  by_cases ab : (a:ZMod p)=b
  · have ne7 : p≠7 := by
      rintro rfl
      exact seven ((ZMod.natCast_eq_natCast_iff a b 7).mp ab)
    have z7 : (7:ZMod p)≠0 := by
      have np : ¬p∣7 := fun d => ne7 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
        (by decide : Nat.Prime 7)).mp d)
      simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 7 p).mp np
    refine ⟨(2*s-r)/(648*b),?_⟩
    dsimp only
    rw [linear,show 2*(s:ZMod p)+s=3*s by ring]
    refine ⟨mul_ne_zero two unit.1,mul_ne_zero three unit.1,?_⟩
    rw [ab,mul_pow,unit.2]
    intro e
    have nn := mul_ne_zero hb (mul_ne_zero (pow_ne_zero 2 three) z7)
    apply nn
    linear_combination e
  · refine ⟨((s:ZMod p)-r)/(648*b),?_⟩
    dsimp only
    rw [linear,unit.2,mul_one,← two_mul]
    exact ⟨unit.1,mul_ne_zero two unit.1,ab⟩

open Polynomial

private theorem dyadicClass (a b c D q : ℕ) (r : q%24=c)
    (data : (D=27 ∧ a%8=0 ∧ b%8=5) ∨
      (D=54 ∧ b%16=7 ∧ ((a%16=9 ∧ c=13) ∨ (a%16=1 ∧ c=23)))) :
    (D=27 ∧ ((a:ℤ)*q^6-b)%8=3) ∨ (D=54 ∧ ((a:ℤ)*q^6-b)%16=10) := by
  rcases data with ⟨rfl,r₁,r₂⟩ | ⟨rfl,r₂,alt⟩
  · left
    rw [Int.sub_emod,Int.mul_emod,show (a:ℤ)%8=0 by omega,zero_mul]; omega
  · right
    have eq : (q:ℤ)^6%16=((q:ℤ)%16)^6%16 := by
      have k : (q:ℤ) ≡ (q:ℤ)%16 [ZMOD 16] := by unfold Int.ModEq; rw [Int.emod_emod]
      exact k.pow 6
    rw [Int.sub_emod,Int.mul_emod,eq,show (b:ℤ)%16=7 by omega]
    rcases alt with ⟨h,rfl⟩|⟨h,rfl⟩
    · rw [show (a:ℤ)%16=9 by omega]
      rcases show (q:ℤ)%16=5 ∨ (q:ℤ)%16=13 by omega with u|u <;> rw [u] <;> decide
    · rw [show (a:ℤ)%16=1 by omega]
      rcases show (q:ℤ)%16=7 ∨ (q:ℤ)%16=15 by omega with u|u <;> rw [u] <;> decide

theorem dyadicValue (a b c D q : ℕ) (P : ℤ) (r : q%24=c)
    (data : (D=27 ∧ a%8=0 ∧ b%8=5) ∨
      (D=54 ∧ b%16=7 ∧ ((a%16=9 ∧ c=13) ∨ (a%16=1 ∧ c=23))))
    (eq : (a:ℤ)*q^6-b=D*P) : (D=27 ∧ P%8=1) ∨ (D=54 ∧ P%8=7) := by
  have cls := dyadicClass a b c D q r data
  rcases cls with ⟨rfl,h⟩|⟨rfl,h⟩ <;> norm_num at eq <;> omega

theorem integralStart (a b c D r : ℕ) (rc : r%24=c) (h : a*r^6 ≡ b+27 [MOD 81])
    (data : (D=27 ∧ a%8=0 ∧ b%8=5) ∨
      (D=54 ∧ b%16=7 ∧ ((a%16=9 ∧ c=13) ∨ (a%16=1 ∧ c=23)))) :
    (D:ℤ) ∣ (a:ℤ)*r^6-b := by
  have cls := dyadicClass a b c D r rc data
  have u := Int.natCast_modEq_iff.mpr h
  unfold Int.ModEq at u
  push_cast at u
  rcases cls with ⟨rfl,h⟩|⟨rfl,h⟩ <;> norm_num <;> omega

theorem noPrime (a b c D r : ℕ) (s v : ℤ)
    (cop : a.Coprime b) (seven : a%7≠b%7) (rc : r%24=c)
    (cong : (r:ℤ) ≡ v [ZMOD b]) (h : a*r^6 ≡ b+27 [MOD 81])
    (data : (D=27 ∧ a%8=0 ∧ b%8=5) ∨
      (D=54 ∧ b%16=7 ∧ ((a%16=9 ∧ c=13) ∨ (a%16=1 ∧ c=23))))
    (choice : (c=13 ∧ s=1 ∧ (v=1 ∨ v= -4)) ∨ (c=23 ∧ s= -1 ∧ v=4))
    (Q G F : ℤ[X]) (hq : Q=C (648*(b:ℤ))*X+C (r:ℤ))
    (hg : Q+C s=C 2*G) (hf : C (a:ℤ)*Q^6-C (b:ℤ)=C (D:ℤ)*F) :
    ∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) Q * eval (x:ℤ) G * eval (x:ℤ) F := by
  intro p pp
  have prime := Nat.prime_iff_prime_int.mp pp
  have L (x : ℕ) : Q.eval (x:ℤ)+s=2*G.eval (x:ℤ) := by
    simpa only [eval_add,eval_C,eval_mul] using congrArg (eval (x:ℤ)) hg
  have S (x : ℕ) : (a:ℤ)*(Q.eval (x:ℤ))^6-b=D*F.eval (x:ℤ) := by
    simpa only [eval_sub,eval_C,eval_mul,eval_pow] using congrArg (eval (x:ℤ)) hf
  by_cases small : p≤3
  · refine ⟨0,?_⟩
    have zero : Q.eval (0:ℤ)=r := by rw [hq,eval_add,eval_C,eval_mul,eval_X,mul_zero,zero_add]
    have l := L 0
    have e := S 0
    simp only [Nat.cast_zero,zero] at l e ⊢
    have u := Int.natCast_modEq_iff.mpr h
    unfold Int.ModEq at u
    push_cast at u
    have val := dyadicValue a b c D r (F.eval 0) rc data e
    rw [prime.dvd_mul,prime.dvd_mul]
    have po := pp.one_lt
    rcases val with ⟨rfl,x⟩|⟨rfl,x⟩ <;> norm_num at e <;>
      rcases show p=2 ∨ p=3 by omega with rfl|rfl <;> norm_num <;> omega
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,hx⟩ := regularPoint p a b r s v (by omega) cop seven cong (by tauto)
  let y := x.val
  have qx : ((eval (y:ℤ) Q : ℤ):ZMod p)=648*(b:ZMod p)*x+r := by
    rw [hq,eval_add,eval_C,eval_mul,eval_X,eval_C]
    push_cast
    simp [y]
  dsimp only at hx
  rw [← qx] at hx
  have l := congrArg (fun a : ℤ => (a:ZMod p)) (L y)
  have e := congrArg (fun a : ℤ => (a:ZMod p)) (S y)
  push_cast at l e
  refine ⟨y,?_⟩
  rw [prime.dvd_mul,prime.dvd_mul,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ((bad|bad)|bad)
  · exact hx.1 bad
  · exact hx.2.1 (by rw [l,bad,mul_zero])
  · exact hx.2.2 (sub_eq_zero.mp (by rw [e,bad,mul_zero]))

theorem makeTriple (a b D r : ℕ) (s : ℤ) (even : 2 ∣ (r:ℤ)+s)
    (Dval : D=27 ∨ D=54) (div : (D:ℤ) ∣ (a:ℤ)*r^6-b) :
    ∃ Q G F : ℤ[X], Q=C (648*(b:ℤ))*X+C (r:ℤ) ∧ Q+C s=C 2*G ∧
      C (a:ℤ)*Q^6-C (b:ℤ)=C (D:ℤ)*F := by
  let Q : ℤ[X] := C (648*(b:ℤ))*X+C (r:ℤ)
  have two : (C 2 : ℤ[X]) ∣ Q+C s := by
    unfold Q
    rw [add_assoc,← map_add]
    apply dvd_add _ (map_dvd C even)
    apply dvd_mul_of_dvd_left
    exact map_dvd C (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 648) _)
  have h : C (D:ℤ) ∣ Q-C (r:ℤ) := by
    unfold Q
    rw [add_sub_cancel_right]
    apply dvd_mul_of_dvd_left
    exact map_dvd C (dvd_mul_of_dvd_left (by rcases Dval with rfl|rfl <;> decide : (D:ℤ)∣648) _)
  have big : C (D:ℤ) ∣ C (a:ℤ)*Q^6-C (b:ℤ) := by
    have e := map_dvd (C : ℤ →+* ℤ[X]) div
    rw [map_sub,map_mul,map_pow] at e
    have u := dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow _ _ 6)) (C (a:ℤ))
    rw [show C (a:ℤ)*Q^6-C (b:ℤ)=C (a:ℤ)*(Q^6-C (r:ℤ)^6)+
        (C (a:ℤ)*C (r:ℤ)^6-C (b:ℤ)) by ring]
    exact dvd_add u e
  obtain ⟨G,eg⟩ := two
  obtain ⟨F,ef⟩ := big
  exact ⟨Q,G,F,rfl,eg,ef⟩

theorem shapeTriple (a b D r : ℕ) (s : ℤ) (ha : 0<a) (hb : 0<b) (hd : 0<D)
    (cop : a.Coprime b)
    (sq : (∀ m : ℕ, m^2≠a) ∨ (∀ m : ℕ, m^2≠b))
    (cu : a%9=2 ∨ a%9=4 ∨ a%9=5)
    (Q G F : ℤ[X]) (hq : Q=C (648*(b:ℤ))*X+C (r:ℤ))
    (hg : Q+C s=C 2*G) (hf : C (a:ℤ)*Q^6-C (b:ℤ)=C (D:ℤ)*F) :
    0<Q.leadingCoeff ∧ 0<G.leadingCoeff ∧ 0<F.leadingCoeff ∧
    Irreducible (Q.map (Int.castRingHom ℚ)) ∧
    Irreducible (G.map (Int.castRingHom ℚ)) ∧
    Irreducible (F.map (Int.castRingHom ℚ)) ∧
    Q.natDegree=1 ∧ G.natDegree=1 ∧ F.natDegree=6 := by
  have na : (a:ℤ)≠0 := by omega
  have nd : (D:ℤ)≠0 := by omega
  have nr : 648*(b:ℤ)≠0 := by omega
  have dq : Q.natDegree=1 := by rw [hq,natDegree_add_C,natDegree_C_mul_X _ nr]
  have dg := congrArg natDegree hg
  rw [natDegree_add_C,dq,natDegree_C_mul (by decide : (2:ℤ)≠0)] at dg
  have df := congrArg natDegree hf
  rw [natDegree_sub_C,natDegree_C_mul na,natDegree_pow,dq,Nat.mul_one,natDegree_C_mul nd] at df
  have lq : 0 < Q.leadingCoeff := by
    have lo : (C (r:ℤ)).degree < (C (648*(b:ℤ))*X).degree :=
      lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp
        (by rw [natDegree_C_mul_X _ nr]; decide))
    rw [hq,leadingCoeff_add_of_degree_lt' lo,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X]
    omega
  have lg := congrArg leadingCoeff hg
  have lf := congrArg leadingCoeff hf
  have h₁ : (C s).degree < Q.degree :=
    lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (by omega))
  have h₂ : (C (b:ℤ)).degree < (C (a:ℤ)*Q^6).degree :=
    lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp
      (by rw [natDegree_C_mul na,natDegree_pow,dq]; decide))
  rw [leadingCoeff_add_of_degree_lt' h₁,leadingCoeff_mul,leadingCoeff_C] at lg
  rw [leadingCoeff_sub_of_degree_lt h₂,leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_pow,leadingCoeff_mul,leadingCoeff_C] at lf
  have pf : 0 < F.leadingCoeff := by
    have pos : 0 < (D:ℤ)*F.leadingCoeff := by rw [← lf]; positivity
    exact pos_of_mul_pos_right pos (by omega)
  let i := Int.castRingHom ℚ
  have inj : Function.Injective i := Int.cast_injective
  have linear (p : ℤ[X]) (hp : p.natDegree=1) : Irreducible (p.map i) := by
    apply irreducible_of_degree_eq_one
    have deg : (p.map i).natDegree = 1 := (natDegree_map_eq_of_injective inj p).trans hp
    rw [degree_eq_natDegree (by intro e; simp [e] at deg),deg]; rfl
  refine ⟨lq,by omega,pf,linear Q dq,linear G dg.symm,?_,dq,dg.symm,df.symm⟩
  apply degreeSix (F.map i) (Q.map i) (a:ℚ) D ((b:ℚ)/a) (by positivity)
    ((natDegree_map_eq_of_injective inj F).trans df.symm) _ (ratioTest a b ha cop sq cu)
  have e := congrArg (Polynomial.map i) hf
  rw [Polynomial.map_sub, Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C] at e
  simp only [i,Int.coe_castRingHom,Int.cast_natCast] at e ⊢
  rw [← e,mul_sub,← map_mul,mul_div_cancel₀ _ (by positivity : (a:ℚ)≠0)]

section Dirichlet

open Filter

private theorem eventuallyAbove (L : ℕ) (P : ℤ[X]) (deg : 0<P.natDegree) (lead : 0<P.leadingCoeff) :
    ∃ N : ℕ, ∀ x : ℕ, N≤x → (L:ℤ)<eval (x:ℤ) P := by
  let i := Int.castRingHom ℝ
  have inj : Function.Injective i := Int.cast_injective
  have d : 0<(P.map i).degree := by
    rw [← natDegree_pos_iff_degree_pos,natDegree_map_eq_of_injective inj]; exact deg
  have l : 0 ≤ (P.map i).leadingCoeff := by
    rw [leadingCoeff_map_of_injective inj]
    change (0:ℝ) ≤ (P.leadingCoeff:ℝ)
    exact_mod_cast lead.le
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (((P.map i).tendsto_atTop_of_leadingCoeff_nonneg d l).eventually_gt_atTop (L:ℝ))
  obtain ⟨N,hN⟩ := exists_nat_gt a
  refine ⟨N,?_⟩
  intro x le
  have lt : a ≤ i (x:ℤ) := hN.le.trans (by simp only [i,Int.coe_castRingHom]; exact_mod_cast le)
  have e := ha _ lt
  rw [eval_map,eval₂_at_apply] at e
  simp only [i,Int.coe_castRingHom] at e
  exact_mod_cast e

private theorem linearProgression (Q : ℤ[X]) (deg : Q.natDegree=1)
    (l : 0<Q.leadingCoeff) :
    ∃ A : ℕ, 0<A ∧ ∀ r m j : ℕ,
      eval ((r+m*j:ℕ):ℤ) Q=eval (r:ℤ) Q+((A*m*j:ℕ):ℤ) := by
  refine ⟨Q.leadingCoeff.toNat,by omega,?_⟩
  intro r m j
  have h := Q.as_sum_range_C_mul_X_pow
  rw [deg] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add] at h
  have a : (Q.leadingCoeff.toNat:ℤ)=Q.coeff 1 := by
    rw [Int.toNat_of_nonneg l.le,leadingCoeff,deg]
  push_cast
  rw [a]
  conv_lhs => rw [h,eval_add,eval_mul,eval_C,eval_C,eval_X]
  conv_rhs => lhs; rw [h,eval_add,eval_mul,eval_C,eval_C,eval_X]
  ring

private theorem congruentEval (F : ℤ[X]) (p u v : ℕ) (cong : u ≡ v [MOD p]) :
    ((eval (u:ℤ) F:ℤ):ZMod p) = ((eval (v:ℤ) F:ℤ):ZMod p) := by
  let i := Int.castRingHom (ZMod p)
  have e : i (u:ℤ)=i (v:ℤ) := by
    simp only [i,Int.coe_castRingHom,Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff u v p).mpr cong
  change i (eval (u:ℤ) F) = i (eval (v:ℤ) F)
  rw [← eval₂_at_apply,← eval₂_at_apply,e]

-- Choose one class modulo every small prime, then combine them.
private theorem simultaneous (F : ℤ[X]) (B : ℕ)
    (localOK : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) F) :
    ∃ r : ℕ, ∀ p : ℕ, p.Prime → p≤B → ∀ x : ℕ, x ≡ r [MOD B.factorial] →
      ¬ (p:ℤ) ∣ eval (x:ℤ) F := by
  classical
  choose! w hw using localOK
  let S := (Finset.range (B+1)).filter Nat.Prime
  have mem (p : ℕ) : p∈S ↔ p≤B ∧ p.Prime := by
    simp [S]
  have nz : ∀ i ∈ S, i ≠ 0 := fun i h => ((mem i).mp h).2.ne_zero
  have pair : (S:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro i hi j hj ne
    exact (Nat.coprime_primes ((mem i).mp hi).2 ((mem j).mp hj).2).mpr ne
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset w id S nz pair
  refine ⟨r,?_⟩
  intro p pp small x c
  have eq := (c.of_dvd (pp.dvd_factorial.mpr small)).trans (hr p ((mem p).mpr ⟨small,pp⟩))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,congruentEval F p x (w p) eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hw p pp

-- Dirichlet's theorem gives a prime on a chosen arithmetic progression.
private theorem primeParam (a : ℤ) (M K : ℕ) (pos : 0<M) (cop : IsCoprime a (M:ℤ)) :
    ∃ j q : ℕ, K<j ∧ q.Prime ∧ (q:ℤ)=a+((M*j:ℕ):ℤ) := by
  obtain ⟨q,lt,pq,eq⟩ := Nat.forall_exists_prime_gt_and_zmodEq (a.natAbs+M*K) pos.ne' cop
  obtain ⟨j,e⟩ := Int.modEq_iff_dvd.mp eq.symm
  have lower : (K:ℤ)<j := by
    apply lt_of_mul_lt_mul_left _ (by omega : (0:ℤ)≤M)
    rw [← e,← Nat.cast_mul]
    omega
  exact ⟨j.toNat,q,by omega,pq,by rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega),← e]; ring⟩

-- For every fixed sieve limit L there are arbitrarily large inputs where
-- Q is prime and G and F both lie above L with no factor at most L.
theorem finiteSieve (L : ℕ) :
    ∀ Q G F : ℤ[X], Q.natDegree=1 → G.natDegree=1 → F.natDegree=6 →
      0<Q.leadingCoeff → 0<G.leadingCoeff → 0<F.leadingCoeff →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Irreducible (G.map (Int.castRingHom ℚ)) →
      Irreducible (F.map (Int.castRingHom ℚ)) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) Q * eval (x:ℤ) G * eval (x:ℤ) F) →
      ∀ N : ℕ, ∃ x q d P : ℕ, N ≤ x ∧ q.Prime ∧
        (L<d ∧ ∀ p : ℕ, p.Prime → p≤L → ¬p∣d) ∧
        (L<P ∧ ∀ p : ℕ, p.Prime → p≤L → ¬p∣P) ∧
        eval (x:ℤ) Q = q ∧ eval (x:ℤ) G = d ∧ eval (x:ℤ) F = P := by
  intro Q G F dq dg df lq lg lf _ _ _ adm N
  obtain ⟨A,ha,line⟩ := linearProgression Q dq lq
  obtain ⟨U,hu⟩ := eventuallyAbove L G (by omega) lg
  obtain ⟨V,hv⟩ := eventuallyAbove L F (by omega) lf
  let B := max A L
  let M := B.factorial
  have hm : 0<M := Nat.factorial_pos _
  obtain ⟨r,sift⟩ := simultaneous (Q*G*F) B (by simpa only [eval_mul] using adm)
  simp only [eval_mul] at sift
  have cop : IsCoprime (eval (r:ℤ) Q) ((A*M:ℕ):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p pp hp dv
    have pb : p≤B := by
      rcases pp.dvd_mul.mp dv with d|d
      · exact (Nat.le_of_dvd ha d).trans (le_max_left _ _)
      · exact pp.dvd_factorial.mp d
    exact sift p pp pb r (Nat.ModEq.refl _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hp) _) _)
  obtain ⟨j,q,k,pq,eq⟩ := primeParam _ (A*M) (N+U+V) (Nat.mul_pos ha hm) cop
  let x := r+M*j
  have jx : j≤x := by unfold x; nlinarith
  have g := hu x (by omega)
  have f := hv x (by omega)
  have xmod : x ≡ r [MOD B.factorial] := by
    unfold x M
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  have good (p : ℕ) (pp : p.Prime) (small : p≤L) :=
    sift p pp (small.trans (le_max_right A L)) x xmod
  have gg : ((eval (x:ℤ) G).toNat:ℤ) = eval (x:ℤ) G := Int.toNat_of_nonneg (by omega)
  have ff : ((eval (x:ℤ) F).toNat:ℤ) = eval (x:ℤ) F := Int.toNat_of_nonneg (by omega)
  refine ⟨x,q,(eval (x:ℤ) G).toNat,(eval (x:ℤ) F).toNat,by omega,pq,
    ⟨by omega,?_⟩,⟨by omega,?_⟩,(line r M j).trans eq.symm,gg.symm,ff.symm⟩
  · intro p pp small dv
    apply good p pp small
    rw [← gg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr dv) _) _
  · intro p pp small dv
    apply good p pp small
    rw [← ff]
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr dv) _

end Dirichlet

private theorem noEightSquare (t : ℕ) (pos : 0<t) (m : ℕ) : m^2≠8*t^2 := by
  intro e
  have s : (m:ℝ)^2=8*(t:ℝ)^2 := by exact_mod_cast e
  have h : ((m:ℝ)/(2*t))^2=2 := by
    rw [div_pow,div_eq_iff (by positivity)]
    linear_combination s
  have root : Real.sqrt 2=(m:ℝ)/(2*t) := by
    exact (congrArg Real.sqrt h.symm).trans (Real.sqrt_sq (by positivity))
  exact irrational_sqrt_two.ne_rational m (2*(t:ℤ)) (by push_cast; exact root)

-- The prime-pattern conjecture is needed only for the two factor tests.
-- Both quadratic residue conditions and all congruences follow separately.
set_option maxHeartbeats 1200000 in
theorem generateFamilies {W : ℕ → Prop} (H :
    ∀ Q G F : ℤ[X], Q.natDegree=1 → G.natDegree=1 → F.natDegree=6 →
      0<Q.leadingCoeff → 0<G.leadingCoeff → 0<F.leadingCoeff →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Irreducible (G.map (Int.castRingHom ℚ)) →
      Irreducible (F.map (Int.castRingHom ℚ)) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) Q * eval (x:ℤ) G * eval (x:ℤ) F) →
      ∀ N : ℕ, ∃ x q d P : ℕ, N ≤ x ∧ q.Prime ∧ W d ∧ W P ∧
        eval (x:ℤ) Q = q ∧ eval (x:ℤ) G = d ∧ eval (x:ℤ) F = P) (L : ℕ) :
    (∀ t k : ℕ, (((t%9=4 ∨ t%9=5) ∧ t%2=1 ∧ k=4) ∨
      ((t%9=2 ∨ t%9=7) ∧ t%4=2 ∧ k=1)) →
      ∃ q d P : ℕ, L<q ∧ q.Prime ∧ W d ∧ W P ∧ 8*t^2*q^6=t^2+k+27*P ∧
        ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
        (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧ P%8=1) ∧
    (∀ t : ℕ, (t%9=2 ∨ t%9=7) → t%2=1 →
      ∃ q d P : ℕ, L<q ∧ q.Prime ∧ W d ∧ W P ∧ t^2*q^6=8*t^2-1+54*P ∧
        ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
        (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧ P%8=7) := by
  have tripleFor (N a b c D : ℕ) (s v : ℤ)
      (ha : 0<a) (bo : b%2=1) (nz : b%3≠0) (eq : a%9=b%9)
      (cop : a.Coprime b) (seven : a%7≠b%7)
      (sq : (∀ m : ℕ, m^2≠a) ∨ (∀ m : ℕ, m^2≠b))
      (cu : a%9=2 ∨ a%9=4 ∨ a%9=5)
      (data : (D=27 ∧ a%8=0 ∧ b%8=5) ∨
        (D=54 ∧ b%16=7 ∧ ((a%16=9 ∧ c=13) ∨ (a%16=1 ∧ c=23))))
      (choice : (c=13 ∧ s=1 ∧ (v=1 ∨ v= -4)) ∨ (c=23 ∧ s= -1 ∧ v=4)) :
      ∃ q d P : ℕ, N<q ∧ q.Prime ∧ W d ∧ W P ∧
        q%24=c ∧ (q:ℤ) ≡ v [ZMOD b] ∧ 2*(d:ℤ)=q+s ∧
        a*q^6=b+D*P ∧ ((D=27 ∧ P%8=1) ∨ (D=54 ∧ P%8=7)) := by
    obtain ⟨r,rc,cong,h⟩ := startProgression a b c v eq nz bo (by tauto)
    have hb : 0<b := by omega
    have hd : 0<D := by omega
    obtain ⟨Q,G,F,hq,hg,hf⟩ := makeTriple a b D r s (by omega) (by omega)
      (integralStart a b c D r rc h data)
    obtain ⟨lq,lg,lf,iq,ig,irr,dq,dg,df⟩ :=
      shapeTriple a b D r s ha hb hd cop sq cu Q G F hq hg hf
    have adm := noPrime a b c D r s v cop seven rc cong h data choice Q G F hq hg hf
    obtain ⟨x,q,d,P,xn,pq,pd,pp,eqQ,eqG,eqF⟩ :=
      H Q G F dq dg df lq lg lf iq ig irr adm (N+1)
    have L : (q:ℤ)+s=2*d := by
      simpa only [eval_add,eval_C,eval_mul,eqQ,eqG] using congrArg (eval (x:ℤ)) hg
    have S : (a:ℤ)*(q:ℤ)^6-b=D*P := by
      simpa only [eval_sub,eval_C,eval_mul,eval_pow,eqQ,eqF] using congrArg (eval (x:ℤ)) hf
    rw [hq,eval_add,eval_mul,eval_C,eval_C,eval_X] at eqQ
    have e : 648*b*x+r=q := by exact_mod_cast eqQ
    have r' : q%24=c := by rw [← e,mul_assoc]; omega
    have dx := dyadicValue a b c D q P r' data S
    refine ⟨q,d,P,?_,pq,pd,pp,r',?_,L.symm,?_,by omega⟩
    · rw [← e]
      have le : x ≤ 648*b*x := by nlinarith
      omega
    · apply Int.ModEq.trans _ cong
      rw [← eqQ,Int.modEq_iff_dvd]
      exact ⟨-648*(x:ℤ),by ring⟩
    · have nn := sub_eq_iff_eq_add'.mp S
      exact_mod_cast nn

  have firstFamily (N t k : ℕ)
      (res : ((t%9=4 ∨ t%9=5) ∧ t%2=1 ∧ k=4) ∨
        ((t%9=2 ∨ t%9=7) ∧ t%4=2 ∧ k=1)) :
      ∃ q d P : ℕ, N<q ∧ q.Prime ∧ W d ∧ W P ∧ q%24=13 ∧
        (q:ℤ) ≡ 1 [ZMOD ↑(t^2+k)] ∧ 2*d=q+1 ∧
        8*t^2*q^6=t^2+k+27*P ∧ P%8=1 := by
    have ht : 0<t := by omega
    have c9 : (t^2%9=7 ∧ k=4) ∨ (t^2%9=4 ∧ k=1) := by
      rw [Nat.pow_mod]
      rcases res with ⟨h|h,_,rfl⟩|⟨h|h,_,rfl⟩ <;> rw [h] <;> decide
    have c8 : (t^2+k)%8=5 := by
      rw [Nat.add_mod,Nat.pow_mod]
      rcases res with ⟨_,odd,rfl⟩|⟨_,ev,rfl⟩
      · rcases show t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 by omega with h|h|h|h <;> rw [h]
      · rcases show t%8=2 ∨ t%8=6 by omega with h|h <;> rw [h]
    have cop : (8*t^2).Coprime (t^2+k) := by
      apply Nat.Coprime.mul_left
      · exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : (t^2+k)%2=1))).pow_left 3
      · rw [Nat.coprime_self_add_right]
        rcases res with ⟨_,even,rfl⟩|⟨_,_,rfl⟩
        · exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr even)).pow 2 2
        · exact Nat.coprime_one_right _
    obtain ⟨q,d,P,lt,pq,pd,pp,r,cong,dbl,e,pr⟩ :=
      tripleFor N (8*t^2) (t^2+k) 13 27 1 1 (by positivity) (by omega) (by omega)
        (by omega) cop (by omega) (.inl (noEightSquare t ht)) (by omega)
        (.inl ⟨rfl,by omega,c8⟩) (.inl ⟨rfl,rfl,.inl rfl⟩)
    exact ⟨q,d,P,lt,pq,pd,pp,r,cong,by omega,e,by omega⟩

  have secondFamily (N t : ℕ)
      (res : t%9=2 ∨ t%9=7) (odd : t%2=1) :
      ∃ q d P : ℕ, N<q ∧ q.Prime ∧ W d ∧ W P ∧
        ((q%24=13 ∧ (q:ℤ) ≡ -4 [ZMOD ↑(8*t^2-1:ℕ)] ∧ 2*d=q+1) ∨
         (q%24=23 ∧ (q:ℤ) ≡ 4 [ZMOD ↑(8*t^2-1:ℕ)] ∧ 2*d=q-1)) ∧
        P%8=7 ∧ t^2*q^6=8*t^2-1+54*P := by
    have c9 : t^2%9=4 := by rw [Nat.pow_mod]; rcases res with h|h <;> rw [h]
    have c16 : t^2%16=9 ∨ t^2%16=1 := by
      rw [Nat.pow_mod]
      have tab : ∀ u : Fin 16, u.val%2=1 → u.val^2%16=9 ∨ u.val^2%16=1 := by decide
      exact tab ⟨t%16,by omega⟩ (by dsimp only; omega)
    have cop : (t^2).Coprime (8*t^2-1) := by
      apply Nat.eq_one_of_dvd_one
      have d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (t^2) (8*t^2-1)) 8
      exact (Nat.dvd_sub_iff_right (by omega) d).mp (Nat.gcd_dvd_right _ _)
    have sq : ∀ m : ℕ, m^2 ≠ 8*t^2-1 := by
      intro m e
      have tab : ∀ i : Fin 8, i.val^2%8≠7 := by decide
      apply tab ⟨m%8,by omega⟩
      dsimp only
      rw [← Nat.pow_mod,e]
      omega
    obtain ⟨c,s,v,dc,alt⟩ : ∃ (c : ℕ) (s v : ℤ),
        ((t^2%16=9 ∧ c=13) ∨ (t^2%16=1 ∧ c=23)) ∧
        ((c=13 ∧ s=1 ∧ v= -4) ∨ (c=23 ∧ s= -1 ∧ v=4)) := by
      rcases c16 with h|h
      · exact ⟨13,1,-4,.inl ⟨h,rfl⟩,.inl ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨23,-1,4,.inr ⟨h,rfl⟩,.inr ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨q,d,P,lt,pq,pd,pp,r,cong,dbl,e,pr⟩ :=
      tripleFor N (t^2) (8*t^2-1) c 54 s v (by omega) (by omega) (by omega)
        (by omega) cop (by omega) (.inr sq) (by omega)
        (.inr ⟨rfl,by omega,dc⟩) (by tauto)
    refine ⟨q,d,P,lt,pq,pd,pp,?_,by omega,e⟩
    rcases alt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inl ⟨r,cong,by omega⟩
    · exact .inr ⟨r,cong,by omega⟩

  constructor
  · intro t k res
    obtain ⟨q,d,P,lt,pq,pd,pp,c,v,dbl,e,pr⟩ := firstFamily L t k res
    let _ : Fact q.Prime := ⟨pq⟩
    have b4 : (t^2+k)%4=1 := by
      rw [Nat.add_mod,Nat.pow_mod]
      rcases res with ⟨_,odd,rfl⟩|⟨_,ev,rfl⟩
      · rcases show t%4=1 ∨ t%4=3 by omega with h|h <;> rw [h]
      · rw [ev]
    have sq := squarePlus _ _ _ _ b4 c v e
    exact ⟨q,d,P,lt,pq,pd,pp,e,.inl ⟨by omega,dbl⟩,by simpa only [Int.cast_natCast] using sq,pr⟩
  · intro t res odd
    obtain ⟨q,d,P,lt,pq,pd,pp,c,pr,e⟩ := secondFamily L t res odd
    let _ : Fact q.Prime := ⟨pq⟩
    have pos : 0<t^2 := by
      have : 0<t := by omega
      positivity
    have sq := squareMinus (t^2) (8*t^2-1) q P (by omega) (by tauto) e
    exact ⟨q,d,P,lt,pq,pd,pp,e,by omega,by simpa only [Int.cast_natCast] using sq,pr⟩

/-- Unconditionally, no bounded set of primes can block these two tests.
One can make both d and P free of all prime divisors up to L at once. -/
theorem finiteVersions (L : ℕ) :
    (∀ t k : ℕ, (((t%9=4 ∨ t%9=5) ∧ t%2=1 ∧ k=4) ∨
      ((t%9=2 ∨ t%9=7) ∧ t%4=2 ∧ k=1)) →
    ∃ q d P : ℕ, L<q ∧ L<d ∧ L<P ∧ q.Prime ∧ 8*t^2*q^6=t^2+k+27*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, L<p) ∧ (∀ p ∈ P.primeFactors, L<p)) ∧
    (∀ t : ℕ, (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, L<q ∧ L<d ∧ L<P ∧ q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, L<p) ∧ (∀ p ∈ P.primeFactors, L<p)) := by
  have sift {m : ℕ} (h : L < m ∧ ∀ p : ℕ, p.Prime → p≤L → ¬p∣m) :
      ∀ p ∈ m.primeFactors, L<p := by
    intro p mem
    exact lt_of_not_ge (fun le => h.2 p (Nat.prime_of_mem_primeFactors mem) le
      (Nat.dvd_of_mem_primeFactors mem))
  obtain ⟨first,second⟩ := generateFamilies (finiteSieve L) L
  constructor
  · intro t k type
    obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,_⟩ := first t k type
    exact ⟨q,d,P,lt,pd.1,pp.1,pq,e,size,sq,sift pd,sift pp⟩
  · intro t res odd
    obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,_⟩ := second t res odd
    exact ⟨q,d,P,lt,pd.1,pp.1,pq,e,size,sq,sift pd,sift pp⟩

/-- Schinzel's Hypothesis H in degrees 1, 1, 6 suffices for both sieve goals. -/
theorem schinzelGivesPatterns (H :
    ∀ Q G F : ℤ[X], Q.natDegree=1 → G.natDegree=1 → F.natDegree=6 →
      0<Q.leadingCoeff → 0<G.leadingCoeff → 0<F.leadingCoeff →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Irreducible (G.map (Int.castRingHom ℚ)) →
      Irreducible (F.map (Int.castRingHom ℚ)) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) Q * eval (x:ℤ) G * eval (x:ℤ) F) →
      ∀ N : ℕ, ∃ x q d P : ℕ, N ≤ x ∧ q.Prime ∧ d.Prime ∧ P.Prime ∧
        eval (x:ℤ) Q = q ∧ eval (x:ℤ) G = d ∧ eval (x:ℤ) F = P) : H1 ∧ H2 := by
  have sift {P : ℕ} (pp : P.Prime) (r : P%8=1 ∨ P%8=7) :
      ∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P) := by
    intro p mem bad
    rw [pp.primeFactors,Finset.mem_singleton] at mem
    omega
  obtain ⟨first,second⟩ := generateFamilies H 3
  constructor
  · intro t k type
    obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,r⟩ := first t k type
    exact ⟨q,d,P,pq,e,size,sq,primePassesOrderTest q d pq pd lt,sift pp (.inl r)⟩
  · intro t res odd
    obtain ⟨q,d,P,lt,pq,pd,pp,e,size,sq,r⟩ := second t res odd
    exact ⟨q,d,P,pq,e,size,sq,primePassesOrderTest q d pq pd lt,sift pp (.inr r)⟩

/-- The restricted prime-value hypothesis. This is an assumption. -/
def Hypothesis116 : Prop :=
    ∀ Q G F : ℤ[X], Q.natDegree=1 → G.natDegree=1 → F.natDegree=6 →
      0<Q.leadingCoeff → 0<G.leadingCoeff → 0<F.leadingCoeff →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Irreducible (G.map (Int.castRingHom ℚ)) →
      Irreducible (F.map (Int.castRingHom ℚ)) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p:ℤ) ∣ eval (x:ℤ) Q * eval (x:ℤ) G * eval (x:ℤ) F) →
      ∀ N : ℕ, ∃ x q d P : ℕ, N ≤ x ∧ q.Prime ∧ d.Prime ∧ P.Prime ∧
        eval (x:ℤ) Q = q ∧ eval (x:ℤ) G = d ∧ eval (x:ℤ) F = P

theorem conditional (H : Hypothesis116) :
    (∀ n : ℤ, {v : Fin 4 → ℤ | (∑ i, v i^3)=n}.Infinite) ∧
    (∀ n : ℤ, (n%9=4 ∨ n%9=5) → CubeSurface.DenseSection n) := by
  obtain ⟨first,second⟩ := schinzelGivesPatterns H
  have start := main first second
  constructor
  · intro n
    by_cases res : n%9=4 ∨ n%9=5
    · exact (infiniteOfStart n res (start n res)).mono fun _ h => h.1
    · exact FourCubes.classicalCases n (by tauto) (by tauto)
  · intro n res
    exact CubeSurface.denseOfStart n res (start n res)

#print axioms main
#print axioms finiteVersions
#print axioms conditional

end SieveInfinity
