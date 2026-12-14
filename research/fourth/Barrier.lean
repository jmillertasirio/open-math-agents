import Mathlib

/-!
# A limitation of fixed finite families of conics

For any bounds on t and s, arbitrarily large primes in the third
part of the reduction have no applicable conic in the box. The
primes can also be chosen inert for any given finite list of
negative radicands. This concerns the method only. It does not
exclude solutions of the original quartic equation.
-/

namespace FourthBarrier

open scoped NumberTheorySymbols

/-- An odd divisor of p+1 is a quadratic residue at p when p is
three modulo four. We state this directly in terms of Jacobi symbols. -/
theorem odd_factor {p d : ℕ} (hp : p%4=3) (hd : Odd d)
    (he : (p:ℤ) ≡ -1 [ZMOD (d:ℤ)]) : J((d:ℤ) | p)=1 := by
  have hr : J((p:ℤ) | d)=J(-1 | d) := jacobiSym.mod_left' he
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have od := Nat.odd_iff.mp hd
  rcases (show d%4=1 ∨ d%4=3 by omega) with h|h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h op,hr,
      jacobiSym.at_neg_one hd,ZMod.χ₄_nat_one_mod_four h]
  rw [jacobiSym.quadratic_reciprocity_three_mod_four h hp,hr,
    jacobiSym.at_neg_one hd,ZMod.χ₄_nat_three_mod_four h]
  norm_num

theorem factor {p d : ℕ} (hp : p%8=7) (hd : 0 < d)
    (he : (p:ℤ) ≡ -1 [ZMOD (d:ℤ)]) : J((d:ℤ) | p)=1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases odd : Odd d
    · exact odd_factor (by omega) odd he
    obtain ⟨k,rfl⟩ := Nat.not_odd_iff_even.mp odd
    have ek : (p:ℤ) ≡ -1 [ZMOD (k:ℤ)] :=
      he.of_dvd (by push_cast;exact dvd_add (dvd_refl _) (dvd_refl _))
    have z := ih k (by omega) (by omega) ek
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    rw [←two_mul, Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,z,
      jacobiSym.at_two op,ZMod.χ₈_nat_eq_if_mod_eight,hp]
    norm_num
    omega

theorem inert (D : ℕ) {p : ℕ} (prime : p.Prime)
    (he : (p:ℤ) ≡ -1 [ZMOD ((40*D.factorial:ℕ):ℤ)]) :
    p%40=39 ∧ ∀ d : ℤ, 0 < d → d≤D → ¬IsSquare ((-d:ℤ):ZMod p) := by
  let q := 40*D.factorial
  change (p:ℤ) ≡ -1 [ZMOD (q:ℤ)] at he
  have hz : (p:ℤ) ≡ -1 [ZMOD (40:ℤ)] := he.of_dvd (by
    unfold q;push_cast;apply dvd_mul_right)
  have cls : p%40=39 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod]
    exact (show (p:ℤ)%40=(-1:ℤ)%40 from hz).trans (by decide)
  refine ⟨cls,?_⟩
  intro d l h
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le l.le
  have k : n∣q := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) _
  have hr := factor (p:=p) (d:=n) (by omega) (by omega) (he.of_dvd (by exact_mod_cast k))
  have : Fact p.Prime := ⟨prime⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four (by omega),hr,mul_one]

/-- All the negative radicands up to any prescribed bound can be
made nonsquares simultaneously. -/
theorem choose_prime (P D : ℕ) :
    ∃ p > P, p.Prime ∧ p%40=39 ∧
      ∀ d : ℤ, 0 < d → d≤D → ¬IsSquare ((-d:ℤ):ZMod p) := by
  let q := 40*D.factorial
  have hq : q ≠ 0 := (Nat.mul_pos (by decide) (Nat.factorial_pos D)).ne'
  have cop : IsCoprime (-1:ℤ) q := ⟨-1,0,by ring⟩
  obtain ⟨p,gt,prime,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq P hq cop
  exact ⟨p,gt,prime,inert D prime he⟩

/-- At one of these primes the conic equation forces p to divide u. -/
theorem divides_u {C B H u v : ℤ} {p : ℕ} (hp : p.Prime)
    (ns : ¬ IsSquare ((-H:ℤ) : ZMod p))
    (e : v^2=C*(p:ℤ)^2 + B*(p:ℤ)*u - H*u^2) : (p:ℤ)∣u := by
  have : Fact p.Prime := ⟨hp⟩
  have l := congrArg (fun m : ℤ => (m : ZMod p)) e
  push_cast at l
  simp only [ZMod.natCast_self,zero_pow (by decide : 2≠0),mul_zero,zero_mul,
    add_zero,zero_sub] at l
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra f
  apply ns
  refine ⟨(v:ZMod p)/u,?_⟩
  push_cast
  rw [←sq,div_pow,l]
  field_simp

/-- With u a positive multiple of n the conic has no point on
the required arc. -/
theorem off_arc {n t s u v : ℤ} (hn : 0 < n) (hu : 0 < u)
    (dvd : n∣u) (pos : (n+t*u)^2≤3*u^2)
    (e : v^2=(12-4*s-16*t^2)*n^2 + (24*t+4*s*t-8*t^3)*n*u -
      (20-12*t^2+2*t^4+s^2)*u^2) : False := by
  let h := 2*n^2-2*t*n*u+s*u^2
  have norm : h^2+(u*v)^2 = 2*(3*n^4-u^4-(3*u^2-(n+t*u)^2)^2) := by
    unfold h
    linear_combination u^2*e
  have upper : u<2*n := by
    by_contra! bad
    nlinarith only [norm,pow_le_pow_left₀ (by omega : 0≤2*n) bad 4,
      sq_nonneg h,sq_nonneg (u*v),sq_nonneg (3*u^2-(n+t*u)^2),pow_pos hn 4]
  have eq : u=n := by
    obtain ⟨k,hk⟩ := dvd
    have lo : 0<k := pos_of_mul_pos_right (hk ▸ hu) hn.le
    have hi : k<2 := by
      apply lt_of_mul_lt_mul_left _ hn.le
      rw [←hk,mul_comm n 2]
      exact upper
    rw [hk,show k=1 by omega,mul_one]
  subst u
  have small : (1+t)^2≤3 := by
    apply le_of_mul_le_mul_right _ (show 0<n^2 by positivity)
    rw [show (1+t)^2*n^2=(n+t*n)^2 by ring]
    exact pos
  have tlim : -2≤t ∧ t≤0 := by
    constructor
    · by_contra! ht
      nlinarith only [small,ht]
    by_contra! ht
    nlinarith only [small,ht]
  obtain ⟨lt,ht⟩ := tlim
  interval_cases t <;>
    nlinarith only [norm,sq_nonneg h,sq_nonneg (n*v),pow_pos hn 4]

def Point (p : ℕ) (t s : ℤ) : Prop :=
  ∃ u v : ℤ, 0 < u ∧ ((p:ℤ)+t*u)^2 ≤ 3*u^2 ∧
      v^2=(12-4*s-16*t^2)*(p:ℤ)^2 + (24*t+4*s*t-8*t^3)*(p:ℤ)*u -
        (20-12*t^2+2*t^4+s^2)*u^2

theorem no_point {p : ℕ} {t s : ℤ} (hp : p.Prime)
    (ns : ¬IsSquare ((-(20-12*t^2+2*t^4+s^2):ℤ) : ZMod p)) : ¬Point p t s := by
  rintro ⟨u,v,hu,le,e⟩
  exact off_arc (by exact_mod_cast hp.pos) hu (divides_u hp ns e) le e

theorem off_box (T S D : ℕ) {p : ℕ} (hp : p.Prime)
    (r : ∀ d : ℤ, 0 < d → d≤((D+20+2*T^4+S^2:ℕ):ℤ) → ¬IsSquare ((-d:ℤ):ZMod p)) :
    ∀ t s : ℤ, |t| ≤ T → |s| ≤ S → ¬Point p t s := by
  intro t s ht hs
  apply no_point hp
  apply r
  · nlinarith only [sq_nonneg (t^2-3),sq_nonneg s]
  have x := pow_le_pow_left₀ (abs_nonneg t) ht 4
  have y := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [Even.pow_abs (by decide : Even 4)] at x
  rw [sq_abs] at y
  push_cast
  nlinarith only [x,y,Int.natCast_nonneg D,sq_nonneg t]

/-- No finite box of parameters and list of negative radicands
can suffice for the method, even after removing a bounded interval. -/
theorem escapes (P T S D : ℕ) :
    ∃ p > P, p.Prime ∧ p%40=39 ∧
      (∀ d : ℤ, 0 < d → d≤D → ¬IsSquare ((-d:ℤ):ZMod p)) ∧
      ∀ t s : ℤ, |t| ≤ T → |s| ≤ S → ¬Point p t s := by
  obtain ⟨p,gt,hp,cl,r⟩ := choose_prime P (D+20+2*T^4+S^2)
  refine ⟨p,gt,hp,cl,fun d lo hi => r d lo (by omega),off_box T S D hp r⟩

/-- Infinitely many primes meet all the premises of H3. This
statement deliberately leaves its quartic conclusion open. -/
theorem third_case (P : ℕ) :
    ∃ p > P, p.Prime ∧ 100000 < p ∧
      (p%40=13 ∨ p%40=31 ∨ p%40=37 ∨ p%40=39) ∧
      (IsSquare ((-53:ℤ) : ZMod p) →
        ∃ x y : ℤ, x^2+53*y^2=(p:ℤ) ∨ x^2+53*y^2=2*(p:ℤ)) ∧
      (∀ t s u v : ℤ, -20 ≤ t → t ≤ 1 → -1000 ≤ s → s ≤ 3 → 0 < u →
        ((p:ℤ)+t*u)^2≤3*u^2 →
        v^2≠(12-4*s-16*t^2)*(p:ℤ)^2 + (24*t+4*s*t-8*t^3)*(p:ℤ)*u -
           (20-12*t^2+2*t^4+s^2)*u^2) := by
  obtain ⟨p,gt,hp,cl,ns,r⟩ := escapes (max P 100000) 20 1000 53
  refine ⟨p,by omega,hp,by omega,Or.inr (Or.inr (Or.inr cl)),?_,?_⟩
  · exact fun h => (ns 53 (by decide) (by decide) h).elim
  intro t s u v tl th sl sh pos le e
  exact r t s (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) ⟨u,v,pos,le,e⟩

end FourthBarrier
