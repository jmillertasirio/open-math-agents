import OMAStatements.S_oeis_a160326

-- Reduction oeis-a160326.R2 of oeis-a160326
-- Credit: @jmillertasirio

/-!
# Two squares and an ordinary pentagonal number

Let N = 24n+1 and F = x²+3y²+3z². We prove the assertion of A160326 under
any one of the following conditions.

* N has a repeated prime factor.
* -N is a nonzero square both modulo 5 and modulo 7.
* n ≤ 10^9.

The determinant-three argument gives an integral point on F=N. The
difficulty with ordinary pentagonal numbers is to make x=1-6k with k≥0.
For N=p²m an integral map with multiplier p² gives both orientations.
For the second case we argue by contradiction. Every point with x ≡ 1
modulo 3 would have x positive. Test this after rational isometries of
denominators 5 and 7 and after their compositions. The surviving joint
projective classes, up to signs and interchange of y and z, are

    name      mod 5      mod 7
      A       1 0 1      0 0 1
      B       1 0 1      1 3 4
      C       1 1 2      1 2 3
      D       1 1 2      1 3 2

A move at 5 eliminates B. The other states force rotations of denominators
25 or 125. Under iteration, the differences of successive first coordinates
become arbitrarily divisible by 5. Boundedness forces three consecutive
equal values, leaving only axes of norms 34 and 61. Neither can occur for
N congruent to one modulo eight.

For the finite range a moving bit mask checks coverage between consecutive
squares in 16 blocks. All table entries and calculations are checked by Lean.

Sources and credits
* https://oeis.org/A160326 (Zhi-Wei Sun)
* Three elementary lemmas below are from @northwind-forge's three-square
  proof in https://github.com/lefttosolve2/open-math-agents/pull/210530.
  The determinant-three reduction adapts the method to the principal class.
* The sign idea of @wzwzwz9394 at https://lefttosolve.com/p/oeis-a160325
  motivated the construction with a repeated prime factor.
* Related constructions in https://github.com/lefttosolve2/open-math-agents/pull/285451.
-/

namespace OMA.R_oeis_a160326_R2

-- The next three lemmas are due to @northwind-forge.
namespace PentaSeed

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

open scoped NumberTheorySymbols
open ZMod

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

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

end PentaSeed

/-! ## Small moduli -/

namespace Pentagon

theorem square4 (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  have h : x^2%4 = x%4 * (x%4) % 4 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with he|he|he|he <;>
    rw [he] <;> norm_num <;> omega

theorem square3 (x : ℤ) :
    (x%3=0 ∧ x^2%3=0) ∨ (x%3=1 ∧ x^2%3=1) ∨ (x%3=2 ∧ x^2%3=1) := by
  have h : x^2%3 = x%3 * (x%3) % 3 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with he|he|he <;> rw [he] <;> decide

end Pentagon

/-! ## The principal class of determinant three -/

namespace PentaSeed

/- For determinant three, the auxiliary value of the adjoint modulo three
distinguishes the two reduced forms. -/
set_option maxHeartbeats 3000000 in
theorem red_three : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 3 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ U V W R : ℤ, R%3=1 →
    (b*c-d^2)*U^2+(a*c-e^2)*V^2+(a*b-f^2)*W^2 +
       2*(e*f-a*d)*V*W+2*(d*f-b*e)*U*W+2*(e*d-c*f)*U*V=R →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + 3 * w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn U V W R hr he
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      specialize key (V+k*U) U W R hr (by rw [← he];ring)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 12 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = 3*a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        specialize key U (W+k*V) V R hr (by rw [← he];ring)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          have h4 : a < 3 := by nlinarith
          have : a=2 := by omega
          nlinarith
        subst ha1
        have hA2 : 1*b-f^2≤2 := by
          by_contra! h
          nlinarith
        rcases (show b-f^2=1 ∨ b-f^2=2 by omega) with hb|hb
        · have hbe : b = 1 + f^2 := by linarith
          subst hbe
          intro x y z
          exact ⟨x+f*y+e*z,y+(d-e*f)*z,z,by linear_combination (-(z^2))*hdet⟩
        · exfalso
          have hbe : b = 2 + f^2 := by linarith
          subst hbe
          have eq : 2*R=6*U^2+3*(V-f*U)^2+(2*(W-e*U)-(d-e*f)*(V-f*U))^2 := by
            rw [← he]
            linear_combination (2*U^2+(V-f*U)^2)*hdet
          have := Pentagon.square3 (2*(W-e*U)-(d-e*f)*(V-f*U))
          omega

end PentaSeed

namespace PentaSeed

open scoped NumberTheorySymbols
open ZMod

theorem jacThree {d p : ℕ} (hd : d%12=1) (hp : p%4=1)
    (ht : d ∣ p+3 ∨ d ∣ 3*p+1) :
    J(-(d:ℤ) | p)=1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hd4 : d%4=1 := by omega
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo,χ₄_nat_one_mod_four hp,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpo]
  have h3 : J(3 | d)=1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four hd4 (by decide : Odd 3)
    have hh : J((d:ℤ) | 3) = J(1 | 3) := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [hh,jacobiSym.one_left] at h
    simpa using h.symm
  rcases ht with ht|ht
  · have h : J((p:ℤ) | d) = J(-3 | d) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      rw [Int.modEq_iff_dvd]
      rw [show -3-(p:ℤ) = -((p+3:ℕ):ℤ) by push_cast;ring]
      exact (dvd_neg).mpr (Int.natCast_dvd_natCast.mpr ht)
    rw [h,jacobiSym.neg _ hdo,χ₄_nat_one_mod_four hd4,one_mul,h3]
  · have h : J(3*(p:ℤ) | d) = J(-1 | d) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      rw [Int.modEq_iff_dvd]
      rw [show -1-3*(p:ℤ) = -((3*p+1:ℕ):ℤ) by push_cast;ring]
      exact (dvd_neg).mpr (Int.natCast_dvd_natCast.mpr ht)
    rw [jacobiSym.mul_left,h3,one_mul,jacobiSym.at_neg_one hdo,
      χ₄_nat_one_mod_four hd4] at h
    exact h

theorem detThree (m e d p : ℕ) (hp : p.Prime) (hp4 : p%4=1) (hd : d%12=1)
    (ht : d ∣ p+3 ∨ d ∣ 3*p+1) (he : 4*d*m=e^2*p+3) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=m := by
  obtain ⟨t,s,h⟩ := sqrt_of_jac d p hp (jacThree hd hp4 ht)
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hδ : (0:ℤ)<4*d := by omega
  have hs : 0<s := (mul_pos_iff_of_pos_left hpos).mp (by linarith [sq_nonneg t])
  have hA : 4*s*p-(2*t)^2=4*d := by linarith
  have he' : 4*(d:ℤ)*m=(e:ℤ)^2*p+3 := by exact_mod_cast he
  have key := red_three _ (4*s) p m 0 e (2*t) (by omega) (by rw [hA];exact hδ)
    (by linear_combination (m:ℤ)*hA + he') le_rfl 0 0 1 (4*d) (by omega)
    (by simpa using hA)
  obtain ⟨u,v,w,h'⟩ := key 0 0 1
  exact ⟨u,v,w,by simpa using h'⟩

theorem prime_progression {r m : ℕ} (hm : 0 < m) (hr : r<4*m) (co : r.Coprime (4*m)) :
    ∃ p j : ℕ, p.Prime ∧ p=4*m*j+r := by
  obtain ⟨p,-,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q:=4*m) (by omega) co
  have h := Nat.div_add_mod p (4*m)
  rw [hmod,Nat.mod_eq_of_lt hr] at h
  exact ⟨p,p/(4*m),hp,h.symm⟩

/-- The determinant-three form represents every number prime to three. -/
theorem prime_to_three {m : ℕ} (hm : m%3≠0) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=m := by
  let r := 4*m-3
  have er : (r:ℤ)=4*(m:ℤ)-3 := by dsimp [r];omega
  have cop : r.Coprime (4*(12*m)) := by
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.Coprime.mul_right
    · rw [show (12:ℕ)=4*3 by decide]
      exact Nat.Coprime.mul_right (cop4 _ (by omega)) <|
        Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
    · apply Nat.isCoprime_iff_coprime.mp
      obtain ⟨a,k,hk⟩ : ∃ a k : ℤ, a*(m:ℤ)=1+3*k := by
        rcases (show m%3=1 ∨ m%3=2 by omega) with h|h
        · exact ⟨1,((m:ℤ)-1)/3,by omega⟩
        exact ⟨2,(2*(m:ℤ)-1)/3,by omega⟩
      refine ⟨k,a-4*k,?_⟩
      rw [er]
      linarith
  obtain ⟨p,j,hp,h⟩ := prime_progression (by omega) (by omega) cop
  have eq : 4*(12*j+1)*m=p+3 := by
    have hr : r+3=4*m := by omega
    rw [h,add_assoc,hr];ring
  apply detThree m 1 (12*j+1) p hp (by rw [h,Nat.mul_assoc];omega) (by omega)
  · exact Or.inl ⟨4*m,by rw [← eq];ring⟩
  · simpa using eq

theorem one_mod_three {m : ℕ} (hm : m%3=1) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=3*m := by
  let r := (4*m-1)/3
  have er : 3*r+1=4*m := by dsimp [r];omega
  have cop : r.Coprime (4*(4*m)) := by
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-3,4,by omega⟩
  obtain ⟨p,j,hp,h⟩ := prime_progression (by omega) (by omega) cop
  have eq : 4*(12*j+1)*m=3*p+1 := by rw [h];linarith
  have h0 := detThree (3*m) 3 (12*j+1) p hp (by rw [h,Nat.mul_assoc];omega) (by omega)
    (Or.inr ⟨4*m,by rw [← eq];ring⟩) (by linarith)
  push_cast at h0
  exact h0

end PentaSeed

/-! ## Moving between integral lattices -/

namespace Pentagon

theorem parity3 {x y : ℤ} (h : x%2=y%2) :
    ∃ a b : ℤ, (2*a)^2+3*(2*b)^2=x^2+3*y^2 := by
  by_cases he : x%2=0
  · obtain ⟨a,ha⟩ := (show 2 ∣ x by omega)
    obtain ⟨b,hb⟩ := (show 2 ∣ y by omega)
    exact ⟨a,b,by rw [ha,hb]⟩
  rcases (show 4 ∣ x-y ∨ 4 ∣ x+y by omega) with h|h
  · obtain ⟨b,hb⟩ := h
    exact ⟨b+y,b,by rw [show x=4*b+y by omega];ring⟩
  · obtain ⟨b,hb⟩ := h
    exact ⟨b-y,b,by rw [show x=4*b-y by omega];ring⟩

theorem form2 {m : ℕ} (hm : m%6=1) :
    ∃ x y z : ℤ, x^2+3*y^2+12*z^2=m ∧ 0<x := by
  obtain ⟨u,v,w,h⟩ := PentaSeed.one_mod_three (m:=m) (by omega)
  have hu := square3 u
  have hv := square3 v
  obtain ⟨b,hb⟩ := (show 3 ∣ u by omega)
  obtain ⟨c,hc⟩ := (show 3 ∣ v by omega)
  rw [hb,hc] at h
  have e : w^2+3*b^2+3*c^2=m := by linarith
  have hh : ∃ x y z : ℤ, x^2+3*y^2+12*z^2=m := by
    rcases (show 2 ∣ c ∨ 2 ∣ b ∨ w%2=b%2 by
      have := square4 w
      have := square4 b
      have := square4 c
      omega) with hd|hd|hd
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨w,b,d,by linarith⟩
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨w,c,d,by linarith⟩
    · obtain ⟨a,d,eq⟩ := parity3 hd
      exact ⟨2*a,c,d,by linarith⟩
  obtain ⟨x,y,z,q⟩ := hh
  have hx : x ≠ 0 := by have := square3 x;omega
  exact ⟨|x|,y,z,by rw [sq_abs];exact q,abs_pos.mpr hx⟩

theorem residual2 {m : ℕ} (hm : m%6=5 ∨ m%6=1) :
    ∃ c d j : ℤ, c^2+3*d^2+4*j^2=(m:ℤ) := by
  obtain ⟨u,v,w,h⟩ := PentaSeed.prime_to_three (m:=m) (by omega)
  rcases (show 2 ∣ u ∨ 2 ∣ v ∨ u%2=w%2 by
    have := square4 u
    have := square4 v
    have := square4 w
    omega) with hd|hd|hd
  · obtain ⟨d,rfl⟩ := hd
    exact ⟨v,w,d,by linarith⟩
  · obtain ⟨d,rfl⟩ := hd
    exact ⟨u,w,d,by linarith⟩
  · obtain ⟨a,b,he⟩ := parity3 hd
    exact ⟨v,2*b,a,by linarith⟩

end Pentagon

/-! ## Changing the orientation at a repeated prime -/

namespace Pentagon

theorem vary (b y : ℤ) : ∃ v : ℤ, v^2=y^2 ∧ 0≤b*v := by
  rcases le_or_gt 0 (b*y) with h|h
  · exact ⟨y,rfl,h⟩
  · exact ⟨-y,neg_sq y,by rw [mul_neg]; omega⟩

theorem scaled_row (k p a b c : ℤ) (ha : 0<a) (ha3 : 3 ∣ a+p) (hb : 3 ∣ b) (hc : 3 ∣ c)
    (h : ∀ x y z : ℤ, ∃ Y Z : ℤ,
      (a*x+b*y+c*z)^2+3*Y^2+k*Z^2=p^2*(x^2+3*y^2+k*z^2)) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+k*Z^2=p^2*(x^2+3*y^2+k*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  intro x y z hx
  obtain ⟨v,hv,hv0⟩ := vary b y
  obtain ⟨w,hw,hw0⟩ := vary c z
  obtain ⟨Y,Z,hq⟩ := h x v w
  refine ⟨a*x+b*v+c*w,Y,Z,by rw [hv,hw] at hq;exact hq,?_,?_⟩
  · have := mul_pos ha hx
    omega
  · rw [show a*x+b*v+c*w+p*x=(a+p)*x+b*v+c*w by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha3 _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)

set_option maxHeartbeats 1600000 in
theorem scale2 {p c d i j : ℤ} (he : p=3*d^2+12*i^2+4*j^2+c^2)
    (ha : 4*j^2+c^2<3*d^2+12*i^2) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+12*Z^2=p^2*(x^2+3*y^2+12*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  apply scaled_row 12 p (3*d^2+12*i^2-4*j^2-c^2)
    (24*(i*j)-6*(d*c)) (24*(i*c)+24*(d*j))
    (by omega) (by omega) (by omega) (by omega)
  intro x y z
  refine ⟨(8*i*j+2*d*c)*x+(3*d^2-12*i^2+4*j^2-c^2)*y+(8*j*c-24*d*i)*z,
    (2*i*c-2*d*j)*x+(2*j*c+6*d*i)*y+(3*d^2-12*i^2-4*j^2+c^2)*z,?_⟩
  rw [he]
  ring

end Pentagon

namespace Pentagon

theorem get2 {p : ℕ} (hp : 13≤p) (hr : p%6=5 ∨ p%6=1) :
    ∃ c d i j : ℤ, (p:ℤ)=3*d^2+12*i^2+4*j^2+c^2 ∧ 4*j^2+c^2<3*d^2+12*i^2 := by
  by_cases hl : p<108
  · have tab : ∀ k : Fin 108, 13≤k.val → (k.val%6=5 ∨ k.val%6=1) →
        let t := 0x205400000000000001540000214500000000000031410000105400000000000000540000204500000000000030410000105200000000000000520000104500000000000000450000213400000000000002140000204100000000000010430000113400000000000001340000104100000000000000410000103400000000000000340000212100000000000011230000103200000000000000320000112100000000000001210000111200000000000001120000102100000000000000210000000000000000000000000000000000000000000000000000 >>> (16*k.val)
        let c : ℤ := ↑(t%16)
        let d : ℤ := ↑((t >>> 4)%16)
        let i : ℤ := ↑((t >>> 8)%16)
        let j : ℤ := ↑((t >>> 12)%16)
        (k.val:ℤ)=3*d^2+12*i^2+4*j^2+c^2 ∧
          4*j^2+c^2<3*d^2+12*i^2 := by decide +kernel
    exact ⟨_,_,_,_,tab ⟨p,hl⟩ hp hr⟩
  let i := (p/12).sqrt
  have h1 : i^2≤p/12 := by rw [sq];exact Nat.sqrt_le _
  have h2 : p/12<(i+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have hi : 3 ≤ i := by
    by_contra! h
    have := Nat.pow_le_pow_left (show i+1≤3 by omega) 2
    omega
  have h3 : p<24*i^2 := by nlinarith [show p<12*(i+1)^2 by omega]
  obtain ⟨c,d,j,he⟩ := residual2 (m:=p-12*i^2) (by omega)
  have he' : c^2+3*d^2+4*j^2=(p:ℤ)-12*(i:ℤ)^2 := by
    rw [he,Int.ofNat_sub (by omega)];push_cast;rfl
  have hh : (p:ℤ)<24*(i:ℤ)^2 := by exact_mod_cast h3
  exact ⟨c,d,i,j,by linarith,by linarith [sq_nonneg d]⟩

theorem multiplier2 {p : ℕ} (hl : 5≤p) (hr : p%6=5 ∨ p%6=1) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+12*Z^2=(p:ℤ)^2*(x^2+3*y^2+12*z^2) ∧
      0<X ∧ 3 ∣ X+(p:ℤ)*x := by
  rcases (show p=5 ∨ p=7 ∨ p=11 ∨ 13≤p by omega) with rfl|rfl|rfl|hp
  · apply scaled_row 12 5 1 (-6) (-12) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨2*x+3*y-4*z,x-y+3*z,by ring⟩
  · apply scaled_row 12 7 5 6 (-12) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨2*x+y+12*z,x-3*y-z,by ring⟩
  · apply scaled_row 12 11 1 6 (-36) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨6*x+3*y+4*z,x-5*y-3*z,by ring⟩
  obtain ⟨c,d,i,j,he,ha⟩ := get2 hp hr
  exact scale2 he ha

end Pentagon

namespace Pentagon

theorem prime_factor {n : ℕ} (hn : n%6=1) (hs : ¬Squarefree n) :
    ∃ p m : ℕ, p.Prime ∧ 5 ≤ p ∧ p%2=1 ∧ p%3≠0 ∧ m%6=1 ∧ n = p*p*m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,he⟩ := hs
  have hd : p ∣ n := ⟨p*m,by rw [he,mul_assoc]⟩
  have hr : p%2=1 ∧ p%3≠0 := by
    have h2 : ¬2 ∣ p := fun h => (show ¬2 ∣ n by omega) (dvd_trans h hd)
    have h3 : ¬3 ∣ p := fun h => (show ¬3 ∣ n by omega) (dvd_trans h hd)
    omega
  have hl := hp.two_le
  have hm : m%6=1 := by
    rw [he,Nat.mul_mod,Nat.mul_mod p p] at hn
    have hh : p%6=1 ∨ p%6=5 := by omega
    rcases hh with hh|hh <;> rw [hh] at hn <;> norm_num at hn <;> omega
  exact ⟨p,m,hp,by omega,hr.1,hr.2,hm,he⟩

end Pentagon

namespace Pentagon

theorem ordinary_two {n : ℕ} {x y z : ℤ}
    (h : x^2+3*y^2+12*z^2=24*(n:ℤ)+1) (hx : 0<x) (hr : x%3=2) :
    ∃ a b k : ℕ, a^2+b^2+k*(3*k-1)/2=n := by
  have hp : x%2=1 ∧ y%2=0 := by
    have := square4 x
    have := square4 y
    omega
  obtain ⟨r,er⟩ := (show 2 ∣ y by omega)
  have h8 : x^2%8=1 := by
    rw [sq,Int.mul_emod]
    rcases (show x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
  rw [er,show 3*(2*r)^2=12*r^2 by ring] at h
  have ht : r%2=z%2 := by
    have := square4 r
    have := square4 z
    omega
  obtain ⟨u,hu⟩ := (show 2 ∣ r+z by omega)
  obtain ⟨v,hv⟩ := (show 2 ∣ r-z by omega)
  let k := ((x+1)/6).toNat
  have hk : x=6*(k:ℤ)-1 := by unfold k;omega
  have hk' : 1≤3*k := by omega
  rw [hk,show r=u+v by omega,show z=u-v by omega] at h
  have h1 : 2*((u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2)+(k:ℤ)*(3*k-1)=2*n := by
    rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
    linarith
  have h2 : 2*(u.natAbs^2+v.natAbs^2)+k*(3*k-1)=2*n := by
    apply Int.ofNat_inj.mp
    push_cast [Int.ofNat_sub hk']
    simpa only [Int.natCast_natAbs] using h1
  exact ⟨u.natAbs,v.natAbs,k,by omega⟩

theorem both_c2 {N : ℕ} (hN : N%6=1) (hs : ¬Squarefree N) {r : ℤ} (hr : r=1 ∨ r=2) :
    ∃ x y z : ℤ, x^2+3*y^2+12*z^2=N ∧ 0<x ∧ x%3=r := by
  obtain ⟨p,m,_,hp,ho,ht,hm,he⟩ := prime_factor hN hs
  obtain ⟨x,y,z,hq,hx⟩ := form2 hm
  have h0 : ((p:ℤ)*x)^2+3*((p:ℤ)*y)^2+12*((p:ℤ)*z)^2=N := by
    rw [he]
    push_cast
    linear_combination (p:ℤ)^2*hq
  have hn : ((p:ℤ)*x)%3≠0 := by have := square3 ((p:ℤ)*x);omega
  by_cases h : ((p:ℤ)*x)%3=r
  · exact ⟨p*x,p*y,p*z,h0,mul_pos (by omega) hx,h⟩
  obtain ⟨X,Y,Z,e,ha,h3⟩ := multiplier2 hp (by omega) x y z hx
  exact ⟨X,Y,Z,by rw [e,hq,he];push_cast;ring,ha,by omega⟩

theorem two_squares_repeated {n : ℕ} (hs : ¬Squarefree (24*n+1)) :
    ∃ x y z : ℕ, x^2+y^2+z*(3*z-1)/2=n := by
  obtain ⟨x,y,z,h,hx,hr⟩ := both_c2 (by omega) hs (Or.inr rfl)
  exact ordinary_two (x:=x) (y:=y) (z:=z) (by push_cast at h;exact h) hx hr

end Pentagon

/-! ## The joint projective argument at five and seven -/

namespace SquareOrbit

/- Test a rational isometry in the diagonal form of discriminant 9. -/
set_option maxHeartbeats 1300000 in
theorem transport {x y z N : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (p a b c d e f g h i : ℤ)
    (gram : a^2+3*d^2+3*g^2=p^2 ∧ b^2+3*e^2+3*h^2=3*p^2 ∧
      c^2+3*f^2+3*i^2=3*p^2 ∧ a*b+3*d*e+3*g*h=0 ∧
      a*c+3*d*f+3*g*i=0 ∧ b*c+3*e*f+3*h*i=0 ∧
      p%3≠0 ∧ a%3=p%3 ∧ b%3=0 ∧ c%3=0)
    (integ : p ∣ a*x+b*y+c*z ∧ p ∣ d*x+e*y+f*z ∧ p ∣ g*x+h*y+i*z) :
    ∃ X Y Z : ℤ, p*X=a*x+b*y+c*z ∧ p*Y=d*x+e*y+f*z ∧ p*Z=g*x+h*y+i*z ∧
      X^2+3*Y^2+3*Z^2=N ∧ X%3=1 := by
  rcases gram with ⟨ha,hb,hc,hd,he,hf',hp,ha3,hb3,hc3⟩
  rcases integ with ⟨⟨X,hX⟩,⟨Y,hY⟩,⟨Z,hZ⟩⟩
  have eq : (a*x+b*y+c*z)^2+3*(d*x+e*y+f*z)^2+3*(g*x+h*y+i*z)^2=p^2*N := by
    linear_combination x^2*ha + y^2*hb + z^2*hc + 2*x*y*hd + 2*x*z*he + 2*y*z*hf' + p^2*hf
  rw [hX,hY,hZ] at eq
  refine ⟨X,Y,Z,hX.symm,hY.symm,hZ.symm,?_,?_⟩
  · apply mul_left_cancel₀ (show p^2≠0 from pow_ne_zero _ (by omega))
    linarith only [eq]
  · have em := congrArg (fun u : ℤ => u%3) hX
    rw [Int.add_emod,Int.add_emod (a*x),Int.mul_emod a,Int.mul_emod b,Int.mul_emod c,
      Int.mul_emod p,ha3,hr,hb3,hc3] at em
    rcases (show p%3=1 ∨ p%3=2 by omega) with t|t <;> rw [t] at em <;> omega

theorem linear_mod {x y z t i j k p : ℤ}
    (ht : x%p=(i*t)%p ∧ y%p=(j*t)%p ∧ z%p=(k*t)%p)
    {a b c : ℤ} (h : p ∣ a*i+b*j+c*k) : p ∣ a*x+b*y+c*z := by
  have e : a*x+b*y+c*z ≡ (a*i+b*j+c*k)*t [ZMOD p] := by
    rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
    exact ((Int.ModEq.mul_left a ht.1).add (Int.ModEq.mul_left b ht.2.1)).add
      (Int.ModEq.mul_left c ht.2.2)
  exact Int.ModEq.dvd_iff e |>.mpr (dvd_mul_of_dvd_left h _)

/-- In a failed orbit each available first coordinate must be positive.
A common denominator of 35 tests maps of denominators 1, 5, 7 and 35. -/
theorem read_row {x y z N s t : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    {u v w j k l : ℤ}
    (h5 : x%5=(u*s)%5 ∧ y%5=(v*s)%5 ∧ z%5=(w*s)%5)
    (h7 : x%7=(j*t)%7 ∧ y%7=(k*t)%7 ∧ z%7=(l*t)%7)
    (a b c d e f g h i : ℤ)
    (ok : (a^2+3*d^2+3*g^2=35^2 ∧ b^2+3*e^2+3*h^2=3*35^2 ∧
      c^2+3*f^2+3*i^2=3*35^2 ∧ a*b+3*d*e+3*g*h=0 ∧
      a*c+3*d*f+3*g*i=0 ∧ b*c+3*e*f+3*h*i=0 ∧
      (35:ℤ)%3≠0 ∧ a%3=35%3 ∧ b%3=0 ∧ c%3=0) ∧
      5 ∣ a*u+b*v+c*w ∧ 5 ∣ d*u+e*v+f*w ∧ 5 ∣ g*u+h*v+i*w ∧
      7 ∣ a*j+b*k+c*l ∧ 7 ∣ d*j+e*k+f*l ∧ 7 ∣ g*j+h*k+i*l) :
    0 < a*x+b*y+c*z := by
  rcases ok with ⟨gram,r1,r2,r3,t1,t2,t3⟩
  have join {m : ℤ} (h5 : 5 ∣ m) (h7 : 7 ∣ m) : 35 ∣ m := by
    obtain ⟨a,ha⟩ := h5
    obtain ⟨b,hb⟩ := h7
    exact ⟨3*b-2*a,by linarith⟩
  obtain ⟨X,Y,Z,hX,-,-,hF,hR⟩ := transport hf hr 35 a b c d e f g h i gram
    ⟨join (linear_mod h5 r1) (linear_mod h7 t1),
      join (linear_mod h5 r2) (linear_mod h7 t2),
      join (linear_mod h5 r3) (linear_mod h7 t3)⟩
  have := pos X Y Z hF hR
  omega

end SquareOrbit

namespace SquareOrbit

set_option maxHeartbeats 6000000 in
theorem chart5 {x y z N : ℤ} (hf : x^2+3*y^2+3*z^2=N)
    (hp : N%5=1 ∨ N%5=4) :
    ∃ t : ℤ, t%5≠0 ∧ (
      (x%5=(0*t)%5 ∧ y%5=(1*t)%5 ∧ z%5=(1*t)%5) ∨
      (x%5=(0*t)%5 ∧ y%5=(1*t)%5 ∧ z%5=(4*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(0*t)%5 ∧ z%5=(0*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(0*t)%5 ∧ z%5=(1*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(0*t)%5 ∧ z%5=(4*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(1*t)%5 ∧ z%5=(0*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(1*t)%5 ∧ z%5=(2*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(1*t)%5 ∧ z%5=(3*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(2*t)%5 ∧ z%5=(1*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(2*t)%5 ∧ z%5=(4*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(3*t)%5 ∧ z%5=(1*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(3*t)%5 ∧ z%5=(4*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(4*t)%5 ∧ z%5=(0*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(4*t)%5 ∧ z%5=(2*t)%5) ∨
      (x%5=(1*t)%5 ∧ y%5=(4*t)%5 ∧ z%5=(3*t)%5)) := by
  have tab : ∀ a b c : Fin 5,
      let X : ℤ := a.val
      let Y : ℤ := b.val
      let Z : ℤ := c.val
      let T := X^2+3*Y^2+3*Z^2
      (T%5=1 ∨ T%5=4) →
      let t := if X=0 then (if Y=0 then Z else Y) else X
      t%5≠0 ∧ (
      (X=(0*t)%5 ∧ Y=(1*t)%5 ∧ Z=(1*t)%5) ∨
      (X=(0*t)%5 ∧ Y=(1*t)%5 ∧ Z=(4*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(0*t)%5 ∧ Z=(0*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(0*t)%5 ∧ Z=(1*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(0*t)%5 ∧ Z=(4*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(1*t)%5 ∧ Z=(0*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(1*t)%5 ∧ Z=(2*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(1*t)%5 ∧ Z=(3*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(2*t)%5 ∧ Z=(1*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(2*t)%5 ∧ Z=(4*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(3*t)%5 ∧ Z=(1*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(3*t)%5 ∧ Z=(4*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(4*t)%5 ∧ Z=(0*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(4*t)%5 ∧ Z=(2*t)%5) ∨
      (X=(1*t)%5 ∧ Y=(4*t)%5 ∧ Z=(3*t)%5)) := by decide +kernel
  let a : Fin 5 := ⟨(x%5).toNat,by omega⟩
  let b : Fin 5 := ⟨(y%5).toNat,by omega⟩
  let c : Fin 5 := ⟨(z%5).toNat,by omega⟩
  have ha : (a.val:ℤ)=x%5 := by unfold a;simp;omega
  have hb : (b.val:ℤ)=y%5 := by unfold b;simp;omega
  have hc : (c.val:ℤ)=z%5 := by unfold c;simp;omega
  have e : ((x%5)^2+3*(y%5)^2+3*(z%5)^2)%5=N%5 := by
    rw [← hf]
    exact ((((Int.mod_modEq _ _).pow 2).add (((Int.mod_modEq _ _).pow 2).mul_left 3)).add
      (((Int.mod_modEq _ _).pow 2).mul_left 3) : _ ≡ _ [ZMOD 5])
  have now := tab a b c
  rw [ha,hb,hc] at now
  exact ⟨_,now (by rw [e];exact hp)⟩

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem chart7 {x y z N : ℤ} (hf : x^2+3*y^2+3*z^2=N)
    (hp : N%7=3 ∨ N%7=5 ∨ N%7=6) :
    ∃ t : ℤ, t%7≠0 ∧ (
      (x%7=(0*t)%7 ∧ y%7=(0*t)%7 ∧ z%7=(1*t)%7) ∨
      (x%7=(0*t)%7 ∧ y%7=(1*t)%7 ∧ z%7=(0*t)%7) ∨
      (x%7=(0*t)%7 ∧ y%7=(1*t)%7 ∧ z%7=(1*t)%7) ∨
      (x%7=(0*t)%7 ∧ y%7=(1*t)%7 ∧ z%7=(6*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(0*t)%7 ∧ z%7=(2*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(0*t)%7 ∧ z%7=(5*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(1*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(1*t)%7 ∧ z%7=(4*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(2*t)%7 ∧ z%7=(0*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(2*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(2*t)%7 ∧ z%7=(4*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(1*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(2*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(4*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(5*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(3*t)%7 ∧ z%7=(6*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(1*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(2*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(4*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(5*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(4*t)%7 ∧ z%7=(6*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(5*t)%7 ∧ z%7=(0*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(5*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(5*t)%7 ∧ z%7=(4*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(6*t)%7 ∧ z%7=(3*t)%7) ∨
      (x%7=(1*t)%7 ∧ y%7=(6*t)%7 ∧ z%7=(4*t)%7)) := by
  have tab : ∀ a b c : Fin 7,
      let X : ℤ := a.val
      let Y : ℤ := b.val
      let Z : ℤ := c.val
      let T := X^2+3*Y^2+3*Z^2
      (T%7=3 ∨ T%7=5 ∨ T%7=6) →
      let t := if X=0 then (if Y=0 then Z else Y) else X
      t%7≠0 ∧ (
      (X=(0*t)%7 ∧ Y=(0*t)%7 ∧ Z=(1*t)%7) ∨
      (X=(0*t)%7 ∧ Y=(1*t)%7 ∧ Z=(0*t)%7) ∨
      (X=(0*t)%7 ∧ Y=(1*t)%7 ∧ Z=(1*t)%7) ∨
      (X=(0*t)%7 ∧ Y=(1*t)%7 ∧ Z=(6*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(0*t)%7 ∧ Z=(2*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(0*t)%7 ∧ Z=(5*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(1*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(1*t)%7 ∧ Z=(4*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(2*t)%7 ∧ Z=(0*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(2*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(2*t)%7 ∧ Z=(4*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(1*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(2*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(4*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(5*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(3*t)%7 ∧ Z=(6*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(1*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(2*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(4*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(5*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(4*t)%7 ∧ Z=(6*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(5*t)%7 ∧ Z=(0*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(5*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(5*t)%7 ∧ Z=(4*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(6*t)%7 ∧ Z=(3*t)%7) ∨
      (X=(1*t)%7 ∧ Y=(6*t)%7 ∧ Z=(4*t)%7)) := by decide +kernel
  let a : Fin 7 := ⟨(x%7).toNat,by omega⟩
  let b : Fin 7 := ⟨(y%7).toNat,by omega⟩
  let c : Fin 7 := ⟨(z%7).toNat,by omega⟩
  have ha : (a.val:ℤ)=x%7 := by unfold a;simp;omega
  have hb : (b.val:ℤ)=y%7 := by unfold b;simp;omega
  have hc : (c.val:ℤ)=z%7 := by unfold c;simp;omega
  have e : ((x%7)^2+3*(y%7)^2+3*(z%7)^2)%7=N%7 := by
    rw [← hf]
    exact ((((Int.mod_modEq _ _).pow 2).add (((Int.mod_modEq _ _).pow 2).mul_left 3)).add
      (((Int.mod_modEq _ _).pow 2).mul_left 3) : _ ≡ _ [ZMOD 7])
  have now := tab a b c
  rw [ha,hb,hc] at now
  exact ⟨_,now (by rw [e];exact hp)⟩

end SquareOrbit

/-! ## Certifying contradictory inequalities -/

namespace SquareOrbit

/- A positive linear dependence refutes simultaneous strict positivity of the
first rows. The certificate consists of four 80-bit records. Each has nine
matrix entries stored with bias 128 and an unsigned weight. -/
set_option maxHeartbeats 1600000 in
theorem circuit {x y z N s t : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    {u v w j k l : ℤ}
    (h5 : x%5=(u*s)%5 ∧ y%5=(v*s)%5 ∧ z%5=(w*s)%5)
    (h7 : x%7=(j*t)%7 ∧ y%7=(k*t)%7 ∧ z%7=(l*t)%7)
    (code : ℕ) :
    let digit := fun q m : ℕ => (↑((code >>> (80*q+8*m))%256) : ℤ)
    let entry := fun q m : ℕ => digit q m-128
    let wt := fun q : ℕ => digit q 9
    let total := fun m : ℕ =>
      wt 0*entry 0 m+wt 1*entry 1 m+wt 2*entry 2 m+wt 3*entry 3 m
    decide ((∀ r : Fin 4,
      let q := r.val
      let a := entry q 0
      let b := entry q 1
      let c := entry q 2
      let d := entry q 3
      let e := entry q 4
      let f := entry q 5
      let g := entry q 6
      let h := entry q 7
      let i := entry q 8
      (a^2+3*d^2+3*g^2=35^2 ∧ b^2+3*e^2+3*h^2=3*35^2 ∧
        c^2+3*f^2+3*i^2=3*35^2 ∧ a*b+3*d*e+3*g*h=0 ∧
        a*c+3*d*f+3*g*i=0 ∧ b*c+3*e*f+3*h*i=0 ∧
        (35:ℤ)%3≠0 ∧ a%3=35%3 ∧ b%3=0 ∧ c%3=0) ∧
        5 ∣ a*u+b*v+c*w ∧ 5 ∣ d*u+e*v+f*w ∧ 5 ∣ g*u+h*v+i*w ∧
        7 ∣ a*j+b*k+c*l ∧ 7 ∣ d*j+e*k+f*l ∧ 7 ∣ g*j+h*k+i*l) ∧
      0<wt 0 ∧ total 0=0 ∧ total 1=0 ∧ total 2=0) = true → False := by
  intro digit entry wt total ok
  obtain ⟨good,h0,r1,r2,r3⟩ := of_decide_eq_true ok
  let f := fun q : ℕ => entry q 0*x+entry q 1*y+entry q 2*z
  have hp (q : ℕ) (hq : q<4) : 0 < f q :=
    read_row pos hf hr h5 h7 (entry q 0) (entry q 1) (entry q 2)
      (entry q 3) (entry q 4) (entry q 5) (entry q 6) (entry q 7) (entry q 8) (good ⟨q,hq⟩)
  have hw (q : ℕ) : 0 ≤ wt q := Int.natCast_nonneg _
  have e : 0 < wt 0*f 0 + wt 1*f 1 + wt 2*f 2 + wt 3*f 3 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos h0 (hp 0 (by decide)))
        (mul_nonneg (hw 1) (hp 1 (by decide)).le))
      (mul_nonneg (hw 2) (hp 2 (by decide)).le))
    (mul_nonneg (hw 3) (hp 3 (by decide)).le)
  have l : wt 0*f 0 + wt 1*f 1 + wt 2*f 2 + wt 3*f 3 = 0 := by
    unfold f
    unfold total at r1 r2 r3
    linear_combination x*r1+y*r2+z*r3
  exact e.ne' l

end SquareOrbit

namespace SquareOrbit

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem case100 {x y z N s : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    (hu : x%5=(1*s)%5 ∧ y%5=(0*s)%5 ∧ z%5=(0*s)%5) :
    False := by
  obtain ⟨t,ht,hv⟩ := chart7 hf h7
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact circuit pos hf hr hu hv
      0x6b64806495808080a307729b8a95967656866707729b7695968aaa7a670a6b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x6b64806495808080a3076a95769b8e767a5667076a958a9b8e8a86aa670a6b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x6b64806495808080a3079e858a859e769e6267079e8576859e8a629e670a6b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x6b64806495808080a3079e7b767b9e76626267079e7b8a7b9e8a9e9e670a6b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e8576859e8a629e67058384946495805c5085056b9c807c7d94b0a485029e8576859e8a629e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e858a859e769e62670583846c649580a4b085056b9c807c7d6c505c85029e858a859e769e6267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b767b9e76626267056b6480847d6cb05c8505837c949c95805cb085029e7b767b9e76626267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b767b9e76626267056b6480847d6cb05c8505837c949c95805cb085029e7b767b9e76626267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e858a859e769e62670583846c649580a4b085056b9c807c7d6c505c85029e858a859e769e6267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e8576859e8a629e67058384946495805c5085056b9c807c7d94b0a485029e8576859e8a629e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b767b9e76626267056b6480847d6cb05c8505837c949c95805cb085029e7b767b9e76626267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0xa6a958a9b8e8a86aa67017b806c80a38044808507a38080807b6c804485066b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0xa729b8a959676568667077b809480a380bc808501a38080807b6c804485066b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e858a859e769e62670583846c649580a4b085056b9c807c7d6c505c85029e858a859e769e6267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b767b9e76626267056b6480847d6cb05c8505837c949c95805cb085029e7b767b9e76626267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e8576859e8a629e67058384946495805c5085056b9c807c7d94b0a485029e8576859e8a629e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0xa729b7695968aaa7a67077b806c80a38044808501a38080807b9480bc85066b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0xa6a95769b8e767a5667017b809480a380bc808507a38080807b9480bc85066b64806495808080a3 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e858a859e769e62670583846c649580a4b085056b9c807c7d6c505c85029e858a859e769e6267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e858a859e769e62670583846c649580a4b085056b9c807c7d6c505c85029e858a859e769e6267 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e8576859e8a629e67058384946495805c5085056b9c807c7d94b0a485029e8576859e8a629e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e7b8a7b9e8a9e9e67056b6480847d9450a48505837c6c9c9580a45085029e7b8a7b9e8a9e9e67 (by decide +kernel)
  · exact circuit pos hf hr hu hv
      0x9e8576859e8a629e67058384946495805c5085056b9c807c7d94b0a485029e8576859e8a629e67 (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem case101 {x y z N s : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    (hu : x%5=(1*s)%5 ∧ y%5=(0*s)%5 ∧ z%5=(1*s)%5) :
    (x%7=0 ∧ y%7=0 ∧ z%7≠0) ∨
      (x%7≠0 ∧ (y%7=(3*x)%7 ∨ y%7=(4*x)%7) ∧ z%7=(4*x)%7) := by
  obtain ⟨t,ht,hv⟩ := chart7 hf h7
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · clear * - ht hv
    omega
  · exact False.elim <| circuit pos hf hr hu hv
      0x5958e8e8e9572aa56790595728e72958eaaaa79078495907d9c7444808501a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30795728e6a65829e626707656a8272958e629e670aa3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a3076596828e957262626707958e8e96657e9e9e670aa3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305958e8e8e9572aa567907656a8272958e629e6706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305889b8c9b88745ca46d0695728e6a65829e626707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30595728e72958eaaaa79076596828e957262626706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30595728e72958eaaaa79076596828e957262626706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305889b8c9b88745ca46d0695728e6a65829e626707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305958e8e8e9572aa567907656a8272958e629e6706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30595728e72958eaaaa79076596828e957262626706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x9c838c6b84908044850a95728e72958eaaaa79078495907d9c74448085079c838c6b8490804485 (by decide +kernel)
  · clear * - ht hv
    omega
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305889b8c9b88745ca46d0695728e6a65829e626707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30595728e72958eaaaa79076596828e957262626706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305958e8e8e9572aa567907656a8272958e629e6706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x9c7d8c95847080bc850a958e8e8e9572aa5679078495907d9c74448085079c7d8c95847080bc85 (by decide +kernel)
  · clear * - ht hv
    omega
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305889b8c9b88745ca46d0695728e6a65829e626707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305889b8c9b88745ca46d0695728e6a65829e626707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305958e8e8e9572aa567907656a8272958e629e6706a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a30588658c65888c5c5c6d06958e8e96657e9e9e6707a3808080a3808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0xa3808080a3808080a305958e8e8e9572aa567907656a8272958e629e6706a3808080a3808080a3 (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem case112 {x y z N s : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    (hu : x%5=(1*s)%5 ∧ y%5=(1*s)%5 ∧ z%5=(2*s)%5) :
    x%7≠0 ∧ ((y%7=(2*x)%7 ∧ z%7=(3*x)%7) ∨
      (y%7=(3*x)%7 ∧ z%7=(2*x)%7)) := by
  obtain ⟨t,ht,hv⟩ := chart7 hf h7
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a3077265766b9676aa86670772658a6b968a567a670a6b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a3076a6b8a658e76865667076a6b76658e8a7aaa670a6b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a3079e858a859e769e6267079e8576859e8a629e670a6b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a3076596828e957262626707958e8e96657e9e9e670a6b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x7b809480a380bc8085056a6b76658e8a7aaa6705958e8e6695866e5697027b809480a380bc8085 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)
  · clear * - ht hv
    omega
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)
  · clear * - ht hv
    omega
  · exact False.elim <| circuit pos hf hr hu hv
      0xa7265766b9676aa8667078495907d9c7444808501a38080807b6c804485066b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x7b809480a380bc8085056a6b76658e8a7aaa6705958e8e6695866e5697027b809480a380bc8085 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x56b6480847d9450a48507a38080807b6c80448508958e8e96657e9e9e67046b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x5958e8e8e9572aa5679079c7d8c95847080bc85076596828e9572626267056b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x9c7d8c95847080bc850a958e8e8e9572aa5679078495907d9c74448085079c7d8c95847080bc85 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x7b809480a380bc8085056a6b76658e8a7aaa6705958e8e6695866e5697027b809480a380bc8085 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x2372658a6b968a567a670f958e8e8e9572aa56791c958e8e96657e9e9e67306b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305889b8c9b88745ca46d069e858a859e769e6267076b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x7b809480a380bc8085236b6480847d9450a4851e958e8e8e9572aa5679077b809480a380bc8085 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x5958e8e8e9572aa5679078495907d9c7444808507958e8e96657e9e9e67056b64806495808080a3 (by decide +kernel)
  · exact False.elim <| circuit pos hf hr hu hv
      0x6b64806495808080a305958e8e8e9572aa5679079e8576859e8a629e67066b64806495808080a3 (by decide +kernel)

end SquareOrbit

/-! ## The four residual classes -/

namespace SquareOrbit

-- First reduce modulo five using signed permutations of the last two
-- coordinates. Four joint projective classes survive the linear tests.
set_option maxHeartbeats 2500000 in
theorem normalize {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1) :
    x%5≠0 ∧ ∃ u v : ℤ,
      (((u=y ∨ u= -y) ∧ (v=z ∨ v= -z)) ∨ ((u=z ∨ u= -z) ∧ (v=y ∨ v= -y))) ∧
      (((u%5=0 ∧ v%5=x%5) ∧
        ((x%7=0 ∧ u%7=0 ∧ v%7≠0) ∨
        (x%7≠0 ∧ (u%7=(3*x)%7 ∨ u%7=(4*x)%7) ∧ v%7=(4*x)%7))) ∨
       ((u%5=x%5 ∧ v%5=(2*x)%5) ∧ x%7≠0 ∧
        ((u%7=(2*x)%7 ∧ v%7=(3*x)%7) ∨
         (u%7=(3*x)%7 ∧ v%7=(2*x)%7)))) := by
  obtain ⟨s,hs,hm⟩ := chart5 hf h5
  have hx := pos _ _ _ hf hr
  rcases hm with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · obtain ⟨a,b,c,e,-,-,hq,ht⟩ := transport hf hr 5 (-1) 6 (-6) 2 3 2 (-2) 2 3 (by decide) (by clear * - m;omega)
    obtain ⟨d,f,g,h,-,-,hq',ht'⟩ := transport hf hr 5 (-1) (-6) 6 (-2) 3 2 2 2 3 (by decide) (by clear * - m;omega)
    have := pos _ _ _ hq ht
    have hp := pos _ _ _ hq' ht'
    exfalso
    linarith only [hx,e,h,this,hp]
  · obtain ⟨a,b,c,e,-,-,hq,ht⟩ := transport hf hr 5 (-1) 6 6 2 3 (-2) 2 (-2) 3 (by decide) (by clear * - m;omega)
    obtain ⟨d,f,g,h,-,-,hq',ht'⟩ := transport hf hr 5 (-1) (-6) (-6) (-2) 3 (-2) (-2) (-2) 3 (by decide) (by clear * - m;omega)
    have := pos _ _ _ hq ht
    have hp := pos _ _ _ hq' ht'
    exfalso
    linarith only [hx,e,h,this,hp]
  · exact False.elim (case100 pos hf hr h7 m)
  · have e : x^2+3*y^2+3*z^2=N := by linarith only [hf]
    have H := case101 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,y,z,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩,Or.inl ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*y^2+3*(-z)^2=N := by linarith only [hf]
    have H := case101 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,y,(-z),Or.inl ⟨Or.inl rfl,Or.inr rfl⟩,Or.inl ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*z^2+3*y^2=N := by linarith only [hf]
    have H := case101 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,z,y,Or.inr ⟨Or.inl rfl,Or.inl rfl⟩,Or.inl ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*y^2+3*z^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,y,z,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*y^2+3*(-z)^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,y,(-z),Or.inl ⟨Or.inl rfl,Or.inr rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*z^2+3*y^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,z,y,Or.inr ⟨Or.inl rfl,Or.inl rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*(-z)^2+3*y^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,(-z),y,Or.inr ⟨Or.inr rfl,Or.inl rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*z^2+3*(-y)^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,z,(-y),Or.inr ⟨Or.inl rfl,Or.inr rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*(-z)^2+3*(-y)^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,(-z),(-y),Or.inr ⟨Or.inr rfl,Or.inr rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*z^2+3*(-y)^2=N := by linarith only [hf]
    have H := case101 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,z,(-y),Or.inr ⟨Or.inl rfl,Or.inr rfl⟩,Or.inl ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*(-y)^2+3*z^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,(-y),z,Or.inl ⟨Or.inr rfl,Or.inl rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩
  · have e : x^2+3*(-y)^2+3*(-z)^2=N := by linarith only [hf]
    have H := case112 (s:=x) pos e hr h7 (by clear * - m;omega)
    exact ⟨by clear * - hs m;omega,(-y),(-z),Or.inl ⟨Or.inr rfl,Or.inr rfl⟩,Or.inr ⟨by clear * - hs m;omega,H⟩⟩

end SquareOrbit

namespace SquareOrbit

theorem at_axis {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (hx : x%7=0) (hy : y%7=0) :
    x%5≠0 ∧ y%5=0 := by
  obtain ⟨hn,a,b,sw,h⟩ := normalize pos h5 h7 hf hr
  refine ⟨hn,?_⟩
  rcases h with ⟨⟨hz,_⟩,⟨_,_,hb⟩|⟨hs,_⟩⟩ | ⟨_,hs,_⟩
  · rcases sw with ⟨ha,_⟩|⟨_,ha⟩
    · clear * - ha hz
      omega
    · clear * - hy hb ha
      omega
  · exact False.elim (hs hx)
  · exact False.elim (hs hx)

theorem no_six {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (hx : x%7≠0) (hz : z%7=(6*x)%7) : False := by
  obtain ⟨_,a,b,sw,h⟩ := normalize pos h5 h7 hf hr
  have no (v : ℤ) (e : v=z ∨ v= -z)
      (hv : v%7=(2*x)%7 ∨ v%7=(3*x)%7 ∨ v%7=(4*x)%7) : False := by
    clear * - hz hx e hv
    omega
  rcases h with ⟨_,⟨hs,_⟩|⟨_,ha,hb⟩⟩ | ⟨_,_,hc⟩
  · exact hx hs
  · rcases sw with ⟨_,e⟩|⟨e,_⟩
    · exact no b e (Or.inr (Or.inr hb))
    · exact no a e (Or.inr ha)
  · rcases sw with ⟨_,e⟩|⟨e,_⟩
    · exact no b e (by rcases hc with q|q;exact Or.inr (Or.inl q.2);exact Or.inl q.2)
    · exact no a e (by rcases hc with q|q;exact Or.inl q.1;exact Or.inr (Or.inl q.1))

theorem pair23 {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (hx : x%7≠0) (he : (y%7=(2*x)%7 ∧ z%7=(3*x)%7) ∨
      (y%7=(3*x)%7 ∧ z%7=(2*x)%7)) :
    x%5≠0 ∧ ((y%5=x%5 ∧ z%5=(2*x)%5) ∨ (z%5=x%5 ∧ y%5=(2*x)%5)) := by
  obtain ⟨hn,a,b,sw,h⟩ := normalize pos h5 h7 hf hr
  have nc {w u : ℤ} (hw : w%7=(2*x)%7) (hu : u%7=(3*x)%7 ∨ u%7=(4*x)%7)
      (e : u=w ∨ u= -w) : False := by
    clear * - hw hu hx e
    omega
  have same {w u : ℤ} (hw : w%7=(2*x)%7 ∨ w%7=(3*x)%7)
      (hu : u%7=(2*x)%7 ∨ u%7=(3*x)%7) (e : u=w ∨ u= -w) : u=w := by
    rcases e with h|rfl
    · exact h
    · clear * - hw hu hx
      omega
  refine ⟨hn,?_⟩
  rcases h with ⟨_,⟨hs,_⟩|⟨_,ha,hb⟩⟩ | ⟨q,_,hc⟩
  · exact False.elim (hx hs)
  · exfalso
    rcases sw with ⟨e,f⟩|⟨e,f⟩ <;> rcases he with h|h
    · exact nc h.1 ha e
    · exact nc h.2 (Or.inr hb) f
    · exact nc h.1 (Or.inr hb) f
    · exact nc h.2 ha e
  · have split {u v : ℤ} (h : (u%7=(2*x)%7 ∧ v%7=(3*x)%7) ∨
        (u%7=(3*x)%7 ∧ v%7=(2*x)%7)) :
        (u%7=(2*x)%7 ∨ u%7=(3*x)%7) ∧ (v%7=(2*x)%7 ∨ v%7=(3*x)%7) := by
      rcases h with h|h
      · exact ⟨Or.inl h.1,Or.inr h.2⟩
      · exact ⟨Or.inr h.1,Or.inl h.2⟩
    rcases sw with ⟨e,f⟩ | ⟨e,f⟩
    · rw [same (split he).1 (split hc).1 e,same (split he).2 (split hc).2 f] at q
      exact Or.inl q
    · rw [same (split he).2 (split hc).1 e,same (split he).1 (split hc).2 f] at q
      exact Or.inr q

end SquareOrbit

/-! ## Forced moves at five -/

namespace SquareOrbit

set_option maxHeartbeats 4000000 in
theorem rejectB {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=0 ∧ z%5=x%5 ∧ x%7≠0 ∧ y%7=(3*x)%7 ∧ z%7=(4*x)%7) :
    False := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    (-1) 6 6 2 3 (-2) 2 (-2) 3 (by decide) (by clear * - u2 u3; omega)
  have e : X%7≠0 ∧ Y%7=(4*X)%7 ∧ Z%7=(6*X)%7 := by
    clear * - hx hy hz u4 u5 u6
    omega
  exact no_six pos h5 h7 eq r e.1 e.2.2

set_option maxHeartbeats 4000000 in
theorem fromA {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=0 ∧ z%5=x%5 ∧ x%7=0 ∧ y%7=0 ∧ z%7≠0) :
    ∃ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N ∧ X%3=1 ∧
      (X%5≠0 ∧ Y%5=X%5 ∧ Z%5=(2*X)%5 ∧ X%7≠0 ∧ Y%7=(3*X)%7 ∧ Z%7=(2*X)%7) ∧
      5*X=(-1)*x+6*y+6*z ∧ 5*Y=(-2)*x+2*y+(-3)*z ∧ 5*Z=2*x+3*y+(-2)*z := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    (-1) 6 6 (-2) 2 (-3) 2 3 (-2) (by decide) (by clear * - u2 u3; omega)
  have e : X%7≠0 ∧ Y%7=(3*X)%7 ∧ Z%7=(2*X)%7 ∧ (X+Y-Z)%5=0 := by
    clear * - hx hy hz u4 u5 u6
    omega
  rcases e with ⟨a,b,c,d⟩
  have w := pair23 pos h5 h7 eq r a (Or.inr ⟨b,c⟩)
  refine ⟨X,Y,Z,eq,r,⟨w.1,?_,?_,a,b,c⟩,hx,hy,hz⟩ <;> clear * - d w <;> omega

set_option maxHeartbeats 4000000 in
theorem fromD {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(3*x)%7 ∧ z%7=(2*x)%7) :
    ∃ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N ∧ X%3=1 ∧
      (X%5≠0 ∧ Y%5=0 ∧ Z%5=X%5 ∧ X%7=0 ∧ Y%7=0 ∧ Z%7≠0) ∧
      5*X=(-1)*x+(-6)*y+6*z ∧ 5*Y=(-2)*x+(-2)*y+(-3)*z ∧ 5*Z=2*x+(-3)*y+(-2)*z := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    (-1) (-6) 6 (-2) (-2) (-3) 2 (-3) (-2) (by decide) (by clear * - u2 u3; omega)
  have e : X%7=0 ∧ Y%7=0 ∧ Z%7≠0 ∧ (X+Y-Z)%5=0 := by
    clear * - hx hy hz u4 u5 u6
    omega
  rcases e with ⟨a,b,c,d⟩
  have w := at_axis pos h5 h7 eq r a b
  refine ⟨X,Y,Z,eq,r,⟨w.1,?_,?_,a,b,c⟩,hx,hy,hz⟩ <;> clear * - d w <;> omega

set_option maxHeartbeats 4000000 in
theorem stayD {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(3*x)%7 ∧ z%7=(2*x)%7) :
    ∃ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N ∧ X%3=1 ∧
      (X%5≠0 ∧ Y%5=X%5 ∧ Z%5=(2*X)%5 ∧ X%7≠0 ∧ Y%7=(3*X)%7 ∧ Z%7=(2*X)%7) ∧
      5*X=5*x+0*y+0*z ∧ 5*Y=0*x+3*y+(-4)*z ∧ 5*Z=0*x+(-4)*y+(-3)*z := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    5 0 0 0 3 (-4) 0 (-4) (-3) (by decide) (by clear * - u2 u3; omega)
  have e : X%7≠0 ∧ Y%7=(3*X)%7 ∧ Z%7=(2*X)%7 ∧ (Y+2*Z)%5=0 := by
    clear * - hx hy hz u4 u5 u6
    omega
  rcases e with ⟨a,b,c,d⟩
  have w := pair23 pos h5 h7 eq r a (Or.inr ⟨b,c⟩)
  refine ⟨X,Y,Z,eq,r,⟨w.1,?_,?_,a,b,c⟩,hx,hy,hz⟩ <;> clear * - d w <;> omega

set_option maxHeartbeats 4000000 in
theorem stayC {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(2*x)%7 ∧ z%7=(3*x)%7) :
    ∃ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N ∧ X%3=1 ∧
      (X%5≠0 ∧ Y%5=X%5 ∧ Z%5=(2*X)%5 ∧ X%7≠0 ∧ Y%7=(2*X)%7 ∧ Z%7=(3*X)%7) ∧
      5*X=(-1)*x+(-6)*y+6*z ∧ 5*Y=(-2)*x+3*y+2*z ∧ 5*Z=2*x+2*y+3*z := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    (-1) (-6) 6 (-2) 3 2 2 2 3 (by decide) (by clear * - u2 u3; omega)
  have e : X%7≠0 ∧ Y%7=(2*X)%7 ∧ Z%7=(3*X)%7 ∧ (X+Y-Z)%5=0 := by
    clear * - hx hy hz u4 u5 u6
    omega
  rcases e with ⟨a,b,c,d⟩
  have w := pair23 pos h5 h7 eq r a (Or.inl ⟨b,c⟩)
  refine ⟨X,Y,Z,eq,r,⟨w.1,?_,?_,a,b,c⟩,hx,hy,hz⟩ <;> clear * - d w <;> omega

set_option maxHeartbeats 4000000 in
theorem turnC {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (u : x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(2*x)%7 ∧ z%7=(3*x)%7) :
    ∃ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N ∧ X%3=1 ∧
      (X%5≠0 ∧ Y%5=X%5 ∧ Z%5=(2*X)%5 ∧ X%7≠0 ∧ Y%7=(2*X)%7 ∧ Z%7=(3*X)%7) ∧
      5*X=5*x+0*y+0*z ∧ 5*Y=0*x+4*y+3*z ∧ 5*Z=0*x+3*y+(-4)*z := by
  rcases u with ⟨-,u2,u3,u4,u5,u6⟩
  obtain ⟨X,Y,Z,hx,hy,hz,eq,r⟩ := transport hf hr 5
    5 0 0 0 4 3 0 3 (-4) (by decide) (by clear * - u2 u3; omega)
  have e : X%7≠0 ∧ Y%7=(2*X)%7 ∧ Z%7=(3*X)%7 ∧ (Z-2*Y)%5=0 := by
    clear * - hx hy hz u4 u5 u6
    omega
  rcases e with ⟨a,b,c,d⟩
  have w := pair23 pos h5 h7 eq r a (Or.inl ⟨b,c⟩)
  refine ⟨X,Y,Z,eq,r,⟨w.1,?_,?_,a,b,c⟩,hx,hy,hz⟩ <;> clear * - d w <;> omega

end SquareOrbit

/-! ## Bounded orbits -/

namespace SquareOrbit

/-- Increasing 5-adic divisibility in the characteristic recurrence of a rotation. -/
theorem stabilizes (D C W : ℤ) (hd : 5 ∣ D) (hc : 5 ∣ W*C-1)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → (5 : ℤ)^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : (5 : ℤ)^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : (5 : ℤ)^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul hd f
    have r : (5 : ℤ)^(k+1) ∣ (W*C-1)*(a (i+2)-a (i+1)) := by
      rw [pow_succ']
      exact mul_dvd_mul hc e₂
    have m := dvd_sub (dvd_mul_of_dvd_right l W) r
    rw [show W*(C*(a (i+2)-a (i+1))) - (W*C-1)*(a (i+2)-a (i+1)) =
      a (i+2)-a (i+1) by ring] at m
    exact m

/-- On a bounded orbit, three consecutive equal first coordinates must occur. -/
theorem stagnant {N : ℤ} {S : ℤ → ℤ → ℤ → Prop}
    (norms : ∀ x y z, S x y z → x^2+3*y^2+3*z^2=N)
    (D C W a b c d e f g h i : ℤ) (hd : 5 ∣ D) (hc : 5 ∣ W*C-1)
    (next : ∀ x y z, S x y z → ∃ X Y Z : ℤ, S X Y Z ∧ D*X=a*x+b*y+c*z ∧
      D*Y=d*x+e*y+f*z ∧ D*Z=g*x+h*y+i*z)
    (char : ∀ x y z l m n u v w X : ℤ, D*l=a*x+b*y+c*z → D*m=d*x+e*y+f*z →
      D*n=g*x+h*y+i*z → D*u=a*l+b*m+c*n → D*v=d*l+e*m+f*n → D*w=g*l+h*m+i*n →
      D*X=a*u+b*v+c*w → D*(X-x)=C*(u-l))
    {x y z : ℤ} (start : S x y z) :
    ∃ X Y Z U V : ℤ, S X Y Z ∧ D*X=a*X+b*Y+c*Z ∧ D*U=d*X+e*Y+f*Z ∧
      D*V=g*X+h*Y+i*Z ∧ D*X=a*X+b*U+c*V := by
  let T := {r : ℤ × ℤ × ℤ // S r.1 r.2.1 r.2.2}
  have go (r : T) : ∃ s : T, D*s.val.1=a*r.val.1+b*r.val.2.1+c*r.val.2.2 ∧
      D*s.val.2.1=d*r.val.1+e*r.val.2.1+f*r.val.2.2 ∧
      D*s.val.2.2=g*r.val.1+h*r.val.2.1+i*r.val.2.2 := by
    obtain ⟨X,Y,Z,hs,hx,hy,hz⟩ := next _ _ _ r.property
    exact ⟨⟨⟨X,Y,Z⟩,hs⟩,hx,hy,hz⟩
  choose F hF using go
  let r : ℕ → T := fun j => F^[j] ⟨⟨x,y,z⟩,start⟩
  let X := fun j => (r j).val.1
  let Y := fun j => (r j).val.2.1
  let Z := fun j => (r j).val.2.2
  have step (j : ℕ) : D*X (j+1)=a*X j+b*Y j+c*Z j ∧
      D*Y (j+1)=d*X j+e*Y j+f*Z j ∧ D*Z (j+1)=g*X j+h*Y j+i*Z j := by
    have eq : r (j+1)=F (r j) := Function.iterate_succ_apply' _ _ _
    unfold X Y Z
    rw [eq]
    exact hF _
  have recur (j : ℕ) : D*(X (j+3)-X j)=C*(X (j+2)-X (j+1)) := by
    exact char _ _ _ _ _ _ _ _ _ _ (step j).1 (step j).2.1 (step j).2.2
      (step (j+1)).1 (step (j+1)).2.1 (step (j+1)).2.2 (step (j+2)).1
  have bound (j : ℕ) : (X j).natAbs ≤ N.natAbs := by
    have hq : X j^2+3*Y j^2+3*Z j^2=N := norms _ _ _ (r j).property
    have hsq : X j^2≤N := by linarith [sq_nonneg (Y j),sq_nonneg (Z j)]
    have := Int.le_self_sq (X j)
    have h := Int.le_self_sq (-X j)
    rw [neg_sq] at h
    omega
  let j := N.natAbs+N.natAbs
  have eq (k : ℕ) (hk : j≤k) : X (k+1)=X k := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (stabilizes D C W hd hc X recur j k hk)
    rw [Int.natAbs_pow]
    apply lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (bound _) (bound _)))
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 5) j)
  have g1 := step j
  have g2 := (step (j+1)).1
  rw [eq j le_rfl] at g1
  rw [eq (j+1) (by omega),eq j le_rfl] at g2
  exact ⟨X j,Y j,Z j,Y (j+1),Z (j+1),(r j).property,g1.1,g1.2.1,g1.2.2,g2⟩

end SquareOrbit

namespace SquareOrbit

-- The three moves A → D → D → A give a rotation of denominator 125.
set_option maxHeartbeats 3000000 in
theorem no_A {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6) (ho : N%8=1)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (ha : x%5≠0 ∧ y%5=0 ∧ z%5=x%5 ∧ x%7=0 ∧ y%7=0 ∧ z%7≠0) : False := by
  let S := fun x y z : ℤ => x^2+3*y^2+3*z^2=N ∧ x%3=1 ∧
    x%5≠0 ∧ y%5=0 ∧ z%5=x%5 ∧ x%7=0 ∧ y%7=0 ∧ z%7≠0
  have next (x y z : ℤ) (h : S x y z) : ∃ X Y Z : ℤ, S X Y Z ∧
      125*X=101*x+(-96)*y+84*z ∧ 125*Y=32*x+3*y+(-112)*z ∧ 125*Z=28*x+112*y+27*z := by
    obtain ⟨l,m,n,eq₁,r₁,q₁,h1,h2,h3⟩ := fromA pos h5 h7 h.1 h.2.1 h.2.2
    obtain ⟨a,b,c,eq₂,r₂,q₂,h4,h5',h6⟩ := stayD pos h5 h7 eq₁ r₁ q₁
    obtain ⟨X,Y,Z,eq₃,r₃,q₃,h7',h8,h9⟩ := fromD pos h5 h7 eq₂ r₂ q₂
    exact ⟨X,Y,Z,⟨eq₃,r₃,q₃⟩,by
      clear * - h1 h2 h3 h4 h5' h6 h7' h8 h9
      constructor
      · linarith
      constructor <;> linarith⟩
  obtain ⟨X,Y,Z,U,V,hs,h1,h2,h3,h4⟩ := stagnant (N:=N) (S:=S)
    (fun _ _ _ h => h.1) 125 131 1 101 (-96) 84 32 3 (-112) 28 112 27
    (by decide) (by decide) next (by
      intro x y z l m n u v w X h1 h2 h3 h4 h5 h6 h7
      linarith only [h1,h2,h3,h4,h5,h6,h7]) (x:=x) (y:=y) (z:=z) ⟨hf,hr,ha⟩
  have ey : Y=0 := by linarith only [h1,h2,h3,h4]
  have ex : 2*X=7*Z := by linarith only [h1,h2,h3,h4]
  obtain ⟨t,et⟩ := (show 2 ∣ Z by omega)
  have ee : 61*t^2=N := by
    have hh := hs.1
    rw [show X=7*t by omega,ey,et] at hh
    linarith only [hh]
  have ht : t^2%8=0 ∨ t^2%8=1 ∨ t^2%8=4 := by
    rw [sq,Int.mul_emod]
    have h : 0≤t%8 := by omega
    have h' : t%8<8 := by omega
    interval_cases t%8 <;> decide
  clear * - ht ho ee
  omega

-- The two moves in C give a rotation of denominator 25.
set_option maxHeartbeats 2500000 in
theorem no_C {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6) (ho : N%8=1)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1)
    (ha : x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(2*x)%7 ∧ z%7=(3*x)%7) : False := by
  let S := fun x y z : ℤ => x^2+3*y^2+3*z^2=N ∧ x%3=1 ∧
    x%5≠0 ∧ y%5=x%5 ∧ z%5=(2*x)%5 ∧ x%7≠0 ∧ y%7=(2*x)%7 ∧ z%7=(3*x)%7
  have next (x y z : ℤ) (h : S x y z) : ∃ X Y Z : ℤ, S X Y Z ∧
      25*X=(-5)*x+(-30)*y+30*z ∧ 25*Y=(-2)*x+18*y+17*z ∧ 25*Z=(-14)*x+1*y+(-6)*z := by
    obtain ⟨l,m,n,eq₁,r₁,q₁,h1,h2,h3⟩ := stayC pos h5 h7 h.1 h.2.1 h.2.2
    obtain ⟨X,Y,Z,eq₂,r₂,q₂,h4,h5',h6⟩ := turnC pos h5 h7 eq₁ r₁ q₁
    exact ⟨X,Y,Z,⟨eq₂,r₂,q₂⟩,by
      clear * - h1 h2 h3 h4 h5' h6
      constructor
      · linarith
      constructor <;> linarith⟩
  obtain ⟨X,Y,Z,U,V,hs,h1,h2,h3,h4⟩ := stagnant (N:=N) (S:=S)
    (fun _ _ _ h => h.1) 25 7 3 (-5) (-30) 30 (-2) 18 17 (-14) 1 (-6)
    (by decide) (by decide) next (by
      intro x y z l m n u v w X h1 h2 h3 h4 h5 h6 h7
      linarith only [h1,h2,h3,h4,h5,h6,h7]) (x:=x) (y:=y) (z:=z) ⟨hf,hr,ha⟩
  have ey : Y=3*Z := by linarith only [h1,h2,h3,h4]
  have ex : X= -2*Z := by linarith only [h1,h2,h3,h4]
  have ee : 34*Z^2=N := by
    have hh := hs.1
    rw [ex,ey] at hh
    linarith only [hh]
  clear * - ee ho
  omega

end SquareOrbit

namespace SquareOrbit

theorem no_orbit {N : ℤ}
    (pos : ∀ X Y Z : ℤ, X^2+3*Y^2+3*Z^2=N → X%3=1 → 0<X)
    (h5 : N%5=1 ∨ N%5=4) (h7 : N%7=3 ∨ N%7=5 ∨ N%7=6) (ho : N%8=1)
    {x y z : ℤ} (hf : x^2+3*y^2+3*z^2=N) (hr : x%3=1) : False := by
  obtain ⟨hn,u,v,sw,good⟩ := normalize pos h5 h7 hf hr
  have eq : x^2+3*u^2+3*v^2=N := by
    rcases sw with ⟨e|e,d|d⟩|⟨e|e,d|d⟩ <;> rw [e,d] <;> linarith only [hf]
  rcases good with ⟨⟨a,b⟩,⟨c,d,e⟩|⟨c,d|d,e⟩⟩ | ⟨⟨a,b⟩,c,⟨d,e⟩|⟨d,e⟩⟩
  · exact no_A pos h5 h7 ho eq hr ⟨hn,a,b,c,d,e⟩
  · exact rejectB pos h5 h7 eq hr ⟨hn,a,b,c,d,e⟩
  · have eq' : x^2+3*(-u)^2+3*v^2=N := by rw [neg_sq];exact eq
    exact rejectB pos h5 h7 eq' hr ⟨hn,by clear * - a;omega,b,c,by clear * - d;omega,e⟩
  · exact no_C pos h5 h7 ho eq hr ⟨hn,a,b,c,d,e⟩
  · obtain ⟨X,Y,Z,q,r,g,_⟩ := fromD pos h5 h7 eq hr ⟨hn,a,b,c,d,e⟩
    exact no_A pos h5 h7 ho q r g

open Pentagon

theorem simultaneous {n : ℕ}
    (h5 : (24*n+1)%5=1 ∨ (24*n+1)%5=4)
    (h7 : (24*n+1)%7=3 ∨ (24*n+1)%7=5 ∨ (24*n+1)%7=6) :
    ∃ x y z : ℕ, x^2+y^2+z*(3*z-1)/2=n := by
  let N : ℤ := 24*n+1
  by_contra h
  have pos : ∀ x y z : ℤ, x^2+3*y^2+3*z^2=N → x%3=1 → 0<x := by
    intro x y z hf hr
    by_contra! hx
    have he : 2 ∣ z := by
      have := square4 x
      have := square4 y
      have := square4 z
      have : N%4=1 := by unfold N;omega
      clear h h5 h7
      omega
    obtain ⟨w,hw⟩ := he
    have eq : (-x)^2+3*y^2+12*w^2=24*(n:ℤ)+1 := by
      rw [hw] at hf
      change _=N
      linarith only [hf]
    exact h (ordinary_two eq (by omega) (by omega))
  obtain ⟨x,y,z,hf,hx⟩ := form2 (m:=24*n+1) (by omega)
  have q : x^2+3*y^2+3*(2*z)^2=N := by
    push_cast at hf
    unfold N
    linarith only [hf]
  have r : x%3=1 := by
    have h0 : x%3≠0 := by
      have ht := square3 x
      have : N%3=1 := by unfold N;omega
      clear * - q this ht
      omega
    by_contra! he
    push_cast at hf
    exact h (ordinary_two hf hx (by omega))
  have h5' : N%5=1 ∨ N%5=4 := by unfold N;omega
  have h7' : N%7=3 ∨ N%7=5 ∨ N%7=6 := by unfold N;omega
  exact no_orbit pos h5' h7' (by unfold N;omega) q r

end SquareOrbit

/-! ## Kernel verification of the finite range -/

namespace SquareFinite

/-- Cover one interval by a moving bit mask. All bits may be discarded above d. -/
theorem sweep {b k i x j d : ℕ} :
    let pen := fun z : ℕ => z*(3*z-1)/2
    let width := fun y : ℕ => 2*y+1
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 0 (fun l t => t ||| (1 <<< (l*l)))
    let P : ℕ → ℕ := Nat.rec 0 (fun l t => t ||| (T (x+1) <<< pen l))
    let A := P (j+1) &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, (b+k)^2≤n → n<(b+i)^2 → ∃ t y z : ℕ, t^2+y^2+z*(3*z-1)/2=n := by
  intro pen width low T P A B ok
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t : ℕ, t^2=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< (l*l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨l,by rw [sq];omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z : ℕ, t^2+pen z=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T (x+1) <<< pen l) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨t,ht⟩ := ts (x+1) (n-pen l) h.2
      exact ⟨t,l,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) :
      ∃ t y' z : ℕ, t^2+(y')^2+pen z=y^2+n := by
    rw [show A=P (j+1) &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps (j+1) n h.1
    exact ⟨t,y,z,by omega⟩
  have jump (y : ℕ) : (y+1)^2=y^2+width y := by unfold width;ring
  have pb {l n : ℕ} (h : (B l).testBit n) :
      ∃ t y z : ℕ, t^2+y^2+pen z=(b+l)^2+n := by
    induction l generalizing n with
    | zero => exact pa h b
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact pa h _
      obtain ⟨t,y,z,e⟩ := ih h
      exact ⟨t,y,z,by rw [← Nat.add_assoc b l 1,jump];omega⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := Nat.pow_le_pow_left (show b+0≤b+k by omega) 2
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& B i) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<(b+i)^2
    · exact ih hc.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2
      omega
    let s := n-(b+i)^2
    have ht : s < width (b+i) := by
      rw [← Nat.add_assoc b i 1,jump] at he
      unfold s
      omega
    have low_bit : (low (width (b+i))).testBit s = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit s) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    obtain ⟨t,y,z,e⟩ := pb eq
    exact ⟨t,y,z,by rw [e];unfold s;omega⟩

end SquareFinite

namespace SquareFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem billion : ∀ n : ℕ, n≤1000000000 → ∃ x y z : ℕ, x^2+y^2+z*(3*z-1)/2=n := by
  intro n hn
  by_cases h0 : n<4840000
  · exact sweep (b:=0) (k:=0) (i:=2200) (x:=326) (j:=263) (d:=111818)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h1 : n<19360000
  · exact sweep (b:=2151) (k:=49) (i:=2249) (x:=489) (j:=394) (d:=361555)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h2 : n<43560000
  · exact sweep (b:=4353) (k:=47) (i:=2247) (x:=589) (j:=475) (d:=549340)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h3 : n<77440000
  · exact sweep (b:=6558) (k:=42) (i:=2242) (x:=685) (j:=685) (d:=635670)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h4 : n<121000000
  · exact sweep (b:=8758) (k:=42) (i:=2242) (x:=724) (j:=724) (d:=903980)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h5 : n<174240000
  · exact sweep (b:=10961) (k:=39) (i:=2239) (x:=975) (j:=786) (d:=972817)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h6 : n<237160000
  · exact sweep (b:=13148) (k:=52) (i:=2252) (x:=1001) (j:=807) (d:=1466635)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h7 : n<309760000
  · exact sweep (b:=15359) (k:=41) (i:=2241) (x:=1149) (j:=927) (d:=1389533)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h8 : n<392040000
  · exact sweep (b:=17558) (k:=42) (i:=2242) (x:=1194) (j:=963) (d:=1690539)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h9 : n<484000000
  · exact sweep (b:=19754) (k:=46) (i:=2246) (x:=1249) (j:=1007) (d:=1992340)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h10 : n<585640000
  · exact sweep (b:=21945) (k:=55) (i:=2255) (x:=1236) (j:=997) (d:=2430035)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h11 : n<696960000
  · exact sweep (b:=24156) (k:=44) (i:=2244) (x:=1251) (j:=1251) (d:=2165785)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h12 : n<817960000
  · exact sweep (b:=26349) (k:=51) (i:=2251) (x:=1267) (j:=1267) (d:=2759163)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h13 : n<882090000
  · exact sweep (b:=28559) (k:=41) (i:=1141) (x:=1539) (j:=1241) (d:=2423468)
      (by decide +kernel) n (by omega) (by omega)
  by_cases h14 : n<948640000
  · exact sweep (b:=29652) (k:=48) (i:=1148) (x:=1314) (j:=1314) (d:=2921538)
      (by decide +kernel) n (by omega) (by omega)
  exact sweep (b:=30750) (k:=50) (i:=873) (x:=1433) (j:=1156) (d:=3149235)
      (by decide +kernel) n (by omega) (by omega)

end SquareFinite

open Pentagon

theorem covered {n : ℕ} (h : n ≤ 10^9 ∨ ¬Squarefree (24*n+1) ∨
    (((24*n+1)%5=1 ∨ (24*n+1)%5=4) ∧
     ((24*n+1)%7=3 ∨ (24*n+1)%7=5 ∨ (24*n+1)%7=6))) :
    ∃ x y z : ℕ, x^2+y^2+z*(3*z-1)/2=n := by
  rcases h with h|h|⟨a,b⟩
  · exact SquareFinite.billion n h
  · exact two_squares_repeated h
  · exact SquareOrbit.simultaneous a b

/-- An oriented point, including the possibility of pentagonal index zero. -/
theorem oriented {n : ℕ} {x y z : ℤ}
    (hf : x^2+3*y^2+3*z^2=24*(n:ℤ)+1) (hr : x%3=1) (hx : x≤1) :
    ∃ a b k : ℕ, a^2+b^2+k*(3*k-1)/2=n := by
  have hz : 2 ∣ z := by
    have := square4 x
    have := square4 y
    have := square4 z
    omega
  obtain ⟨w,hw⟩ := hz
  rw [hw] at hf
  by_cases h : x=1
  · have q : y^2+4*w^2=8*(n:ℤ) := by rw [h] at hf;linarith
    obtain ⟨u,hu⟩ := (show 2 ∣ y by have := square4 y;omega)
    rw [hu] at q
    have hp : u%2=w%2 := by
      have := square4 u
      have := square4 w
      have he : u^2+w^2=2*(n:ℤ) := by linarith
      omega
    obtain ⟨a,ha⟩ := (show 2 ∣ u+w by omega)
    obtain ⟨b,hb⟩ := (show 2 ∣ u-w by omega)
    have eq : a.natAbs^2+b.natAbs^2=n := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [sq_abs,sq_abs]
      rw [show u=a+b by omega,show w=a-b by omega] at q
      linarith
    exact ⟨a.natAbs,b.natAbs,0,by simpa using eq⟩
  exact ordinary_two (x:=-x) (y:=y) (z:=w) (by rw [neg_sq];linarith) (by omega) (by omega)

/-- Exactly one of 5 and 7 has a nonzero square root of -N. -/
def H1 : Prop := ∀ N : ℕ, 24000000001<N → N%24=1 → Squarefree N →
    (((N%5=1 ∨ N%5=4) ∧ N%7≠3 ∧ N%7≠5 ∧ N%7≠6) ∨
     ((N%7=3 ∨ N%7=5 ∨ N%7=6) ∧ N%5≠1 ∧ N%5≠4)) →
    ∃ x y z : ℤ, x^2+3*y^2+3*z^2=N ∧ x%3=1 ∧ x≤1

/-- Neither of 5 and 7 has a nonzero square root of -N. -/
def H2 : Prop := ∀ N : ℕ, 24000000001<N → N%24=1 → Squarefree N →
    N%5≠1 → N%5≠4 → N%7≠3 → N%7≠5 → N%7≠6 →
    ∃ x y z : ℤ, x^2+3*y^2+3*z^2=N ∧ x%3=1 ∧ x≤1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160326.main := by
  intro one none n
  by_cases h : n ≤ 10^9
  · exact covered (Or.inl h)
  let N := 24*n+1
  by_cases s : Squarefree N
  · have hN : 24000000001<N := by unfold N;omega
    have hr : N%24=1 := by unfold N;omega
    by_cases a : (N%5=1 ∨ N%5=4) ∧ (N%7=3 ∨ N%7=5 ∨ N%7=6)
    · exact covered (Or.inr (Or.inr a))
    have pt : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=N ∧ x%3=1 ∧ x≤1 := by
      by_cases b : N%5=1 ∨ N%5=4 ∨ N%7=3 ∨ N%7=5 ∨ N%7=6
      · exact one N hN hr s (by clear * - a b;omega)
      exact none N hN hr s (by clear * - b;omega) (by clear * - b;omega)
        (by clear * - b;omega) (by clear * - b;omega) (by clear * - b;omega)
    obtain ⟨x,y,z,hf,hx,hl⟩ := pt
    unfold N at hf
    push_cast at hf
    exact oriented hf hx hl
  · exact covered (Or.inr (Or.inl s))

end OMA.R_oeis_a160326_R2
