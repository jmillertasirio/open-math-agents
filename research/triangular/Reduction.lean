import OMAReductions.R_OeisA240088_conjecture_R3

/-!
# Ordinary pentagonal numbers at primes and at products of two primes

The parent reduction by @andrewleber supplies the three-squares theorem
and settles nonsquarefree arguments. We prove the full prime case of H1
and restrict the remaining products m = pq in three independent ways.

* A binary representation m = a²+3b² with b positive suffices, even
  when the first choices of signs give a negative pentagonal index.
  Strip powers of 3 using the norm x²+2y². The existence proof for
  primes adapts @deepqntm's proofs/mo-302507.R1.H2.lean.
* We verify every n ≤ 10^9 by shifts on bitsets. For larger arguments
  the necessary inequalities on the three squares force a point with
  a particular residue pattern at 3. This gives m = x²+9y²+18z².
  Another binary rotation makes y or z a unit at 3. Two narrow regions
  remain, according to whether the residual norm y²+2z² is a unit.
* At each prime l from 5 to 331, even one square root of -2m modulo l
  would produce a solution. The root places a point of norm 2m in a
  plane with isotropic normal, including when l divides m. A quaternion
  matrix of denominator l on that plane gives more inequalities. We also
  follow reflections of denominator 3 and transport the plane along them.
  Every route ends at a contradiction between strict linear inequalities
  or forces a fixed line. Squarefreeness and the size bound exclude the
  latter. The finite tables are certificates. All moves, circuits,
  returns, and the coverage of the planes are checked by kernel reduction.

The reflection argument builds on my work on the even-square variant
oeis-a160325. Here a single normal suffices and there is no mod 4 sign test.
-/

namespace OMA.R_OeisA240088_conjecture_R3_H1_R1

/-- The sector with 3 dividing z, so the residual norm is a unit at 3. -/
def H1 : Prop := ∀ p q x y z : ℕ,
    p.Prime → q.Prime → 331<p → p<q → p%6=5 → q%6=5 → 6000000001<p*q →
    (∀ l ∈ [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,
        113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
        227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331],
      ∀ r : ZMod l, r^2≠-2*((p*q : ℕ) : ZMod l)) →
    x^2+9*y^2+18*z^2=p*q → x%3=1 → 3*y+6*z+7≤x →
    y%3=1 → z%3=0 → x+7+2*z≤5*y →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2=4*((p*q : ℕ) : ℤ) ∧ u%6=5 ∧ -1≤u

/-- The narrower sector with both y and z congruent to two. -/
def H2 : Prop := ∀ p q x y z : ℕ,
    p.Prime → q.Prime → 331<p → p<q → p%6=5 → q%6=5 → 6000000001<p*q →
    (∀ l ∈ [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,
        113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
        227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331],
      ∀ r : ZMod l, r^2≠-2*((p*q : ℕ) : ZMod l)) →
    x^2+9*y^2+18*z^2=p*q → x%3=1 → 3*y+6*z+7≤x →
    y%3=2 → z%3=2 → x+7≤5*y+2*z → 5*y+7≤x+2*z → y%9=4*z%9 →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2=4*((p*q : ℕ) : ℤ) ∧ u%6=5 ∧ -1≤u

namespace Ordinary

/- Adapted from proofs/mo-302507.R1.H2.lean by @deepqntm on upstream main. -/

lemma exists_sq_neg_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 1) :
    ∃ a : ZMod p, a ^ 2 = -3 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  set w : ZMod p := (g : ZMod p)
  have hw3 : w ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    simpa [w] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) this
  have hw1 : w ≠ 1 := by
    intro h
    have : g = 1 := Units.ext (by simpa [w] using h)
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hsum : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by ring_nf; rw [hw3]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hw1
    · exact h
  exact ⟨2 * w + 1, by linear_combination 4 * hsum⟩

lemma thue (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ ((x : ZMod p) = a * y) := by
  set s := Nat.sqrt p with hs
  have hs1 : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs2 : s * s ≤ p := Nat.sqrt_le p
  have hsq : s * s ≠ p := by
    intro h
    have := hp.out
    rw [← h] at this
    have hs1' : s ≠ 1 := by intro h1; rw [h1] at this; norm_num at this
    exact Nat.not_prime_mul hs1' hs1' this
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p := fun uv => (uv.1 : ZMod p) - a * (uv.2 : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hs1
  obtain ⟨⟨u, v⟩, ⟨u', v'⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ m n : Fin (s + 1), ((m : ℤ) - n) ^ 2 < p := fun m n => by
    have hm := m.isLt; have hn := n.isLt
    have : |(m : ℤ) - n| ≤ s := by rw [abs_le]; constructor <;> omega
    have : ((m : ℤ) - n) ^ 2 ≤ (s : ℤ) * s := by
      rw [← sq_abs, sq]; exact mul_le_mul this this (abs_nonneg _) (by positivity)
    have : (s : ℤ) * s < p := by exact_mod_cast lt_of_le_of_ne hs2 hsq
    linarith
  refine ⟨(u : ℤ) - u', (v : ℤ) - v', ?_, key _ _, key _ _, ?_⟩
  · by_contra hc
    push Not at hc
    apply hne
    have h1 : (u : ℕ) = u' := by omega
    have h2 : (v : ℕ) = v' := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have : (u : ZMod p) - a * v = u' - a * v' := heq
    push_cast
    linear_combination this

theorem prime_rep (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : ∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_sq_neg_three p h3
  obtain ⟨x, y, hnz, hx, hy, hxy⟩ := thue p a
  have hdvd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod p) ^ 2 * ha
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases hnz with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra hk0; push Not at hk0
    have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hk0
    linarith
  have hk4 : k < 4 := by
    by_contra hk4; push Not at hk4
    have : (p : ℤ) * 4 ≤ p * k := mul_le_mul_of_nonneg_left hk4 hp0.le
    linarith
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hpodd : (p : ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd; rcases this with h | h
    · exact absurd h hp2
    · exact_mod_cast h
  interval_cases k
  · exact ⟨x.natAbs, y.natAbs, by zify; rw [sq_abs, sq_abs]; linarith⟩
  · exfalso
    have h4 : (x ^ 2 + 3 * y ^ 2) % 4 = 2 := by omega
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h4
  · have h3x : (3 : ℤ) ∣ x := by
      have : (3 : ℤ) ∣ x ^ 2 := by
        have : x ^ 2 = 3 * (p - y ^ 2) := by linarith
        rw [this]; exact dvd_mul_right _ _
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨x', rfl⟩ := h3x
    refine ⟨y.natAbs, x'.natAbs, ?_⟩
    zify; rw [sq_abs, sq_abs]; linarith

/-
When m has a nontrivial representation by a² + 3b², the pentagonal
coordinate can always be chosen on the required half-line. Only the
case a > 3b and a = 1 mod 3 needs more than the two binary symmetries.
-/

/-- Strip off each power of 3 in b by a rotation of x²+2y². -/
theorem strip (b : ℤ) (hb : 0<b) :
    ∃ x y : ℤ, x^2+2*y^2=3*b^2 ∧ x%3=1 ∧ y%3=2 := by
  suffices ∀ n : ℕ, ∀ t : ℤ, 0<t → t≤n →
      ∃ x y : ℤ, x^2+2*y^2=3*t^2 ∧ x%3=1 ∧ y%3=2 from
    this b.toNat b hb (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro t ht hn
    by_cases h₁ : t%3=1
    · exact ⟨t,-t,by ring,h₁,by omega⟩
    by_cases h₂ : t%3=2
    · exact ⟨-t,t,by ring,by omega,h₂⟩
    obtain ⟨x,y,he,hx,hy⟩ := ih (t/3) (by omega) (by omega)
    refine ⟨4*y-x,-2*x-y,?_,by omega,by omega⟩
    have h : 3*(t/3)=t := by omega
    linear_combination 9*he + 3*(3*(t/3)+t)*h

/-- A point with one sufficiently large positive coordinate. -/
theorem cap {m a x y : ℤ} (hm : m%6=1)
    (h : a^2+x^2+2*y^2=m) (ha : a%3=1)
    (hx : x%3=1) (hy : y%3=2) (hb : x+2*y≤a+1) :
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2=4*m ∧ u%6=5 ∧ -1≤u := by
  have h₂ (n : ℤ) : n^2%2=n%2 := by
    rw [sq,Int.mul_emod]
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;> rw [e] <;> decide
  have h₁ := h₂ a
  have h₃ := h₂ x
  have hw : 3*((a+y)/3)=a+y := by omega
  have hv : 3*((a+3*x-2*y)/3)=a+3*x-2*y := by omega
  refine ⟨a-x-2*y,(a+3*x-2*y)/3,(a+y)/3,?_,by omega,by omega⟩
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination 12*h + (3*((a+3*x-2*y)/3)+(a+3*x-2*y))*hv +
    8*(3*((a+y)/3)+(a+y))*hw

theorem binary {m a b : ℤ} (hm : m%6=1) (ha : 0≤a) (hb : 0<b)
    (h : a^2+3*b^2=m) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*m ∧ x%6=5 ∧ -1≤x := by
  have h₂ (n : ℤ) : n^2%2=n%2 := by
    rw [sq,Int.mul_emod]
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;> rw [e] <;> decide
  have ha' := h₂ a
  have hb' := h₂ b
  have ha3 : a%3≠0 := by
    intro e
    have he : a^2%3=0 := by rw [sq,Int.mul_emod,e];decide
    omega
  by_cases ha2 : a%3=2
  · exact ⟨a+3*b,a-b,0,by linear_combination 4*h,by omega,by omega⟩
  by_cases hc : a≤3*b+1
  · exact ⟨3*b-a,a+b,0,by linear_combination 4*h,by omega,by omega⟩
  obtain ⟨x,y,he,hx,hy⟩ := strip b hb
  have hxy : (x+2*y)^2≤(3*b)^2 := by nlinarith only [sq_nonneg (x-y),he]
  have hbd : x+2*y≤3*b := by
    by_contra! hgt
    nlinarith only [hxy,hb,hgt]
  exact cap hm (a:=a) (by linarith only [he,h]) (by omega) hx hy (by omega)

theorem primeCase {m : ℕ} (hm : m%6=1) (hp : m.Prime) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x := by
  obtain ⟨a,b,h⟩ := prime_rep m hp (by omega)
  have hb : 0<b := by
    by_contra! he
    rw [show b=0 by omega] at h
    have hh : a*a=m := by simpa [sq] using h
    have ha : a≠1 := by intro ha;rw [ha] at hh;exact hp.ne_one hh.symm
    exact Nat.not_prime_mul ha ha (hh.symm ▸ hp)
  exact binary (a:=a) (b:=b) (by omega) (by omega) (by omega) (by exact_mod_cast h)

/- The parity pattern and the strict inequalities at a putative counterexample. -/

private structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

private structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

private def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

private def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

private def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

private def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

private def V.zero : V := ⟨0,0,0⟩

private def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

private def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
private def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
private def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
private def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
private def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
private def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩
private def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

private def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

private def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

private def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

private def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d,r.y/d,r.z/d⟩

private def pair (u v : V) : ℤ := u.dot v

private def Q (u : V) : ℤ := pair u u

private def V.red (r : V) (m : ℤ) : V := ⟨r.x%m,r.y%m,r.z%m⟩

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_sub (A B : M) (t : V) : (A.sub B).ev t = (A.ev t).sub (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.sub, V.sub, V.dot] <;> ring

theorem ev_id (t : V) : ident.ev t = t := by
  apply V.ext <;> simp [ident, M.ev, V.dot]

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t = r.dot t - s.dot t := by
  simp only [V.sub, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

theorem expand (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2 * (pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q, pair, M.ev, V.dot, M.c₁, M.c₂, M.c₃]
  ring

private def M.adj (A : M) : M :=
  ⟨A.c₂.cross A.c₃, A.c₃.cross A.c₁, A.c₁.cross A.c₂⟩

theorem adjugate (A : M) (t : V) : A.adj.ev (A.ev t) = t.scale A.det := by
  apply V.ext <;> simp only [V.scale, M.det, M.adj, M.ev, V.dot, V.cross, M.c₁, M.c₂, M.c₃] <;> ring

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_difference (A : M) (x y : V) : A.ev (x.sub y) = (A.ev x).sub (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.sub,V.dot] <;> ring

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem ev_row (r : V) (A : M) (t : V) : (r.row A).dot t = r.dot (A.ev t) := by
  simp only [V.row, M.c₁, M.c₂, M.c₃, M.ev, V.dot]; ring

theorem red_dot {t u : V} {m : ℤ} (h : t.red m = u.red m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : t.red m = u.red m) (A : M) :
    (A.ev t).red m = (A.ev u).red m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_scale {t u : V} {m : ℤ} (h : t.red m = u.red m) (k : ℤ) :
    (t.scale k).red m = (u.scale k).red m := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact V.ext (x.mul_right k) (y.mul_right k) (z.mul_right k)

theorem red_self (v : V) (m : ℤ) : (v.red m).red m = v.red m := by
  simp [V.red]

theorem V.scale_scale (v : V) (a b : ℤ) :
    (v.scale a).scale b = v.scale (a*b) := by simp [V.scale,mul_assoc]

theorem V.scale_cancel {x y : V} {k : ℤ} (nz : k ≠ 0)
    (e : x.scale k = y.scale k) : x = y :=
  V.ext (mul_right_cancel₀ nz (congrArg V.x e))
    (mul_right_cancel₀ nz (congrArg V.y e)) (mul_right_cancel₀ nz (congrArg V.z e))

private def shape (t : V) : Bool := decide (t.x%2=1) && decide (t.y%2=1) &&
  decide (t.z%2=0)

private structure Point (n : ℕ) (t : V) : Prop where
  norm : Q t = 2*(6*(n:ℤ)+1)
  good : shape t = true

private def Gap (n : ℕ) : Prop :=
  ¬∃ x y z : ℤ, x^2+3*y^2+24*z^2 = 4*(6*(n:ℤ)+1) ∧ x%6=5 ∧ -1≤x

theorem coords {a b c : ℤ} (h : shape ⟨a,b,c⟩ = true) :
    a%2=1 ∧ b%2=1 ∧ c%2=0 := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem projected {n : ℕ} (g : Gap n) {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (h : a^2+b^2+c^2=2*(6*(n:ℤ)+1)) (he : (a-c)%3=1) (hs : (a+b+c)%3=0) :
    0 < a-c := by
  obtain ⟨w,hw⟩ := (show 6 ∣ a+b+c by omega)
  obtain ⟨v,hv⟩ := (show 3 ∣ a+c-2*b by omega)
  by_contra! hle
  apply g
  refine ⟨c-a,v,w,?_,by omega,by omega⟩
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination 6*h - (a+c-2*b+3*v)*hv - 2*(a+b+c+6*w)*hw

theorem positive {n : ℕ} (g : Gap n) {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (h : a^2+b^2+c^2=2*(6*(n:ℤ)+1)) (he : (a-c)%3=1) : 0 < a-c := by
  have hsq : 3 ∣ (a+b+c)*(a-b+c) := by
    obtain ⟨k,hk⟩ := (show 3 ∣ (a-c)-1 by omega)
    refine ⟨8*n-b^2+1-k*(a-c+1),?_⟩
    linear_combination 2*h - (a-c+1)*hk
  rcases (Int.prime_iff_natAbs_prime.mpr (by decide : (3:ℤ).natAbs.Prime)).dvd_or_dvd hsq with h₁|h₂
  · exact projected g ha hb hc h he (by omega)
  exact projected g ha (b:= -b) (by omega) hc (by rwa [neg_sq]) he (by omega)

theorem shape2 {t u : V} (e : t.red 2 = u.red 2) (h : shape u = true) :
    shape t = true := by
  have x := congrArg V.x e
  have y := congrArg V.y e
  have z := congrArg V.z e
  simp only [V.red] at x y z
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  omega

theorem unscale {t : V} {d : ℤ} (hd : d%2=1) (h : shape (t.scale d) = true) :
    shape t = true := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  simp only [V.scale] at h
  rw [Int.mul_emod,Int.mul_emod t.y,Int.mul_emod t.z,hd] at h
  omega

private def uniform (A : M) (d : ℤ) : Bool :=
  decide (0<d) && decide (d%2=1) &&
    decide (Q A.c₁ = d*d) && decide (Q A.c₂ = d*d) && decide (Q A.c₃ = d*d) &&
    decide (pair A.c₁ A.c₂ = 0) && decide (pair A.c₁ A.c₃ = 0) &&
    decide (pair A.c₂ A.c₃ = 0) && shape (A.ev ⟨1,1,0⟩)

theorem conserve {t y : V} {n : ℕ} {A : M} {d : ℤ} (h : uniform A d)
    (p : Point n t) (e : A.ev t = y.scale d) : Point n y := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hd,ho⟩,a⟩,b⟩,c⟩,l⟩,r⟩,s⟩,a₁⟩
  constructor
  · have h1 : Q (A.ev t) = Q t*(d*d) := by
      rw [expand,a,b,c,l,r,s]; simp only [Q,pair,V.dot]; ring
    have h2 : Q (y.scale d) = Q y*(d*d) := by
      simp only [Q,pair,V.dot,V.scale]; ring
    rw [e,h2,p.norm] at h1
    exact mul_right_cancel₀ (mul_ne_zero hd.ne' hd.ne') h1
  · apply unscale ho
    rw [← e]
    have h0 := p.good
    have hh : t.red 2 = (⟨1,1,0⟩ : V).red 2 := by
      simp only [shape,V.red,Bool.and_eq_true,decide_eq_true_eq,V.mk.injEq] at h0 ⊢
      omega
    exact shape2 (red_ev hh A) a₁

/- Following one isotropic normal under reflections of denominator 3. -/

private structure State where
  X : V
  U : V
  B : M
  D : ℤ

private def start (X U : V) : State := ⟨X,U,ident,1⟩

private def Above (p : ℤ) (X U y : V) : Prop :=
  y.red 3 = X.red 3 ∧ p ∣ U.dot y

private def At (n : ℕ) (p : ℤ) (x : V) (s : State) : Prop :=
  ∃ t, Point n t ∧ Above p s.X s.U t ∧ s.B.ev x = t.scale s.D ∧ 0 < s.D

theorem begin_at {n : ℕ} {p : ℤ} {X U t : V} (h : Point n t) (e : Above p X U t) :
    At n p t (start X U) :=
  ⟨t,h,e,by simp [start,ev_id,V.scale],by simp [start]⟩

private def axis (i : ℕ) : V :=
  ⟨1,if i<2 then 1 else -1, if i%2=0 then 1 else -1⟩

private def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

private def R (v : V) : M := (ident.scale 3).sub (outer (v.scale 2) v)

private def can (v : V) (s : State) : Bool :=
  uniform (R v) 3 && decide (Q v=3) && decide (v.dot s.X % 3 = 0)

private def after (s : State) (v : V) (j : ℤ) : State :=
  ⟨s.X.add (v.scale j), (R v).ev s.U, (R v).mul s.B, s.D * 3⟩

theorem reflect {v t : V} {u : ℤ} (hv : v.dot t = 3*u) :
    (R v).ev t = (t.sub (v.scale (2*u))).scale 3 := by
  have e : (outer (v.scale 2) v).ev t = v.scale (2*v.dot t) := by
    apply V.ext <;> simp only [outer,V.scale,M.ev,V.dot] <;> ring
  rw [R,ev_sub,ev_scale,ev_id,e,hv]
  apply V.ext <;> simp only [V.scale,V.sub] <;> ring

theorem lift3 {m : ℤ} {t X v : V} (h : t.red 3 = X.red 3) :
    (t.add (v.scale m)).red 3 = (X.add (v.scale (m%3))).red 3 := by
  have x : t.x ≡ X.x [ZMOD 3] := congrArg V.x h
  have y : t.y ≡ X.y [ZMOD 3] := congrArg V.y h
  have z : t.z ≡ X.z [ZMOD 3] := congrArg V.z h
  have r := (Int.mod_modEq m 3).symm
  exact V.ext (x.add (r.mul_left _)) (y.add (r.mul_left _)) (z.add (r.mul_left _))

theorem advance {n : ℕ} {p : ℤ} {x v : V} {s : State} (h : At n p x s)
    (e : can v s) : ∃ j : ℤ, (j=0 ∨ j=1 ∨ j=2) ∧ At n p x (after s v j) := by
  simp only [can,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨hu,hq⟩,hv⟩
  obtain ⟨t,pt,⟨a,b⟩,he,hd⟩ := h
  obtain ⟨u,uh⟩ := Int.dvd_iff_emod_eq_zero.mpr ((red_dot a v).eq.trans hv)
  let y := t.sub (v.scale (2*u))
  have hy : (R v).ev t = y.scale 3 := reflect uh
  have hy3 : y = t.add (v.scale (-2*u)) := by
    apply V.ext <;> simp only [y,V.sub,V.scale,V.add] <;> ring
  have hyq : ((R v).ev s.U).dot y=3*s.U.dot t := by
    simp only [R,outer,ident,M.sub,M.scale,V.scale,V.sub,V.dot,M.ev,y]
    simp only [Q,pair,V.dot] at hq uh
    linear_combination 4*u*(v.x*s.U.x+v.y*s.U.y+v.z*s.U.z)*hq -
      2*(v.x*s.U.x+v.y*s.U.y+v.z*s.U.z)*uh
  refine ⟨(-2*u)%3,by omega,y,conserve hu pt hy,⟨?_,?_⟩,?_,by simp [after,hd]⟩
  · rw [hy3]
    exact lift3 a
  · change p ∣ ((R v).ev s.U).dot y
    rw [hyq]
    exact dvd_mul_of_dvd_right b 3
  · simp only [after,ev_mul,he,right_scale,hy,V.scale_scale,mul_comm 3 s.D]

/- Read a strict linear inequality from a rational orthogonal transformation. -/

private def aligns (p : ℤ) (u r : V) : Bool :=
  decide ((u.cross r).red p=V.zero) && decide (u.red p≠V.zero)

theorem transport {p : ℤ} (hp : Prime p) {u r t : V} (h : aligns p u r)
    (e : p ∣ u.dot t) : p ∣ r.dot t := by
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).x%p=0 from congrArg V.x h.1)
  have h₂ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).y%p=0 from congrArg V.y h.1)
  have h₃ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).z%p=0 from congrArg V.z h.1)
  by_contra hno
  have d {w z b : ℤ} (hz : p∣z) (hb : p∣b)
      (eq : w*r.dot t=z+b) : w%p=0 :=
    Int.dvd_iff_emod_eq_zero.mp ((hp.dvd_or_dvd (eq.symm ▸ dvd_add hz hb)).resolve_right hno)
  apply h.2
  apply V.ext
  · refine d (dvd_mul_of_dvd_left e r.x)
      (dvd_sub (dvd_mul_of_dvd_left h₃ t.y) (dvd_mul_of_dvd_left h₂ t.z)) ?_
    simp only [V.cross,V.dot];ring
  · refine d (dvd_mul_of_dvd_left e r.y)
      (dvd_sub (dvd_mul_of_dvd_left h₁ t.z) (dvd_mul_of_dvd_left h₃ t.x)) ?_
    simp only [V.cross,V.dot];ring
  · refine d (dvd_mul_of_dvd_left e r.z)
      (dvd_sub (dvd_mul_of_dvd_left h₂ t.x) (dvd_mul_of_dvd_left h₁ t.y)) ?_
    simp only [V.cross,V.dot];ring

private def sign (j : ℕ) : ℤ := if j%2=0 then 1 else -1

private def probe (j : ℕ) : V :=
  if j<4 then ⟨sign (j/2),0,sign j⟩ else ⟨0,sign (j/2),sign j⟩

theorem basic {n : ℕ} (g : Gap n) {v : V} (h : Point n v) (j : ℕ)
    (e : (probe j).dot v%3=1) : 0<(probe j).dot v := by
  obtain ⟨a,b,c⟩ := v
  obtain ⟨ha,hb,hc⟩ := coords h.good
  have eq : a^2+b^2+c^2=2*(6*(n:ℤ)+1) := by simpa [Q,pair,V.dot,sq] using h.norm
  have sg (k : ℕ) : sign k=1 ∨ sign k= -1 := by unfold sign;split <;> simp
  have h₁ := sg j
  have h₂ := sg (j/2)
  by_cases w : j<4
  · have hh : (probe j).dot ⟨a,b,c⟩ = sign (j/2)*a - (-sign j*c) := by
      simp only [probe,if_pos w,V.dot];ring
    rw [hh] at e ⊢
    exact positive g (by rcases h₂ with r|r <;> rw [r] <;> omega) hb
      (by rcases h₁ with r|r <;> rw [r] <;> omega)
      (by rcases h₁ with r|r <;> rcases h₂ with u|u <;> simpa [r,u] using eq) e
  have hh : (probe j).dot ⟨a,b,c⟩ = sign (j/2)*b - (-sign j*c) := by
    simp only [probe,if_neg w,V.dot];ring
  rw [hh] at e ⊢
  exact positive g (by rcases h₂ with r|r <;> rw [r] <;> omega) ha
    (by rcases h₁ with r|r <;> rw [r] <;> omega)
    (by rcases h₁ with r|r <;> rcases h₂ with u|u <;> simpa [r,u,add_comm] using eq) e

private structure Lens where
  A : M
  d : ℤ

private def legal (p : ℤ) (l : Lens) : Bool :=
  uniform l.A l.d && decide (l.d%3≠0) && (decide (l.d=1) || decide (l.d=p))

private def admissible (p : ℤ) (l : Lens) (s : State) : Bool :=
  decide (l.d=1) || (aligns p s.U l.A.u && aligns p s.U l.A.v && aligns p s.U l.A.w)

theorem useLens {p : ℤ} (hp : Prime p) {l : Lens} {s : State} {t : V}
    (b : Above p s.X s.U t) (ok : legal p l) (h : admissible p l s) :
    ∃ y : V, l.A.ev t = y.scale l.d := by
  by_cases hd : l.d=1
  · exact ⟨l.A.ev t,by simp [hd,V.scale]⟩
  simp only [legal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hv⟩,hw⟩ := h.resolve_left hd
  obtain ⟨x,hx⟩ := transport hp hu b.2
  obtain ⟨y,hy⟩ := transport hp hv b.2
  obtain ⟨z,hz⟩ := transport hp hw b.2
  rw [ok.2.resolve_left hd]
  exact ⟨⟨x,y,z⟩,V.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _))
    (hz.trans (mul_comm _ _))⟩

theorem residue {s d : ℤ} (h : d%3≠0) (e : (d*s)%3=d%3) :
    s%3=1 := by
  rw [Int.mul_emod] at e
  rcases (show d%3=1 ∨ d%3=2 by omega) with he|he <;> rw [he] at e <;> omega

private def detects (p : ℤ) (l : Lens) (s : State) (j : ℕ) : Bool :=
  admissible p l s && decide ((probe j).dot (l.A.ev s.X)%3=l.d%3)

private def inequality (l : Lens) (s : State) (j : ℕ) : V :=
  ((probe j).row l.A).row s.B

theorem reading {n : ℕ} {p : ℤ} {x : V} {s : State} {l : Lens} {j : ℕ}
    (g : Gap n) (hp : Prime p) (h : At n p x s)
    (ok : legal p l) (check : detects p l s j) : 0<(inequality l s j).dot x := by
  obtain ⟨t,pt,b,he,hd⟩ := h
  simp only [detects,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨y,hy⟩ := useLens hp b ok check.1
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h₁ := (red_dot (red_ev b.1 l.A) (probe j)).eq.trans check.2
  rw [hy,dot_right] at h₁
  have hz := basic g (conserve ok.1.1 pt hy) j (residue ok.1.2 h₁)
  rw [inequality,ev_row,he,dot_right,ev_row,hy,dot_right]
  have pd : 0<l.d := by simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at ok;tauto
  exact mul_pos hd (mul_pos pd hz)

/- The four terms at a terminal node. The verifier checks positivity
and the full vector sum even though the weights are computed here. -/

private def atom (p : ℤ) (book : List Lens) (path : List State) (z : ℕ) : Option V := do
  let s ← path[(z/8)%16]?
  let l ← book[z/128]?
  if detects p l s (z%8) then return inequality l s (z%8) else none

private def balance (a b c d : V) (i j k l : ℤ) : Bool :=
  decide (0 < i) && decide (0≤j) && decide (0≤k) && decide (0≤l) &&
    decide (((a.scale i).add (b.scale j)).add ((c.scale k).add (d.scale l)) = V.zero)

private def clash (a b c d : V) : Bool :=
  if c=d then
    if b=c then balance a b c d (Q b) (-a.dot b) 0 0
    else
      let h := a.cross b
      balance a b c d (h.dot (b.cross c)) (h.dot (c.cross a)) (Q h) 0
  else
    balance a b c d (b.dot (c.cross d)) (-a.dot (c.cross d))
      (d.dot (a.cross b)) (-c.dot (a.cross b))

private def dead (p : ℤ) (book : List Lens) (path : List State) (z : ℕ) : Option Bool := do
  let a ← atom p book path (z%65536)
  let b ← atom p book path ((z>>>16)%65536)
  let c ← atom p book path ((z>>>32)%65536)
  let d ← atom p book path (z>>>48)
  return clash a b c d

theorem inconsistent {a b c d x : V} (ha : 0<a.dot x) (hb : 0<b.dot x)
    (hc : 0<c.dot x) (hd : 0<d.dot x) (h : clash a b c d) : False := by
  have bad {i j k l : ℤ} (e : balance a b c d i j k l) : False := by
    simp only [balance,Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with ⟨⟨⟨⟨hi,hj⟩,hk⟩,hl⟩,hv⟩
    have hv' := congrArg (fun y : V => y.dot x) hv
    simp only [dot_add,dot_scale] at hv'
    have pos := add_pos_of_pos_of_nonneg (mul_pos hi ha) (mul_nonneg hj hb.le)
    have pos' := add_nonneg (mul_nonneg hk hc.le) (mul_nonneg hl hd.le)
    have ne := (add_pos_of_pos_of_nonneg pos pos').ne'
    exact ne (hv'.trans (by simp [V.zero,V.dot]))
  unfold clash at h
  split at h
  · split at h <;> exact bad h
  exact bad h

theorem atom_pos {n : ℕ} {p : ℤ} {x : V} {book : List Lens} {path : List State}
    {w : V} {z : ℕ} (g : Gap n) (hp : Prime p) (valid : book.all (legal p))
    (h : ∀ s ∈ path, At n p x s)
    (e : atom p book path z = some w) : 0 < w.dot x := by
  simp only [atom,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨s,hs,l,hl,he⟩ := e
  split at he
  · rename_i ok
    have hr := reading g hp (h s (List.mem_of_getElem? hs))
      (List.all_eq_true.mp valid l (List.mem_of_getElem? hl)) ok
    simp only [pure,Option.some.injEq] at he
    rwa [←he]
  contradiction

theorem dead_end {n : ℕ} {p : ℤ} {x : V} {book : List Lens} {path : List State}
    {z : ℕ} (g : Gap n) (hp : Prime p) (valid : book.all (legal p))
    (h : ∀ s ∈ path, At n p x s)
    (e : dead p book path z = some true) : False := by
  simp only [dead,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he⟩ := e
  simp only [pure,Option.some.injEq] at he
  exact inconsistent (atom_pos g hp valid h ha) (atom_pos g hp valid h hb)
    (atom_pos g hp valid h hc) (atom_pos g hp valid h hd) he

/- A tree checks all three possible lifts of a reflection. -/

private inductive Tree where
  | dead (a : ℕ)
  | jump (i : ℕ) (H : M)
  | split (i : ℕ) (a b c : Tree)

private structure Route where
  X : V
  U : V
  P : M
  d : ℤ

private def returns (p : ℤ) (r : Route) (s : State) (H : M) : Bool :=
  uniform H 1 && decide (s.D=r.d) && decide (H.mul s.B=r.P) &&
    decide ((H.ev s.X).red 3 = r.X.red 3) &&
    aligns p s.U (r.U.row H)

private def sweep (p : ℤ) (book : List Lens) (r : Route) :
    State → List State → Tree → Bool
  | s, path, .dead a => decide (dead p book (s::path) a = some true)
  | s, path, .jump i H =>
    match (s::path)[i]? with
    | some t => returns p r t H
    | none => false
  | s, path, .split i a b c =>
    let v := axis i
    can v s && sweep p book r (after s v 0) (s::path) a &&
      sweep p book r (after s v 1) (s::path) b &&
      sweep p book r (after s v 2) (s::path) c

private def Step (n : ℕ) (p : ℤ) (r : Route) (x : V) : Prop :=
  0 < r.d ∧ ∃ y, Point n y ∧ Above p r.X r.U y ∧ r.P.ev x = y.scale r.d

theorem returning {n : ℕ} {p : ℤ} {x : V} {r : Route} {s : State} {H : M}
    (hp : Prime p) (h : At n p x s) (e : returns p r s H) : Step n p r x := by
  simp only [returns,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩
  obtain ⟨t,pt,⟨ht,hu⟩,he,hd⟩ := h
  refine ⟨by omega,H.ev t,conserve a pt (by simp [V.scale]),⟨(red_ev ht H).trans d,?_⟩,?_⟩
  · rw [←ev_row]
    exact transport hp f hu
  · rw [←c,ev_mul,he,right_scale,b]

theorem sweeping {n : ℕ} {p : ℤ} {x : V} {book : List Lens} {r : Route}
    {s : State} {path : List State} {T : Tree} (g : Gap n) (hp : Prime p) (ok : book.all (legal p))
    (e : sweep p book r s path T) (h : At n p x s) (k : ∀ t ∈ path, At n p x t) :
    Step n p r x := by
  have add {t : State} {L : List State} (a : At n p x t)
      (b : ∀ y ∈ L, At n p x y) : ∀ y ∈ t::L, At n p x y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact a
    · exact b y hy
  induction T generalizing s path with
  | dead a =>
    simp only [sweep,decide_eq_true_eq] at e
    exact (dead_end g hp ok (add h k) e).elim
  | jump i H =>
    rw [sweep] at e
    split at e
    · rename_i t ht
      exact returning hp (add h k _ (List.mem_of_getElem? ht)) e
    · contradiction
  | split i a b c ha hb hc =>
    rw [sweep] at e
    simp only [Bool.and_eq_true] at e
    rcases e with ⟨⟨⟨go,ea⟩,eb⟩,ec⟩
    obtain ⟨j,hj,e'⟩ := advance h go
    rcases hj with rfl|rfl|rfl
    · exact ha ea e' (add h k)
    · exact hb eb e' (add h k)
    · exact hc ec e' (add h k)

/- The recurrence for a forced return. -/

/- The characteristic recurrence makes successive differences in a bounded
integral orbit divisible by larger and larger powers of three. -/

theorem divide_step (D C : ℤ) (hd3 : D%3=0) (hc3 : C%3≠0)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → (3 : ℤ)^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : (3 : ℤ)^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : (3 : ℤ)^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr hd3) f
    rcases (show C%3=1 ∨ C%3=2 by omega) with hc|hc
    · have r : (3 : ℤ)^(k+1) ∣ (C-1)*(a (i+2)-a (i+1)) := by
        rw [pow_succ']
        exact mul_dvd_mul (by omega : (3 : ℤ) ∣ C-1) e₂
      have m := dvd_sub l r
      rw [show C*(a (i+2)-a (i+1)) - (C-1)*(a (i+2)-a (i+1)) =
        a (i+2)-a (i+1) by ring] at m
      exact m
    · have r : (3 : ℤ)^(k+1) ∣ (C+1)*(a (i+2)-a (i+1)) := by
        rw [pow_succ']
        exact mul_dvd_mul (by omega : (3 : ℤ) ∣ C+1) e₂
      have m := dvd_sub r l
      rw [show (C+1)*(a (i+2)-a (i+1)) - C*(a (i+2)-a (i+1)) =
        a (i+2)-a (i+1) by ring] at m
      exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 12*n+2 ∧ x.y.natAbs ≤ 12*n+2 ∧ x.z.natAbs ≤ 12*n+2 := by
  have bound {t : ℤ} (e : t^2 ≤ 12*(n : ℤ)+2) : t.natAbs ≤ 12*n+2 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn := h.norm
  unfold Q pair V.dot at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by nlinarith),bound (by nlinarith),bound (by nlinarith)⟩

private def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

local instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (hd3 : D%3=0) (hc3 : C%3≠0)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 12*n+2
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C hd3 hc3 (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    apply lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

private def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

private def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl

theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (hs : Squarefree (6*n+1)) (pt : Point n t)
    (e : t = x.scale k) : Q x = 2*(6*(n : ℤ)+1) := by
  subst t
  have sf : Squarefree (2*(6*n+1)) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr ⟨3*n,by omega⟩,Nat.squarefree_two,hs⟩
  have ht := pt.norm
  have u : k*k ∣ 2*(6*(n:ℤ)+1) := by
    refine ⟨Q x,?_⟩
    rw [← ht]
    simp only [Q,pair,V.dot,V.scale]; ring
  have h : k.natAbs*k.natAbs ∣ 2*(6*n+1) := by
    rw [← Int.natAbs_mul]
    have hz : k*k ∣ (↑(2*(6*n+1):ℕ) : ℤ) := by push_cast; exact u
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz
  have hk := Nat.isUnit_iff.mp (sf _ h)
  rcases Int.natAbs_eq_iff.mp hk with rfl|rfl <;>
    simpa [V.scale,Q,pair,V.dot] using ht

private structure Rule where
  r : Route
  T : Tree
  x : V
  b : V

private def opposed (L : ℕ) (r : Route) (x b : V) : Bool :=
  let P := r.P.mul r.P
  let h := r.d*r.d
  let C := P.u.x+P.v.y+P.w.z
  let J := adjust P h x b
  decide (h%3=0) && decide (C%3≠0) && decide (oscillates P h h C) &&
    decide (J.det ≠ 0) && decide (J.ev x = x) && decide (Q x ≤ 12*(L:ℤ)+2)

private def valid (p : ℤ) (book : List Lens) (L : ℕ) (a : Rule) : Bool :=
  sweep p book a.r (start a.r.X a.r.U) [] a.T &&
    (decide (a.r.d = 0) || opposed L a.r a.x a.b)

theorem exclude {p : ℤ} {book : List Lens} {n L : ℕ} {a : Rule} {t : V}
    (hp : Prime p) (ok : book.all (legal p)) (hn : L<n) (hs : Squarefree (6*n+1)) (g : Gap n)
    (e : valid p book L a) (pt : Point n t) (x : Above p a.r.X a.r.U t) : False := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  let S := fun w => Point n w ∧ Above p a.r.X a.r.U w
  have step (w) (h : S w) : Step n p a.r w :=
    sweeping g hp ok e.1 (begin_at h.1 h.2) (by simp)
  have hd := (step t ⟨pt,x⟩).1
  rcases e.2 with h|h
  · omega
  simp only [opposed,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h3,hc⟩,osc⟩,det⟩,fix⟩,b⟩
  have next (w) (hw : S w) :
      ∃ v, S v ∧ (a.r.P.mul a.r.P).ev w = v.scale (a.r.d*a.r.d) := by
    obtain ⟨_,u,pu,hu,huw⟩ := step w hw
    obtain ⟨_,v,pv,hv,hvu⟩ := step u ⟨pu,hu⟩
    exact ⟨v,⟨pv,hv⟩,by rw [ev_mul,huw,right_scale,hvu,V.scale_scale]⟩
  obtain ⟨y,py,ey⟩ := fixed_point (mul_ne_zero hd.ne' hd.ne') osc h3 hc
    (S:=S) (fun _ h => h.1) next t ⟨pt,x⟩
  have eq : y = a.x.scale (a.b.dot y) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed _ _ _ _ ey
  have := same_norm hs py eq
  omega

/-
The packed data only supplies candidate matrices, linear forms,
and case trees. The kernel checks the identities used at every node.
-/

private def unpack (s i : ℕ) : ℤ := ((s >>> (6*i))%64:ℕ) - (32:ℤ)

private def quaternion (p : ℤ) (j : ℕ) : Lens :=
  let a := unpack j 0
  let x := unpack j 1
  let y := unpack j 2
  let z := unpack j 3
  ⟨⟨⟨p-2*(y*y+z*z),2*(x*y-a*z),2*(x*z+a*y)⟩,
    ⟨2*(x*y+a*z),p-2*(x*x+z*z),2*(y*z-a*x)⟩,
    ⟨2*(x*z-a*y),2*(y*z+a*x),p-2*(x*x+y*y)⟩⟩,p⟩

private def library (p : ℤ) (L : List ℕ) : List Lens := ⟨ident,1⟩ :: L.map (quaternion p)

private def one : V := ⟨1,1,0⟩
private def two : V := ⟨2,0,1⟩

private def treeRoot (n : ℕ) (P : M) (d : ℤ) : Route :=
  ⟨one,⟨↑(n/262144),↑(n/512%512),↑(n%512)⟩,P,d⟩

private def d := Tree.dead
private def s := Tree.split
private def j := Tree.jump

private def branch (n : ℕ) (T : Tree) : Rule :=
  ⟨treeRoot n ident 0,T,V.zero,V.zero⟩

private def straight (n z : ℕ) : Rule := branch n (Tree.dead z)

private def loopAt (n : ℕ) (P : M) (k : ℤ) (x b : V) (T : Tree) : Rule :=
  ⟨treeRoot n P k,T,x,b⟩

/- Getting the same initial residue pattern at 3 for every auxiliary prime. -/

theorem initial (n : ℕ) : ∃ v : V, Point n v := by
  have leg := OMA.R_OeisA240088_conjecture_R3.three_squares_of_squarefree
    OMA.R_OeisA240088_conjecture_R3.three_squares_squarefree
  obtain ⟨a,b,c,h⟩ := leg (2*(6*n+1)) (by omega)
  have h4 (a : ℕ) : a^2%4=a%2 := by
    rw [Nat.pow_mod]
    generalize he : a%4=u
    have hu : u<4 := by omega
    interval_cases u <;> norm_num <;> omega
  have ha := h4 a
  have hb := h4 b
  have hc := h4 c
  have make {x y z : ℕ} (e : x^2+y^2+z^2=2*(6*n+1)) (hx : x%2=1)
      (hy : y%2=1) (hz : z%2=0) : ∃ v : V, Point n v := by
    refine ⟨⟨x,y,z⟩,?_,?_⟩
    · simp only [Q,pair,V.dot,←sq];exact_mod_cast e
    simp only [shape,Bool.and_eq_true,decide_eq_true_eq]
    omega
  by_cases hc' : c%2=0
  · exact make h (by omega) (by omega) hc'
  by_cases hb' : b%2=0
  · exact make (x:=a) (y:=c) (z:=b) (by linarith only [h]) (by omega) (by omega) hb'
  exact make (x:=b) (y:=c) (z:=a) (by linarith only [h]) (by omega) (by omega) (by omega)

/-- The full sign group, allowing the two odd coordinates to exchange roles. -/
private def frame (i : ℕ) : M :=
  let a : V := ⟨sign i,0,0⟩
  let b : V := ⟨0,sign (i/2),0⟩
  let c : V := ⟨0,0,sign (i/4)⟩
  if i<8 then ⟨a,b,c⟩ else ⟨b,a,c⟩

theorem normalize {n : ℕ} {v : V} (h : Point n v) :
    ∃ u : V, Point n u ∧ (u.red 3=one ∨ u.red 3=two ∧ v.z%3≠0) := by
  have table : ∀ i j k : Fin 3, let t : V := ⟨i.val,j.val,k.val⟩
      Q t%3=2 → ∃ l : Fin 16, let A := frame l.val
        uniform A 1 ∧ ((A.ev t).red 3=one ∨ (A.ev t).red 3=two ∧ t.z%3≠0) :=
    by decide +kernel
  have ex : (v.red 3).x ≡ v.x [ZMOD 3] := Int.mod_modEq _ _
  have ey : (v.red 3).y ≡ v.y [ZMOD 3] := Int.mod_modEq _ _
  have ez : (v.red 3).z ≡ v.z [ZMOD 3] := Int.mod_modEq _ _
  have e : Q (v.red 3) ≡ Q v [ZMOD 3] := ((ex.mul ex).add (ey.mul ey)).add (ez.mul ez)
  have f := table ⟨(v.x%3).toNat,by omega⟩ ⟨(v.y%3).toNat,by omega⟩
    ⟨(v.z%3).toNat,by omega⟩
  dsimp only at f
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at f
  have ht : Q (v.red 3)%3=2 := by rw [e.eq,h.norm];omega
  obtain ⟨l,hl,hr⟩ := f ht
  let A := frame l.val
  refine ⟨A.ev v,conserve hl h (by simp [A,V.scale]),?_⟩
  have h' := red_ev (red_self v 3) A
  change _ ∨ _ ∧ (v.red 3).z%3≠0 at hr
  simpa only [V.red,Int.emod_emod] using (show (A.ev v).red 3=one ∨ (A.ev v).red 3=two ∧ (v.red 3).z%3≠0 from by rwa [←h'])

private def spin : M := ⟨⟨2,-1,2⟩,⟨1,-2,-2⟩,⟨2,2,-1⟩⟩

theorem firstPoint {n : ℕ} (g : Gap n) : ∃ v : V, Point n v ∧ v.red 3=one := by
  by_contra hn
  have hx {v : V} (pt : Point n v) : v.z%3≠0 := by
    obtain ⟨u,hu,h₃|h₃⟩ := normalize pt
    · exact (hn ⟨_,hu,h₃⟩).elim
    exact h₃.2
  let S := fun t : V => Point n t ∧ t.red 3=two
  have step (t : V) (ht : S t) : ∃ u, S u ∧ spin.ev t = u.scale 3 := by
    obtain ⟨a,b,c⟩ := t
    obtain ⟨ht,hr⟩ := ht
    simp only [two,V.red,V.mk.injEq] at hr
    obtain ⟨k,hk⟩ := (show 3 ∣ a+b+c by omega)
    let y : V := ⟨2*k-b,a-2*k,2*k-c⟩
    have hy : spin.ev ⟨a,b,c⟩ = y.scale 3 := by
      apply V.ext <;> simp only [spin,M.ev,V.dot,y,V.scale] <;> omega
    have py := conserve (show uniform spin 3 by decide) ht hy
    have h₁ := basic g ht 1 (by simp [probe,sign,V.dot];omega)
    have h₂ := basic g ht 4 (by simp [probe,sign,V.dot];omega)
    have h₃ := basic g ht 6 (by simp [probe,sign,V.dot];omega)
    simp [probe,sign,V.dot] at h₁ h₂ h₃
    have h₄ := hx py
    simp only [y] at h₄
    have k1 : k%3=1 := by
      by_contra h
      have h₅ := basic g py 3 (by simp [probe,sign,V.dot,y];omega)
      simp [probe,sign,V.dot,y] at h₅
      omega
    refine ⟨y,⟨py,?_⟩,hy⟩
    simp only [V.red,y,two,V.mk.injEq];omega
  obtain ⟨v,h⟩ := initial n
  obtain ⟨t,ht,h₃|h₃⟩ := normalize h
  · exact hn ⟨_,ht,h₃⟩
  obtain ⟨u,pt,hu⟩ := fixed_point (P:=spin) (h:=3) (D:=3) (C:= -1)
    (by decide) (by decide +kernel) (by decide) (by decide)
    (S:=S) (fun _ hp => hp.1) step t ⟨ht,h₃.1⟩
  obtain ⟨a,b,c⟩ := u
  have hb := (coords pt.good).2.1
  simp only [spin,M.ev,V.dot,V.scale,V.mk.injEq] at hu
  omega

/-
The parametrization of an isotropic conic.  For u² + v² = -1 in the
residue field, the dot product with our parametrization has discriminant
-4 Q(t).  We just need the p affine parameters and the point at infinity.
-/

private def normal (u v y z : ℤ) : V :=
  ⟨-(y^2+z^2),u*(y^2-z^2)+2*v*y*z,v*(z^2-y^2)+2*u*y*z⟩

theorem root {F : Type*} [Field F] {u v a b c r : F}
    (hu : u^2+v^2+1=0) (h : r^2=-(a^2+b^2+c^2)) :
    -a-u*b+v*c=0 ∨
    ∃ i : F, -(1+i^2)*a+(u*(1-i^2)+2*v*i)*b+(v*(i^2-1)+2*u*i)*c=0 := by
  by_cases hc : -a-u*b+v*c=0
  · exact Or.inl hc
  let A := -a+u*b-v*c
  let B := u*c+v*b
  let C := -a-u*b+v*c
  have e : B^2-A*C=r^2 := by
    dsimp [A,B,C]
    linear_combination (b^2+c^2)*hu - h
  let i := (r-B)/C
  have ei : i*C=r-B := div_mul_cancel₀ _ hc
  refine Or.inr ⟨i,?_⟩
  have hz : A+2*B*i+C*i^2=0 := by
    apply mul_right_cancel₀ (show C≠0 from hc)
    linear_combination (C*i+B+r)*ei - e
  dsimp only [A,B,C] at hz
  linear_combination hz

theorem select {p : ℕ} [Fact p.Prime] {u v : ℤ} {t : V}
    (hu : (u^2+v^2+1)%(p:ℤ)=0) (h : ∃ r : ZMod p, r^2=-(Q t : ZMod p)) :
    (p : ℤ) ∣ (normal u v 0 1).dot t ∨
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ (normal u v 1 i).dot t := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨r,hr⟩ := h
  have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_iff_emod_eq_zero.mpr hu)
  simp only [Q,pair,V.dot,←sq] at hr
  push_cast at hu' hr
  rcases root hu' hr with h|⟨i,hi⟩
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [normal,V.dot]
    linear_combination h
  right
  refine ⟨i.val,i.val_lt,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [normal,V.dot]
  linear_combination hi

/- Exhaustion of the normal directions. -/

/-- Match the normal to a rule after exchanging the odd coordinates
or reversing the even one. -/
private def hit (p : ℤ) (L : List Rule) (U : V) (code : ℕ) : Bool :=
  match L[code/4]? with
  | none => false
  | some a =>
    let H := frame (4*(code%4))
    uniform H 1 && decide ((H.ev one).red 3=a.r.X.red 3) && aligns p U (a.r.U.row H)

private def covers (p : ℕ) (L : List Rule) (u v : ℤ) (T : ℕ) : Bool :=
  decide ((u^2+v^2+1)%(p:ℤ)=0) &&
    hit p L (normal u v 0 1) (T%1024) &&
    (List.range p).all (fun i => hit p L (normal u v 1 i) ((T >>> (10*(i+1)))%1024))

theorem reject {n : ℕ} {p : ℤ} {book : List Lens} {L : List Rule} {U t : V} {k : ℕ}
    (hp : Prime p) (ok : book.all (legal p)) (hn : 1000000000<n)
    (hs : Squarefree (6*n+1)) (g : Gap n) (check : L.all (valid p book 1000000000))
    (pt : Point n t) (e : t.red 3=one) (m : hit p L U k) (d : p ∣ U.dot t) : False := by
  unfold hit at m
  split at m
  · contradiction
  next a ha =>
    let H := frame (4*(k%4))
    simp only [Bool.and_eq_true,decide_eq_true_eq] at m
    have hv := List.all_eq_true.mp check _ (List.mem_of_getElem? ha)
    have py : Point n (H.ev t) := conserve m.1.1 pt (by simp [H,V.scale])
    apply exclude hp ok hn hs g hv py
    constructor
    · have e' : t.red 3=one.red 3 := by rw [e]; rfl
      exact (red_ev e' H).trans m.1.2
    rw [← ev_row]
    exact transport hp m.2 d

private def Solves (p : ℕ) : Prop :=
  ∀ (n : ℕ), 1000000000<n → Squarefree (6*n+1) → Gap n →
    ∀ r : ZMod p, r^2≠-2*(6*(n : ZMod p)+1)

theorem solves {p : ℕ} {book : List Lens} {L : List Rule} {u v : ℤ} {T : ℕ}
    (hp : p.Prime)
    (check : book.all (legal p) && L.all (valid p book 1000000000))
    (cov : covers p L u v T) : Solves p := by
  intro n hn hs g r hr
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,pt,et⟩ := firstPoint g
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at cov
  rw [Bool.and_eq_true] at check
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h : ∃ r : ZMod p, r^2=-(Q t : ZMod p) := by
    refine ⟨r,?_⟩
    rw [pt.norm]
    push_cast
    rw [neg_mul] at hr
    exact hr
  rcases select cov.1.1 h with ht|⟨i,hi,ht⟩
  · exact reject hp' check.1 hn hs g check.2 pt et cov.1.2 ht
  exact reject hp' check.1 hn hs g check.2 pt et
    (List.all_eq_true.mp cov.2 i (List.mem_range.mpr hi)) ht

/-
If x²+9y²+18z²=m, repeated rotations of y²+2z² let us keep x
fixed while reaching the boundary of divisibility by 3. Here failure
of the required orientation is particularly restrictive.
-/

theorem primitive (k : ℕ) (hk : 0<k) {y z : ℕ} (e : y^2+2*z^2=k) :
    ∃ u v : ℕ, u^2+2*v^2=k ∧ (u%3≠0 ∨ v%3≠0) := by
  induction k using Nat.strong_induction_on generalizing y z with
  | h k ih =>
    by_cases h : y%3=0 ∧ z%3=0
    · obtain ⟨a,ha⟩ := (show 3 ∣ y by omega)
      obtain ⟨b,hb⟩ := (show 3 ∣ z by omega)
      have he : 9*(a^2+2*b^2)=k := by rw [← e,ha,hb];ring
      obtain ⟨u,v,hu,hv⟩ := ih (a^2+2*b^2) (by omega) (by omega) (y:=a) (z:=b) rfl
      have hx : 9*(u^2+2*v^2)=k := by omega
      by_cases hp : (u+4*v)%3=0
      · refine ⟨((4*(v : ℤ)-u)).natAbs,2*u+v,?_,Or.inl ?_⟩
        · zify at hx ⊢
          rw [sq_abs]
          linear_combination hx
        omega
      refine ⟨u+4*v,(2*(u : ℤ)-v).natAbs,?_,Or.inl hp⟩
      zify at hx ⊢
      rw [sq_abs]
      linear_combination hx
    exact ⟨y,z,e,by omega⟩

theorem parity (a : ℤ) : a^2%2=a%2 := by
  rw [sq,Int.mul_emod]
  rcases (show a%2=0 ∨ a%2=1 by omega) with e|e <;> rw [e] <;> decide

theorem lower {n : ℕ} (g : Gap n) {x y z : ℕ}
    (e : x^2+9*y^2+18*z^2=6*n+1) : x%3=1 ∧ 3*y+6*z+7≤x := by
  zify at e
  have key (a : ℤ) (ha : a^2=(x:ℤ)^2) (h₃ : a%3=1) : 3*y+6*z+7≤a := by
    have h₂ := parity a
    have hy := parity y
    by_contra! h
    apply g
    refine ⟨3*y+6*z-a,a+y+2*z,(z:ℤ)-y,?_,by omega,by omega⟩
    linear_combination 4*e+4*ha
  have hx := OMA.R_OeisA240088_conjecture_R3.square_mod_three x
  have hu : (x:ℤ)%3=1 := by
    by_contra h
    split at hx
    · omega
    have := key (-x) (neg_sq _) (by omega)
    omega
  have := key x rfl hu
  omega

theorem upper {n : ℕ} (g : Gap n) {a b c : ℤ}
    (e : a^2+b^2+2*c^2=6*(n:ℤ)+1) (ha : a%3=1) (hb : b%3=1) (hc : c%3=2) :
    a+7≤b+2*c := by
  have ha' := parity a
  have hb' := parity b
  by_contra! h
  exact g (cap (by omega) e ha hb hc (by omega))

theorem tests {n : ℕ} (g : Gap n) {x y z : ℕ}
    (e : x^2+9*y^2+18*z^2=6*n+1) (h : y%3≠0 ∨ z%3≠0) :
    (y%3=1 ∧ z%3=0 ∧ x+7+2*z≤5*y) ∨
    (y%3=2 ∧ z%3=1 ∧ x+7+2*z≤5*y) ∨
    (y%3=2 ∧ z%3=2 ∧ x+7≤5*y+2*z) := by
  have ⟨hx,hy⟩ := lower g e
  zify at e
  have a (w : ℤ) (hw : w^2=(z:ℤ)^2) (hh : ((y:ℤ)+w)%3≠0) :
      ((y:ℤ)+w)%3=1 ∧ (x:ℤ)+7≤5*y+2*w := by
    by_cases he : ((y:ℤ)+w)%3=1
    · refine ⟨he,?_⟩
      have := upper g (a:=x) (b:=y+4*w) (c:=2*y-w)
        (by linear_combination e+18*hw) (by omega) (by omega) (by omega)
      omega
    have := upper g (a:=x) (b:=-y-4*w) (c:=w-2*y)
      (by linear_combination e+18*hw) (by omega) (by omega) (by omega)
    have := sq_eq_sq_iff_eq_or_eq_neg.mp hw
    omega
  have hp := a z rfl
  have hm := a (-z) (neg_sq _)
  by_cases hp' : ((y:ℤ)+z)%3=0
  · have := hm (by omega)
    omega
  have a' := hp hp'
  by_cases hm' : ((y:ℤ)-z)%3=0
  · omega
  have := hm (by omega)
  omega

theorem narrow {n : ℕ} (g : Gap n) {x y z : ℕ}
    (e : x^2+9*y^2+18*z^2=6*n+1) (h : y%3≠0 ∨ z%3≠0) :
    (y%3=1 ∧ z%3=0 ∧ x+7+2*z≤5*y) ∨
    (y%3=2 ∧ z%3=2 ∧ x+7≤5*y+2*z ∧ 5*y+7≤x+2*z ∧ y%9=4*z%9) := by
  have h₀ := (lower g e).2
  rcases tests g e h with h₁|h₂|h₃
  · exact Or.inl h₁
  · obtain ⟨u,hu⟩ := (show 3 ∣ y+4*z by omega)
    obtain ⟨v,hv⟩ := (show 3 ∣ 2*y-z by omega)
    have hv' : 2*y=z+3*v := by omega
    have he : x^2+9*u^2+18*v^2=6*n+1 := by
      zify at hu hv' e ⊢
      linear_combination e-((y:ℤ)+4*z+3*u)*hu-2*(2*(y:ℤ)-z+3*v)*hv'
    have := lower g he
    omega
  right
  obtain ⟨u,hu⟩ := (show (3:ℤ) ∣ (y:ℤ)-4*z by omega)
  obtain ⟨v,hv⟩ := (show 3 ∣ 2*y+z by omega)
  have he : x^2+9*u.natAbs^2+18*v^2=6*n+1 := by
    zify at hv e ⊢
    rw [sq_abs]
    linear_combination e-((y:ℤ)-4*z+3*u)*hu-2*(2*(y:ℤ)+z+3*v)*hv
  have h₁ := (lower g he).2
  have h₂ : u.natAbs%3=0 := by
    by_contra h
    have h' := tests g he (Or.inl h)
    omega
  omega

/- Shifting masks of sums by the successive differences of the squares.
Only the implication from a set bit to a witness is needed. -/

theorem band {b k i x j d : ℕ} :
    let tri := fun t : ℕ => t*(t+1)/2
    let pen := fun z : ℕ => z*(3*z-1)/2
    let width := fun y : ℕ => (2*y+1)
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 1 (fun r t => t ||| (1 <<< tri (r+1)))
    let P : ℕ → ℕ := Nat.rec (T x) (fun r t => t ||| (T x <<< pen (r+1)))
    let A := P j &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, (b+k)^2≤n → n<(b+i)^2 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 := by
  intro tri pen width low T P A B ok
  let hit := fun n y : ℕ => ∃ t z, tri t+y^2+pen z=n
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, tri t=n := by
    induction l with
    | zero =>
      change Nat.testBit 1 n at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨0,h.symm⟩
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< tri (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨l+1,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, tri t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts x n h
      exact ⟨t,0,ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T x <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (y^2+n) y := by
    rw [show A=P j &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps j n h.1
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : y^2+(width y+n)=(y+1)^2+n := by
    unfold width;ring
  have pb {l n : ℕ} (h : (B l).testBit n) : ∃ y ≤ b+l, hit ((b+l)^2+n) y := by
    induction l generalizing n with
    | zero => exact ⟨b,le_rfl,pa h b⟩
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ⟨_,le_rfl,pa h _⟩
      · obtain ⟨y,hy,e⟩ := ih h
        rw [jump] at e
        exact ⟨y,by omega,e⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := (Nat.pow_le_pow_left (show b+0≤b+k by omega) 2)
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
      have := (Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2)
      omega
    let r := n-(b+i)^2
    have ht : r < width (b+i) := by
      have hw := jump (b+i) 0
      rw [← Nat.add_assoc] at he
      unfold r
      omega
    have low_bit : (low (width (b+i))).testBit r = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    rw [show n=(b+i)^2+r by unfold r;omega]
    obtain ⟨y,_,t,z,h⟩ := pb eq
    exact ⟨t,y,z,h.symm⟩

/- Every interval is checked by kernel reduction. -/

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem checked (n : ℕ) (hn : n≤1000000000) :
    ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 := by
  have b0 : ∀ n : ℕ, 0≤n → n<2190400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=0) (k:=0) (i:=1480) (x:=300) (j:=250) (d:=59505) (by decide +kernel)

  have b1 : ∀ n : ℕ, 2190400≤n → n<8761600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=1452) (k:=28) (i:=1508) (x:=558) (j:=323) (d:=155168) (by decide +kernel)

  have b2 : ∀ n : ℕ, 8761600≤n → n<19713600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=2932) (k:=28) (i:=1508) (x:=673) (j:=390) (d:=226362) (by decide +kernel)

  have b3 : ∀ n : ℕ, 19713600≤n → n<35046400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=4409) (k:=31) (i:=1511) (x:=789) (j:=457) (d:=311089) (by decide +kernel)

  have b4 : ∀ n : ℕ, 35046400≤n → n<54760000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=5889) (k:=31) (i:=1511) (x:=725) (j:=604) (d:=418774) (by decide +kernel)

  have b5 : ∀ n : ℕ, 54760000≤n → n<78854400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=7366) (k:=34) (i:=1514) (x:=755) (j:=629) (d:=578887) (by decide +kernel)

  have b6 : ∀ n : ℕ, 78854400≤n → n<107329600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=8844) (k:=36) (i:=1516) (x:=782) (j:=652) (d:=759955) (by decide +kernel)

  have b7 : ∀ n : ℕ, 107329600≤n → n<140185600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=10316) (k:=44) (i:=1524) (x:=776) (j:=746) (d:=982252) (by decide +kernel)

  have b8 : ∀ n : ℕ, 140185600≤n → n<177422400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=11802) (k:=38) (i:=1518) (x:=835) (j:=803) (d:=982628) (by decide +kernel)

  have b9 : ∀ n : ℕ, 177422400≤n → n<219040000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=13286) (k:=34) (i:=1514) (x:=1048) (j:=873) (d:=951987) (by decide +kernel)

  have b10 : ∀ n : ℕ, 219040000≤n → n<265038400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=14762) (k:=38) (i:=1518) (x:=1160) (j:=967) (d:=1195374) (by decide +kernel)

  have b11 : ∀ n : ℕ, 265038400≤n → n<315417600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=16238) (k:=42) (i:=1522) (x:=958) (j:=921) (d:=1396627) (by decide +kernel)

  have b12 : ∀ n : ℕ, 315417600≤n → n<370177600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=17729) (k:=31) (i:=1511) (x:=1254) (j:=1045) (d:=1194923) (by decide +kernel)

  have b13 : ∀ n : ℕ, 370177600≤n → n<429318400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=19201) (k:=39) (i:=1519) (x:=1211) (j:=1009) (d:=1563089) (by decide +kernel)

  have b14 : ∀ n : ℕ, 429318400≤n → n<492840000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=20681) (k:=39) (i:=1519) (x:=1258) (j:=1048) (d:=1658261) (by decide +kernel)

  have b15 : ∀ n : ℕ, 492840000≤n → n<560742400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=22157) (k:=43) (i:=1523) (x:=1141) (j:=1097) (d:=2004583) (by decide +kernel)

  have b16 : ∀ n : ℕ, 560742400≤n → n<633025600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=23641) (k:=39) (i:=1519) (x:=1303) (j:=1086) (d:=1932708) (by decide +kernel)

  have b17 : ∀ n : ℕ, 633025600≤n → n<670810000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=25114) (k:=46) (i:=786) (x:=1255) (j:=1207) (d:=2393006) (by decide +kernel)

  have b18 : ∀ n : ℕ, 670810000≤n → n<709689600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=25859) (k:=41) (i:=781) (x:=1362) (j:=1135) (d:=2141408) (by decide +kernel)

  have b19 : ∀ n : ℕ, 709689600≤n → n<749664400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=26597) (k:=43) (i:=783) (x:=1321) (j:=1101) (d:=2354086) (by decide +kernel)

  have b20 : ∀ n : ℕ, 749664400≤n → n<790734400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=27332) (k:=48) (i:=788) (x:=1203) (j:=1337) (d:=2702617) (by decide +kernel)

  have b21 : ∀ n : ℕ, 790734400≤n → n<832899600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=28068) (k:=52) (i:=792) (x:=1183) (j:=1314) (d:=2991932) (by decide +kernel)

  have b22 : ∀ n : ℕ, 832899600≤n → n<876160000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=28806) (k:=54) (i:=794) (x:=1348) (j:=1296) (d:=3158923) (by decide +kernel)

  have b23 : ∀ n : ℕ, 876160000≤n → n<920515600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=29551) (k:=49) (i:=789) (x:=1329) (j:=1278) (d:=2923943) (by decide +kernel)

  have b24 : ∀ n : ℕ, 920515600≤n → n<965966400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=30297) (k:=43) (i:=783) (x:=1322) (j:=1271) (d:=2657688) (by decide +kernel)

  have b25 : ∀ n : ℕ, 965966400≤n → n<1000014129 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=31032) (k:=48) (i:=591) (x:=1535) (j:=1279) (d:=3050424) (by decide +kernel)
  by_cases hi0 : n<2190400
  · exact b0 n (by omega) hi0
  by_cases hi1 : n<8761600
  · exact b1 n (by omega) hi1
  by_cases hi2 : n<19713600
  · exact b2 n (by omega) hi2
  by_cases hi3 : n<35046400
  · exact b3 n (by omega) hi3
  by_cases hi4 : n<54760000
  · exact b4 n (by omega) hi4
  by_cases hi5 : n<78854400
  · exact b5 n (by omega) hi5
  by_cases hi6 : n<107329600
  · exact b6 n (by omega) hi6
  by_cases hi7 : n<140185600
  · exact b7 n (by omega) hi7
  by_cases hi8 : n<177422400
  · exact b8 n (by omega) hi8
  by_cases hi9 : n<219040000
  · exact b9 n (by omega) hi9
  by_cases hi10 : n<265038400
  · exact b10 n (by omega) hi10
  by_cases hi11 : n<315417600
  · exact b11 n (by omega) hi11
  by_cases hi12 : n<370177600
  · exact b12 n (by omega) hi12
  by_cases hi13 : n<429318400
  · exact b13 n (by omega) hi13
  by_cases hi14 : n<492840000
  · exact b14 n (by omega) hi14
  by_cases hi15 : n<560742400
  · exact b15 n (by omega) hi15
  by_cases hi16 : n<633025600
  · exact b16 n (by omega) hi16
  by_cases hi17 : n<670810000
  · exact b17 n (by omega) hi17
  by_cases hi18 : n<709689600
  · exact b18 n (by omega) hi18
  by_cases hi19 : n<749664400
  · exact b19 n (by omega) hi19
  by_cases hi20 : n<790734400
  · exact b20 n (by omega) hi20
  by_cases hi21 : n<832899600
  · exact b21 n (by omega) hi21
  by_cases hi22 : n<876160000
  · exact b22 n (by omega) hi22
  by_cases hi23 : n<920515600
  · exact b23 n (by omega) hi23
  by_cases hi24 : n<965966400
  · exact b24 n (by omega) hi24
  exact b25 n (by omega) (by omega)

/- Initial points for the large and small arguments. -/

theorem seed {n : ℕ} (g : Gap n) (hn : 0<n) (hs : Squarefree (6*n+1)) :
    ∃ x y z : ℕ, x^2+9*y^2+18*z^2=6*n+1 ∧ (y%3≠0 ∨ z%3≠0) := by
  obtain ⟨⟨a,b,c⟩,pt,hr⟩ := firstPoint g
  have e := pt.norm
  have h := coords pt.good
  simp only [V.red,one,V.mk.injEq] at hr
  simp only [Q,pair,V.dot,←sq] at e
  obtain ⟨x,hx⟩ := (show 2 ∣ a+b by omega)
  obtain ⟨y,hy⟩ := (show 6 ∣ a-b by omega)
  obtain ⟨z,hz⟩ := (show 6 ∣ c by omega)
  have ha : a=x+3*y := by omega
  have hb : b=x-3*y := by omega
  have en : x.natAbs^2+9*y.natAbs^2+18*z.natAbs^2=6*n+1 := by
    rw [ha,hb,hz] at e
    zify
    rw [sq_abs,sq_abs,sq_abs]
    linarith only [e]
  have hp : 0<y.natAbs^2+2*z.natAbs^2 := by
    by_contra! h
    have hd : x.natAbs*x.natAbs=6*n+1 := by rw [←sq];omega
    have h₁ := Nat.isUnit_iff.mp (hs _ (dvd_of_eq hd))
    rw [h₁] at hd
    omega
  obtain ⟨u,v,hq,h'⟩ := primitive _ hp (y:=y.natAbs) (z:=z.natAbs) rfl
  exact ⟨x.natAbs,u,v,by omega,h'⟩

theorem small {n : ℕ} (hn : n≤1000000000) : ¬ Gap n := by
  intro h
  obtain ⟨a,b,c,he⟩ := checked n hn
  have ht : 2*(a*(a+1)/2)=a*(a+1) := by
    have : 2 ∣ a*(a+1) := by
      rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ a by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ a+1 by omega) _
    omega
  have hp : 2*(c*(3*c-1)/2)=c*(3*c-1) := by
    have : 2 ∣ c*(3*c-1) := by
      rcases Nat.even_or_odd c with ⟨k,hk⟩|⟨k,hk⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ c by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ 3*c-1 by omega) _
    omega
  have he' : 2*n=a*(a+1)+2*b^2+c*(3*c-1) := by omega
  apply h
  refine ⟨6*c-1,2*a+1,b,?_,by omega,by omega⟩
  rcases c with _|c
  · simp only [Nat.cast_zero,mul_zero,Nat.zero_sub,add_zero] at he' ⊢
    zify at he'
    linear_combination -12*he'
  zify [show 1≤3*(c+1) by omega] at he'
  push_cast
  linear_combination -12*he'

/- The following rules are proof data for each prime, in increasing order. -/

private def lenses5 := library 5
  [8525984,8784032,8521887,8521889,8259744,8517792]

private def rules5 : List Rule :=
  [straight 0x202 0x184018400050004,straight 0x40400 0x4030400010000]

private def lenses7 := library 7
  [8788127,8788129,8263839,8263841,8779935,8779937,8255647,8255649]

private def rules7 : List Rule :=
  [straight 0x40403 0x85008200050000,straight 0x40602 0x107010700040001]

private def lenses11 := library 11
  [8788192,8526047,8526049,8263904,8784095,8784097,8259807,8259809,8780000,8517855,8517857,8255712]

private def rules11 : List Rule :=
  [straight 0x40203 0x4038200010000,
    loopAt 0x40601 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x1020102058a0008) (s 0 (d 0x14058700110010) (s 3 (d 0x59a000100190018) (s 1 (d 0x600060594001e) (d 0x48504850594001e) (d 0x24048000210020)) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x5920010)) (d 0x30003058a0008)),
    straight 0x40e04 0x5048500010000,
    loopAt 0x41403 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6028200090008) (d 0x285000300090008))]

private def lenses13 := library 13
  [8530144,9046240,8521950,8521954,7997664,8513760,9054367,9054369,8792222,8792226,8267934,8267938,
    8005791,8005793]

private def rules13 : List Rule :=
  [straight 0x205 0x205020500050004,straight 0x40604 0x682000500040000,
    straight 0x40803 0x483048300040001,straight 0x40a00 0x4008200010000]

private def lenses17 := library 17
  [8526112,8784160,8522015,8522017,8259872,8517920,9054432,8530142,8530146,8005856,9046238,9046242,
    7997662,7997666,9038048,8513758,8513762,7989472]

private def rules17 : List Rule :=
  [straight 0x204 0x4018200010000,straight 0x40207 0x4060300010000,
    branch 0x40800 (s 2 (s 3 (d 0x904090403160014) (d 0x312000700110010) (d 0x313000200110010)) (s 0 (d 0x4000403160014) (d 0x312090200110010) (d 0x14000000110010)) (d 0xc038300090008)),
    straight 0x40a05 0x4090400010000,
    loopAt 0x41401 ⟨⟨26,7,2⟩,⟨7,-22,-14⟩,⟨-2,14,-23⟩⟩ 27 ⟨-7,-1,0⟩ ⟨0,-1,-1⟩ (s 2 (d 0x4020402088a0008) (d 0x6088f00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4089f00190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩) (d 0x501089f00190018)) (d 0x15000500110010))),
    loopAt 0x42007 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6070200090008) (d 0x30705000c0008))]

private def lenses19 := library 19
  [8788255,8788257,8263967,8263969,8780063,8780065,8255775,8255777,8796384,8534239,8534241,8272096,
    9312480,8526045,8526051,7739616,9308383,8784099,8259805,7735521]

private def rules19 : List Rule :=
  [straight 0x40206 0x4060600010000,straight 0x40603 0x4098200010000,straight 0x40c01 0x40a0400010000,
    straight 0x40e08 0x4008300010000,
    loopAt 0x41007 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x102010a010f0008) (s 0 (d 0xe000400110010) (s 3 (d 0x16000100190018) (d 0x16038100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x105000300090008)),
    loopAt 0x42406 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6050600090008) (d 0x503000300090008))]

private def lenses23 := library 23
  [9058527,9058529,8796382,8796386,8272094,8272098,8009951,8009953,9316575,9316577,8792285,8792291,
    8267997,8268003,7743711,7743713,9312478,9050339,8001757,7739618,9304286,9042147,7993565,7731426]

private def rules23 : List Rule :=
  [branch 0x40408 (s 2 (d 0xc080200090008) (d 0x60c0b00090008) (d 0x8060c09000d0008)),
    straight 0x40606 0x4038600010000,straight 0x4080b 0x4068600010000,
    straight 0x41604 0xb01000500040000,straight 0x41e02 0x4030200010000,
    straight 0x42203 0x4048300010000]

private def lenses29 := library 29
  [8530272,9046368,8522078,8522082,7997792,8513888,9058592,8534302,8534306,8010016,9316640,8530205,
    8530211,7743776,9308446,9308450,9046301,9046307,7997725,7997731,7735582,7735586,9300256,8513821,
    8513827,7727392,9034016,8509726,8509730,7985440]

private def rules29 : List Rule :=
  [straight 0x20c 0x5020300010000,straight 0x4040d 0x50c0400010000,straight 0x4100e 0x502000500040000,
    straight 0x4120b 0xb020b0500010000,
    branch 0x41800 (s 2 (d 0xe0400090008) (d 0x6008c00090008) (d 0xe01000300090008)),
    straight 0x41c08 0x40b8500010000,straight 0x42002 0x4098200010000,
    straight 0x42409 0x487048200040000]

private def lenses31 := library 31
  [8792415,8792417,8268127,8268129,9050463,9050465,8788318,8788322,8264030,8264034,8001887,8001889,
    9042271,9042273,8780126,8780130,8255838,8255842,7993695,7993697,8776031,8776033,8251743,8251745,
    9320670,9320674,9058525,9058531,8009949,8009955,7747806,7747810]

private def rules31 : List Rule :=
  [straight 0x4080d 0x5020300010000,straight 0x40a06 0xf800f8000040000,
    straight 0x40c05 0xd830d8300040001,
    branch 0x41608 (s 3 (d 0xd080500090008) (d 0x7060d00090008) (d 0x803000d000c0008)),
    branch 0x4180e (s 3 (d 0xd010d01038d000d) (d 0xc0d0700090008) (d 0x20002038d000d)),
    straight 0x41c0c 0x405040200040000,straight 0x42404 0x4030300010000,
    straight 0x42e0b 0x5010300010000]

private def lenses37 := library 37
  [8526240,8784288,8522143,8522145,8260000,8518048,9054558,9054562,8005982,8005986,9038174,9038178,
    7989598,7989602,9062687,9062689,8800542,8800546,8276254,8276258,8014111,8014113,9578783,9578785,
    8792348,8792356,8268060,8268068,7481631,7481633,9574686,9050404,8001820,7477538,9566494,9042212,
    7993628,7469346]

private def rules37 : List Rule :=
  [straight 0x206 0x184018400050004,straight 0x40608 0x40a8600010000,
    straight 0x40a0e 0xe020e0500010000,straight 0x40c00 0x4030400010000,
    branch 0x41003 (s 2 (d 0xc0b0200090008) (d 0xd0b0600090008) (d 0x110e0003000d0008)),
    straight 0x4140b 0x702070500010000,straight 0x4160a 0x680068000040001,
    straight 0x4180f 0xa060a0300010000,straight 0x42c0c 0x40e8000010000,
    straight 0x42e05 0x5100700010000]

private def lenses41 := library 41
  [8792480,8530335,8530337,8268192,9050528,8526238,8526242,8001952,9046431,9046433,8784286,8784290,
    8259998,8260002,7997855,7997857,9042336,8518046,8518050,7993760,8776096,8513951,8513953,8251808,
    8538464,9570656,8522076,8522084,7473504,8505696,9324832,8538397,8538403,7751968,9582880,8534300,
    8534308,7485728,9570589,9308452,7735580,7473443]

private def rules41 : List Rule :=
  [straight 0x209 0xe050e0500050004,
    branch 0x4020b (s 2 (d 0xb810f8d00090008) (d 0x60f8d00090008) (d 0xf890003000d0008)),
    branch 0x40406 (s 2 (d 0xc05068800090008) (d 0x6068800090008) (d 0x3068e000c0008)),
    branch 0x40614 (s 2 (d 0x7860b0a000c0008) (d 0xd078200090008) (d 0x785000300090008)),
    straight 0x40c02 0x5098300010000,straight 0x41200 0x40c8200010000,
    straight 0x41601 0x1185000500040000,straight 0x42803 0x4080400010000,
    straight 0x4340f 0x1207120200010000,straight 0x43607 0x40a8400010000,
    loopAt 0x4440e ⟨⟨26,7,2⟩,⟨7,-22,-14⟩,⟨-2,14,-23⟩⟩ 27 ⟨-7,-1,0⟩ ⟨0,-1,-1⟩ (s 2 (d 0xd840d84088c000c) (d 0x60006088c000c) (s 1 (d 0x14000100110010) (s 3 (d 0x1c030700190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩) (d 0x10303001c0018)) (d 0x15000500110010))),
    loopAt 0x4500b ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6108300090008) (d 0x10860003000d0008))]

private def lenses43 := library 43
  [8800607,8800609,8276319,8276321,9320800,8534365,8534371,7747936,9574751,9574753,8788316,8788324,
    8264028,8264036,7477599,7477601,9308509,9308515,7735645,7735651,9566559,9566561,8780124,8780132,
    8255836,8255844,7469407,7469409,9296224,8509789,8509795,7723360,8767839,8767841,8243551,8243553,
    9320733,9320739,7747869,7747875,9296157,9296163,7723293,7723299]

private def rules43 : List Rule :=
  [straight 0x40210 0x4098600010000,straight 0x40409 0x5048500010000,
    straight 0x40a13 0x507050500010000,
    loopAt 0x40c07 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x1289068600090008) (s 0 (d 0x15058500110010) (s 3 (d 0x10001058e0016) (d 0x16148700190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x128f000300090008)),
    straight 0x40e06 0x1307130700040001,
    branch 0x41008 (s 2 (d 0xd0c8200090008) (d 0x6100800090008) (d 0x31008000c0008)),
    straight 0x41202 0x5010700010000,
    branch 0x42001 (s 2 (d 0xf890008) (d 0x60f8900090008) (d 0xc030200090008)),
    straight 0x42215 0x582000500040000,
    branch 0x42605 (s 2 (d 0x1386138600050000) (d 0x6008a00090008) (d 0xc138200090008)),
    straight 0x42a11 0x5060700010000,
    loopAt 0x45410 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6088500090008) (d 0x30882000c0008))]

private def lenses47 := library 47
  [8796575,8796577,8272287,8272289,9312671,9312673,8788381,8788387,8264093,8264099,7739807,7739809,
    9304479,9304481,8780189,8780195,8255901,8255907,7731615,7731617,8771999,8772001,8247711,8247713,
    9320798,9320802,9058653,9058659,8010077,8010083,7747934,7747938,9316701,9316707,7743837,7743843,
    9300317,9300323,7727453,7727459,9296222,9296226,9034077,9034083,7985501,7985507,7723358,7723362]

private def rules47 : List Rule :=
  [straight 0x40412 0xd850d8200050000,straight 0x4060f 0x4018200010000,
    branch 0x40a10 (s 3 (d 0xa08118400090008) (d 0xa0a118200090008) (d 0xa0a000200090008)),
    branch 0x41217 (s 3 (s 2 (s 3 (d 0x1303151c00190018) (d 0x151b000700190018) (d 0x1d130500190018)) (d 0x6000615130010) (d 0x1513050200110010)) (d 0x150b028500090008) (d 0xc028300090008)),
    branch 0x41a15 (s 2 (s 3 (d 0x1095008700140010) (d 0x14008300110010) (d 0x84000200110010)) (d 0x1089098400090008) (d 0x108d0003000d0008)),
    branch 0x41e03 (s 2 (s 3 (d 0x884088407120010) (d 0x7000707120010) (d 0x717000200110010)) (d 0x6020200090008) (d 0x30205000c0008)),
    branch 0x42402 (s 2 (d 0x681110d000d0008) (d 0x6110900090008) (s 1 (d 0x14000100110010) (d 0x14018000110010) (d 0x15000500110010))),
    straight 0x42e09 0xf870f8200010000,
    branch 0x43213 (s 2 (s 3 (d 0x1184079000110010) (d 0x14118200110010) (d 0x795000200110010)) (d 0x6078800090008) (d 0x30003078d000d)),
    straight 0x4340d 0x1585158200010000,straight 0x43816 0x805000500040000,
    branch 0x43e05 (s 2 (s 3 (d 0x216120400110010) (d 0x216000700110010) (d 0x217000200110010)) (d 0xc070500090008) (d 0x20e000300090008))]

private def lenses53 := library 53
  [8530400,9046496,8522206,8522210,7997920,8514016,8800672,8538527,8538529,8276384,9058718,9058722,
    8010142,8010146,9316766,9316770,9054621,9054627,8006045,8006051,7743902,7743906,9574816,8526236,
    8526244,7477664,9570719,9570721,8784284,8784292,8259996,8260004,7473567,7473569,9566624,8518044,
    8518052,7469472,9300382,9300386,9038237,9038243,7989661,7989667,7727518,7727522,9034142,9034146,
    7985566,7985570,8767904,8505759,8505761,8243616]

private def rules53 : List Rule :=
  [straight 0x217 0x205020500050004,straight 0x40613 0x603000500040000,
    straight 0x40806 0x40f8200010000,
    branch 0x40c04 (s 3 (d 0x2820282128a0008) (d 0x7128f00090008) (d 0x20002128a0008)),
    branch 0x4160e (s 2 (s 3 (s 2 (d 0xa18060300190018) (d 0xd910006001d0018) (d 0x1c060700190018)) (d 0x700070a150015) (d 0x16030a1500110010)) (d 0x60a0d00090008) (d 0xc0d8500090008)),
    branch 0x41a19 (s 2 (s 3 (s 2 (s 3 (s 2 (s 3 (s 2 (d 0xe860a350db90038) (d 0xdb9000600390038) (d 0x1a98000300390038)) (d 0x35170500310030) (d 0x200020014051d)) (d 0x2c098600290028) (d 0x2d098200290028)) (d 0xda71a8500210020) (d 0x20a1d00240020)) (d 0xd9f000600190018) (d 0x1d050200190018)) (d 0xd97140500110010) (d 0x140314030d970014)) (s 0 (d 0xd97000400110010) (d 0x14058500110010) (d 0x14000000110010)) (d 0xd8f000300090008)),
    branch 0x41c0b (s 3 (d 0xd068200090008) (d 0x7148800090008) (d 0xc068600090008)),
    straight 0x42209 0x4198500010000,straight 0x42e00 0x4008200010000,straight 0x43012 0x50a8200010000,
    branch 0x4380d (s 3 (s 2 (s 3 (s 2 (s 3 (d 0x1a2b180500290028) (d 0x2c180100290028) (d 0x21017002c0028)) (d 0x7851a2100210020) (d 0x3000300191a21)) (d 0x1c100300190018) (d 0x21a1900190018)) (d 0x14138400110010) (d 0x300031a160015)) (d 0x71a0900090008) (d 0xc090300090008)),
    branch 0x44403 (s 3 (s 2 (s 3 (s 2 (d 0x25060300210020) (d 0x60d9100210020) (d 0x607142000210020)) (d 0x70007141f001d) (d 0x1c160300190018)) (d 0x1417000600110010) (d 0x90d8500110010)) (d 0x7000714080009) (d 0xc0a0200090008)),
    branch 0x44618 (s 2 (s 3 (d 0x2820282128a0008) (d 0x597000700110010) (d 0x20002128a0008)) (d 0xc128500090008) (d 0x58f000300090008)),
    straight 0x45811 0x4130400010000]

private def lenses59 := library 59
  [8796640,8534495,8534497,8272352,9312736,8526301,8526307,7739872,9308639,9308641,8784349,8784355,
    8260061,8260067,7735775,7735777,9304544,8518109,8518115,7731680,8772064,8509919,8509921,8247776,
    9328992,8542557,8542563,7756128,9324893,9324899,7752029,7752035,9845088,9582941,9582947,9320796,
    9320804,8534373,8534363,7747932,7747940,7485789,7485795,7223648,9832797,9308517,7735643,7211363,
    9558365,9558371,9296220,9296228,7723356,7723364,7461213,7461219,9292125,9292131,7719261,7719267]

private def rules59 : List Rule :=
  [branch 0x40217 (s 2 (d 0x2030e0c00090008) (d 0x60e0c00090008) (d 0x30e08000c0008)),
    straight 0x40607 0x684000500040000,straight 0x40c09 0x4110300010000,
    straight 0x40e03 0x5098300010000,straight 0x41011 0x50a8500010000,straight 0x41206 0x50f0700010000,
    straight 0x41a13 0x4100200010000,straight 0x42412 0x1306130300010000,
    straight 0x4260d 0x1883188400010000,straight 0x42c14 0xb830b8400010000,
    straight 0x43e0a 0x51a8400010000,straight 0x44801 0x1085000500040000,
    straight 0x44e16 0x4080400010000,
    loopAt 0x45408 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0xa0a110300090008) (s 0 (d 0xa12000400110010) (s 3 (d 0xa1a000100190018) (d 0x1c038100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0xa0a000300090008)),
    straight 0x4621c 0x5128700010000,
    loopAt 0x47417 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x60d030d8d0008) (d 0x30d060d880008))]

private def lenses61 := library 61
  [9054686,9054690,8006110,8006114,9038302,9038306,7989726,7989730,8542624,9324960,8538525,8538531,
    7752096,9583008,8534428,8534436,7485856,9832864,9570717,9570723,9308572,9308580,8522149,8522139,
    7735708,7735716,7473565,7473571,7211424,9558432,8509852,8509860,7461280,9292192,8505757,8505763,
    7719328,8501664,9587038,9587042,9062748,9062756,8014172,8014180,7489886,7489890,9578844,9578852,
    7481692,7481700,9562460,9562468,7465308,7465316,9554270,9554274,9029980,9029988,7981404,7981412,
    7457118,7457122]

private def rules61 : List Rule :=
  [straight 0x20b 0xb850b8500050004,straight 0x40413 0x50f8400010000,
    branch 0x41016 (s 3 (d 0xc040c041b8e000d) (d 0x700071b8e000d) (d 0xc0c0200090008)),
    straight 0x41600 0x4048200010000,straight 0x41a0e 0x82008200040000,
    straight 0x41c0d 0x107010500050000,straight 0x4201d 0x40a0300010000,
    straight 0x42219 0x1904190300010000,straight 0x42602 0xd050d0400040000,
    straight 0x42a1e 0x682000500040000,straight 0x42c08 0x1706170400010000,
    straight 0x43a10 0x582000500040000,
    branch 0x43c15 (s 2 (d 0xc150300090008) (s 0 (d 0xf13000400110010) (d 0x901090115080011) (d 0x15080011)) (d 0xf0b000300090008)),
    straight 0x44811 0x1503000500040000,
    branch 0x44c12 (s 2 (d 0x1d8a0e0200090008) (d 0x1d8a0e0400090008) (d 0x1d8a000300090008)),
    straight 0x45617 0x4180300010000]

private def lenses67 := library 67
  [8788511,8788513,8264223,8264225,8780319,8780321,8256031,8256033,8800735,8800737,8276447,8276449,
    9320928,8534493,8534499,7748064,9574879,9574881,8788444,8788452,8264156,8264164,7477727,7477729,
    9308637,9308643,7735773,7735779,9566687,9566689,8780252,8780260,8255964,8255972,7469535,7469537,
    9296352,8509917,8509923,7723488,8767967,8767969,8243679,8243681,9591135,9591137,8804700,8804708,
    8280412,8280420,7493983,7493985,9849183,9849185,8800613,8800603,8276325,8276315,7227743,7227745,
    9836892,9574757,7477595,7215460,9828700,9566565,7469403,7207268]

private def rules67 : List Rule :=
  [branch 0x40214 (s 2 (d 0xd0f0502000d0008) (d 0x60d0900090008) (d 0x5050d0900090008)),
    branch 0x4040e (s 2 (s 3 (d 0x28502850001000d) (d 0x7221100150010) (d 0x2213000200140010)) (d 0xc1e0200090008) (d 0xd1e0600090008)),
    branch 0x40e21 (s 2 (s 3 (s 2 (d 0x203020300050009) (d 0x1d1b000600190018) (d 0x31d1c00190018)) (d 0x1f011d1400110010) (d 0x141f0700110010)) (d 0x61d0c00090008) (d 0x1d0b0003000d0008)),
    branch 0x4140a (s 2 (s 3 (d 0x697120200110010) (d 0x697000700110010) (d 0x691000200110010)) (s 0 (d 0x697000400110010) (s 3 (d 0x69f000100190018) (s 1 (d 0x6a7000600210020) (d 0x6a1210600210020) (s 2 (d 0x18501850003210a) (d 0x2c000500290028) (d 0x1c1b018300260028))) (d 0x1c1b8100190018)) (d 0x14000000110010)) (d 0x6890a0500090008)),
    straight 0x41812 0xe830e8400010000,straight 0x41c02 0x41a0600010000,
    straight 0x4240c 0x4060200010000,
    loopAt 0x42618 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x40404040000000c) (s 0 (d 0x141c8100110010) (s 3 (d 0x1a991f0400190018) (d 0x1f0200041a990018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x1a89000300090008)),
    branch 0x42801 (s 3 (s 2 (s 3 (s 2 (s 3 (d 0x28502850001000d) (d 0x7001d0ba30028) (d 0x2072e002c0028)) (d 0x251e0200210020) (d 0x241e0600210020)) (d 0x71f000700190018) (d 0x2204071e00190018)) (d 0x151e8300110010) (d 0x7171e8500110010)) (s 1 (d 0x717000500110010) (d 0x7170f8700110010) (d 0x15000100110010)) (d 0xc0b8400090008)),
    straight 0x42e1a 0x4088300010000,straight 0x43417 0x507050200010000,
    straight 0x43a1e 0x82008200040000,straight 0x43c1d 0x107010500050000,
    branch 0x4401c (s 3 (d 0xa0f1202000d0008) (d 0xc120400090008) (d 0x20a0a000c0008)),
    straight 0x44207 0x4210500010000,
    branch 0x44e20 (s 2 (s 3 (s 2 (s 3 (d 0x82008200040008) (d 0x7102100210020) (d 0x18000210240020)) (d 0x1d1f8000190018) (d 0x1c1f8600190018)) (d 0x1c02101100110010) (d 0x1011000200140010)) (d 0xc1b8300090008) (d 0x1b87100900090008)),
    straight 0x45613 0x1887188200010000,
    loopAt 0x48414 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x60e0500090008) (d 0xe020003000d0008))]

private def lenses71 := library 71
  [9320926,9320930,9058781,9058787,8010205,8010211,7748062,7748066,9316829,9316835,7743965,7743971,
    9300445,9300451,7727581,7727587,9296350,9296354,9034205,9034211,7985629,7985635,7723486,7723490,
    9329055,9329057,8804765,8804771,8280477,8280483,7756191,7756193,9845151,9845153,8796581,8796571,
    8272293,8272283,7223711,7223713,9836957,9836963,9312677,9312667,7739813,7739803,7215517,7215523,
    9828765,9828771,9304485,9304475,7731621,7731611,7207325,7207331,9820575,9820577,8772005,8771995,
    8247717,8247707,7199135,7199137,9288095,9288097,8763805,8763811,8239517,8239523,7715231,7715233]

private def rules71 : List Rule :=
  [straight 0x4080e 0x2201000500040000,straight 0x40a14 0x1603160600010000,
    straight 0x41013 0x5158700010000,straight 0x41622 0x4010700010000,
    straight 0x41c04 0x1786178400010000,straight 0x41e16 0x41c8500010000,
    straight 0x4200d 0x4058600010000,straight 0x42805 0x5118700010000,
    straight 0x42c0f 0x1002000500040000,straight 0x42e1f 0x983098400010000,
    straight 0x43a09 0x40e8600010000,straight 0x43e17 0x4060200010000,straight 0x44a0b 0x4090500010000,
    straight 0x44e12 0x4108300010000,straight 0x46808 0x1d871d8100050000,
    branch 0x46a20 (s 2 (d 0x2101240900090008) (d 0x6240900090008) (s 1 (d 0x14000100110010) (d 0x210f140000150010) (d 0x15000500110010))),
    straight 0x47410 0x4018300010000,straight 0x47c1d 0x4148500010000]

private def lenses73 := library 73
  [8534560,9054751,9054753,8792606,8792610,8268318,8268322,8006175,8006177,9050654,9050658,8002078,
    8002082,9308704,8522269,8522275,7735840,9042462,9042466,7993886,7993890,9038367,9038369,8776222,
    8776226,8251934,8251938,7989791,7989793,8509984,9062878,9062882,8014302,8014306,9578974,9578978,
    9054684,9054692,8006108,8006116,7481822,7481826,9562590,9562594,9038300,9038308,7989724,7989732,
    7465438,7465442,9030110,9030114,7981534,7981538,8808864,8546719,8546721,8284576,10099104,8526246,
    8526234,6953376,10095007,8784294,8259994,6949281,9587036,9587044,7489884,7489892,9554268,9554276,
    7457116,7457124]

private def rules73 : List Rule :=
  [branch 0x21b (s 2 (d 0xe85078800090008) (d 0x6078800090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x248324830007158c) (d 0x24860e91001c0018)) (d 0x14158200110010))),
    straight 0x4020c 0x41d0600010000,straight 0x40c06 0x4208200010000,straight 0x40e0d 0x4120300010000,
    straight 0x41009 0x2185218200050000,straight 0x41208 0x2207220700040001,
    straight 0x4161e 0x4038200010000,straight 0x41801 0x4210400010000,
    straight 0x41a07 0xf870f8200010000,
    branch 0x42014 (s 2 (s 3 (d 0x493238500150010) (d 0x496000700110010) (d 0x238623860002000d)) (d 0x6048b00090008) (d 0xc188400090008)),
    branch 0x42220 (s 2 (s 3 (s 2 (d 0x2401240100051196) (d 0xa1b240700190018) (s 1 (d 0x18000100210020) (d 0xa26168200210020) (d 0x24000500210020))) (d 0xa16000700110010) (d 0xa13000200110010)) (d 0x6118300090008) (d 0x1185000300090008)),
    branch 0x42615 (s 2 (s 3 (d 0x2207220700011810) (s 1 (d 0x1c000500190018) (d 0x181a1504001d0018) (d 0x1c000100190018)) (d 0x128d000200110010)) (d 0xc128200090008) (d 0x180a000300090008)),
    branch 0x42e1c (s 2 (d 0x160b250400090008) (d 0x160b250100090008) (d 0x250725070003000c)),
    branch 0x43600 (s 2 (s 3 (s 2 (s 3 (d 0x2207220700011810) (d 0x70f2100210020) (d 0x61d000200210020)) (d 0x1d128200190018) (d 0x30f1800190018)) (d 0x14180300110010) (d 0x15180500110010)) (d 0x60f0800090008) (s 1 (d 0x14000100110010) (s 3 (d 0x40f1900190018) (d 0x1187001d001c0018) (s 0 (d 0x2285228500030016) (d 0x1b228600240020) (d 0x25228100210020))) (d 0x15000500110010))),
    straight 0x43817 0x1087108200010000,straight 0x43c0b 0x903090400010000,
    straight 0x45211 0x303030400050000,
    loopAt 0x46813 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x2286228600001409) (s 0 (d 0x15118100110010) (s 3 (d 0x141e190700190018) (d 0x1903000400190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x3140c000c0008)),
    straight 0x46a10 0x4018300010000,
    loopAt 0x4900c ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x61c0600090008) (d 0x1c03000300090008))]

private def lenses79 := library 79
  [9066975,9066977,8804830,8804834,8280542,8280546,8018399,8018401,9841119,9841121,8792549,8792539,
    8268261,8268251,7219679,7219681,9837022,9837026,9050597,9050587,8002021,8002011,7215582,7215586,
    9828830,9828834,9042405,9042395,7993829,7993819,7207390,7207394,9824735,9824737,8776165,8776155,
    8251877,8251867,7203295,7203297,9026015,9026017,8763870,8763874,8239582,8239586,7977439,7977441,
    9329053,9329059,7756189,7756195,9845149,9845155,9320869,9320859,7748005,7747995,7223709,7223715,
    9820573,9820579,9296293,9296283,7723429,7723419,7199133,7199139,9288093,9288099,7715229,7715235,
    9853278,9853282,9066853,9066843,8018277,8018267,7231838,7231842]

private def rules79 : List Rule :=
  [straight 0x40821 0x4178400010000,straight 0x40c0b 0x41a8300010000,straight 0x41220 0x40c8500010000,
    straight 0x41606 0x1903000500040000,
    branch 0x4181f (s 2 (d 0xc048500090008) (d 0x6068d00090008) (d 0x481068d000d0008)),
    branch 0x41a0f (s 3 (d 0x1d0c1400000c0008) (d 0x71d0800090008) (d 0x14051d08000d0008)),
    straight 0x41c23 0x702000500040000,straight 0x41e0d 0x41f8500010000,
    branch 0x42a24 (s 3 (d 0xd070200090008) (d 0x7220b00090008) (d 0x220a0002000d0008)),
    straight 0x42e18 0x2802000500040000,straight 0x43017 0x2706270600040001,
    straight 0x43814 0xd070d0500010000,straight 0x43e0c 0x40e0200010000,
    branch 0x44009 (s 2 (d 0xc0d0500090008) (d 0x6030d00090008) (d 0xd01030d00090008)),
    straight 0x4460e 0xd85000500040000,
    branch 0x44a11 (s 3 (d 0x1200400090008) (d 0x7038c00090008) (d 0x2002038c00090008)),
    straight 0x45615 0x41a0200010000,straight 0x45c04 0x784000500040000,
    branch 0x4761c (s 2 (d 0x1709000d0008) (d 0x6170900090008) (d 0x16071709000d0008)),
    straight 0x47c25 0x5048500010000]

private def lenses83 := library 83
  [8788576,8526431,8526433,8264288,8784479,8784481,8260191,8260193,8780384,8518239,8518241,8256096,
    9320991,9320993,8796701,8796707,8272413,8272419,7748127,7748129,9312797,9312803,7739933,7739939,
    9304605,9304611,7731741,7731747,9296415,9296417,8772125,8772131,8247837,8247843,7723551,7723553,
    9329120,8542685,8542691,7756256,9325021,9325027,7752157,7752163,9845216,9583069,9583075,9320924,
    9320932,8534501,8534491,7748060,7748068,7485917,7485923,7223776,9832925,9832931,9308645,9308635,
    7735781,7735771,7211485,7211491,9820640,9558493,9558499,9296348,9296356,8509925,8509915,7723484,
    7723492,7461341,7461347,7199200,9292253,9292259,7719389,7719395,9288160,8501725,8501731,7715296]

private def rules83 : List Rule :=
  [straight 0x40209 0x4038200010000,straight 0x40418 0x1b831b8400040000,
    straight 0x40e26 0x2584258100010000,
    branch 0x41201 (s 2 (d 0x1020102058a0008) (s 0 (d 0x592000400110010) (d 0x581058105920010) (d 0x5920010)) (d 0x30003058a0008)),
    straight 0x4141b 0xd84000500040000,straight 0x41619 0x1003100100010000,
    straight 0x41e28 0xe830e8400010000,straight 0x42012 0x2002200500010000,
    straight 0x42410 0x4290400010000,straight 0x42e24 0x4288500010000,
    branch 0x43002 (s 2 (d 0xc080300090008) (d 0x60806268a0008) (d 0x268b000300090008)),
    straight 0x4360a 0x1102110500010000,straight 0x43c1a 0x5238400010000,
    branch 0x44c07 (s 2 (d 0xd078300090008) (d 0x6078600090008) (d 0x278a000300090008)),
    straight 0x4520c 0x4188300010000,straight 0x4560f 0x4118400010000,straight 0x45c25 0x5048500010000,
    straight 0x45e17 0x2605260000040000,straight 0x4721e 0x41f0600010000,
    straight 0x4740b 0xe050e0400040000,
    loopAt 0x48e29 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x228b248400090008) (s 0 (d 0x2293000400110010) (s 3 (d 0x229b000100190018) (d 0x229b1b0500190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x228b000300090008)),
    loopAt 0x4a409 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6028200090008) (d 0x285000300090008))]

private def lenses89 := library 89
  [9054816,8530526,8530530,8006240,9046622,9046626,7998046,7998050,9038432,8514142,8514146,7989856,
    8542752,9325088,8538653,8538659,7752224,9583136,8534556,8534564,7485984,9832992,9570845,9570851,
    9308700,9308708,8522277,8522267,7735836,7735844,7473693,7473699,7211552,9558560,8509980,8509988,
    7461408,9292320,8505885,8505891,7719456,8501792,9071072,8546782,8546786,8022496,10103264,8530406,
    8530394,6957536,10095070,10095074,9046502,9046490,7997926,7997914,6949342,6949346,10086880,8514022,
    8514010,6941152,9021920,8497630,8497634,7973344,9595295,9595297,8808860,8808868,8284572,8284580,
    7498143,7498145,10111391,10111393,8800678,8800666,8276390,8276378,6965663,6965665,10099100,9574822,
    7477658,6953380,10090908,9566630,7469466,6945188]

private def rules89 : List Rule :=
  [straight 0x222 0x50d8300010000,straight 0x40228 0x4030300010000,straight 0x40417 0x5140500010000,
    straight 0x40629 0x41a8300010000,
    branch 0x4081c (s 2 (s 3 (d 0x151a0500110010) (d 0x1a03299700140010) (s 0 (d 0x1c268100190018) (d 0x2687299a00190018) (d 0x10000400190018))) (d 0x6298a00090008) (d 0xd270300090008)),
    straight 0x40e16 0x42c8600010000,straight 0x41a27 0x4178300010000,straight 0x4201e 0x4208500010000,
    branch 0x42814 (s 2 (d 0xc118400090008) (d 0x6008c00090008) (s 1 (d 0x14000100110010) (d 0x14190100110010) (d 0x15000500110010))),
    branch 0x42c07 (s 3 (d 0x2a880001000c0008) (d 0x72a8800090008) (d 0x2a881d00000c0008)),
    straight 0x42e02 0x40f8200010000,straight 0x4361f 0x983098400010000,
    straight 0x43804 0x2303230200040000,
    branch 0x44400 (s 2 (d 0x200400090008) (d 0x6068d00090008) (d 0x2001000300090008)),
    loopAt 0x44c23 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x2b891a8300090008) (s 0 (d 0x152b0600110010) (s 3 (d 0x2b99278100190018) (d 0x2787000400190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0xc1a8500090008)),
    straight 0x45001 0x4010200010000,straight 0x45203 0x1883188200010000,
    straight 0x45821 0x4148400010000,straight 0x4640d 0x1f811f8400040000,
    straight 0x46c26 0x4250600010000,straight 0x4702c 0x40a8200010000,
    straight 0x4741b 0xc830c8400010000,straight 0x47610 0x1d021d0500010000,
    loopAt 0x4b028 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6040200090008) (d 0x405000300090008))]

private def lenses97 := library 97
  [8538720,9570912,8522332,8522340,7473760,8505952,9067038,9067042,8018462,8018466,9587231,9587233,
    8800796,8800804,8276508,8276516,7490079,7490081,9841182,9841186,9054757,9054747,8006181,8006171,
    7219742,7219746,9574940,9574948,7477788,7477796,9566748,9566756,7469596,7469604,9824798,9824802,
    9038373,9038363,7989797,7989787,7203358,7203362,9554463,9554465,8768028,8768036,8243740,8243748,
    7457311,7457313,9026078,9026082,7977502,7977506,9587164,9587172,7490012,7490020,9554396,9554404,
    7457244,7457252,9857440,9595293,9595299,9333148,9333156,8546725,8546715,7760284,7760292,7498141,
    7498147,7236000,10115488,8542630,8542618,6969760,10111389,10111395,9324966,9324954,7752102,7752090,
    6965661,6965667,10107292,9583014,7485850,6961572,10095003,9832870,7211418,6949285,10082716,9558438,
    7461274,6936996]

private def rules97 : List Rule :=
  [straight 0x216 0x205020500050004,straight 0x40211 0x41f8700010000,straight 0x40e0c 0x4240600010000,
    straight 0x41029 0x42c0300010000,straight 0x4142c 0xd850d8200050000,
    straight 0x4160d 0x903090400040000,straight 0x41807 0x42d0400010000,
    straight 0x41a0b 0x4158500010000,straight 0x42201 0x2583000500040000,
    straight 0x42a19 0xb820b8500010000,straight 0x42c00 0x4008200010000,
    straight 0x43215 0x1303130400010000,straight 0x4340e 0x4280300010000,
    straight 0x4381f 0x51b0500010000,straight 0x43a0f 0x40e0700010000,straight 0x43e1c 0x4148000010000,
    straight 0x44624 0x41b8300010000,straight 0x44823 0x1c071c0700040001,
    straight 0x45208 0x4290300010000,
    branch 0x4580a (s 3 (d 0x70f2101000d0008) (d 0xc210700090008) (d 0x70f0002000d0008)),
    straight 0x45a25 0x41a8000010000,straight 0x47228 0x2683268200010000,
    branch 0x4782d (s 3 (s 2 (d 0xc96238000110010) (d 0xc96000600110010) (d 0xc96000300110010)) (d 0xc8e078300090008) (d 0xc8e000200090008)),
    straight 0x4a41d 0x1703170100010000,
    loopAt 0x4a61a ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x2109190400090008) (s 0 (d 0x2111000400110010) (s 3 (d 0x16000100190018) (d 0x1d230400190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x21090003000d0008)),
    loopAt 0x4c011 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6220600090008) (d 0x32203000c0008))]

private def lenses101 := library 101
  [8526496,8784544,8522399,8522401,8260256,8518304,9063008,8538718,8538722,8014432,9579104,8530524,
    8530532,7481952,9570910,9570914,9046620,9046628,7998044,7998052,7473758,7473762,9562720,8514140,
    8514148,7465568,9030240,8505950,8505954,7981664,8808992,8546847,8546849,8284704,10099232,8526374,
    8526362,6953504,10095135,10095137,8784422,8784410,8260134,8260122,6949407,6949409,10091040,8518182,
    8518170,6945312,8759840,8497695,8497697,8235552,9595360,8546780,8546788,7498208,10111456,8538598,
    8538586,6965728,10095068,10095076,9570790,9570778,7473638,7473626,6949340,6949348,10078688,8505830,
    8505818,6932960,9546208,8497628,8497636,7449056,9857438,9857442,9071013,9071003,8022437,8022427,
    7235998,7236002,10115486,10115490,9066918,9066906,8018342,8018330,6969758,6969762,10103195,9841062,
    7219610,6957477,10086811,9824678,7203226,6941093]

private def rules101 : List Rule :=
  [straight 0x20a 0x4018200010000,
    branch 0x4042e (s 2 (d 0x385090900090008) (d 0x6090900090008) (d 0x90f0003000d0008)),
    branch 0x40824 (s 2 (s 3 (s 2 (d 0xa86311b00190018) (d 0x1c0a8200190018) (d 0x3311b00190018)) (d 0x31130e0500140010) (d 0x3116000200110010)) (d 0xd260400090008) (d 0xc260000090008)),
    straight 0x40c08 0x4160200010000,straight 0x41006 0x1805000500040000,
    branch 0x41219 (s 3 (d 0xd140500090008) (d 0xc140300090008) (s 0 (d 0x14000000110010) (s 2 (d 0x52d1e00190018) (d 0x300122d190018) (d 0x1c238700190018)) (d 0x14000400110010))),
    branch 0x41400 (s 2 (d 0xc1d8500090008) (d 0x30a1d8300090008) (d 0x3030a000c0008)),
    branch 0x41616 (s 3 (d 0xd120300090008) (d 0x70d0d00090008) (d 0x12050d0800090008)),
    straight 0x41c2d 0x2986298700010000,straight 0x41e1c 0x1f04000500040000,
    branch 0x42421 (s 3 (s 2 (d 0x26120a8600110010) (d 0x2615000600110010) (d 0x2612000300110010)) (d 0x70e0500090008) (d 0x2260a000c0008)),
    straight 0x42c0b 0x50f0500010000,straight 0x43209 0x3006300100050000,
    straight 0x43426 0x50f8300010000,straight 0x4380f 0x2585258000010000,
    straight 0x44212 0x4230400010000,straight 0x44804 0x2a82000500040000,
    straight 0x46417 0x5078500010000,straight 0x4681b 0x2204000500040000,
    straight 0x46e02 0x50c8300010000,straight 0x4700e 0x42e8000010000,straight 0x47e1a 0x4178500010000,
    straight 0x48411 0x5100300010000,
    branch 0x49431 (s 2 (s 3 (d 0x1e10160200110010) (d 0x71e151e140010) (d 0x16041e1100110010)) (d 0xc330500090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x1c0e0300190018) (s 0 (d 0x31e2100210020) (d 0x7001b00250020) (d 0x782000400210020))) (d 0x15000500110010))),
    branch 0x49c32 (s 2 (d 0xa860e0a000c0008) (d 0xd0a8200090008) (d 0xa85000300090008)),
    straight 0x4a823 0x1702170500010000]

private def lenses103 := library 103
  [8788639,8788641,8264351,8264353,8780447,8780449,8256159,8256161,9321054,9321058,9058909,9058915,
    8010333,8010339,7748190,7748194,9316957,9316963,7744093,7744099,9300573,9300579,7727709,7727715,
    9296478,9296482,9034333,9034339,7985757,7985763,7723614,7723618,9075167,9075169,8813022,8813026,
    8288734,8288738,8026591,8026593,9333213,9333219,7760349,7760355,9853406,9853410,9066981,9066971,
    8018405,8018395,7231966,7231970,10107357,10107363,9320934,9320922,7748070,7748058,6961629,6961635,
    10365407,10365409,9841125,9841115,8792551,8792537,8268263,8268249,7219685,7219675,6695391,6695393,
    10361310,9050599,8002009,6691298,10353118,9042407,7993817,6683106,9824741,9824731,7203301,7203291,
    10082781,10082787,9296358,9296346,7723494,7723482,6937053,6937059,9812446,9812450,9026021,9026011,
    7977445,7977435,7191006,7191010,9284061,9284067,7711197,7711203]

private def rules103 : List Rule :=
  [branch 0x4042b (s 2 (d 0x180a0000180d0008) (d 0xc300000090008) (d 0xd300400090008)),
    straight 0x4060e 0x4138600010000,
    branch 0x40c0d (s 2 (d 0x1a8f210300090008) (s 0 (d 0x14330700110010) (d 0xe330200110010) (d 0x14000000110010)) (d 0x1a89210600090008)),
    straight 0x41030 0x5330100010000,straight 0x41426 0xb030b0400010000,
    straight 0x41818 0x2883288100010000,
    branch 0x41c03 (s 2 (d 0xd160600090008) (d 0x6260b00090008) (d 0x260e160200090008)),
    branch 0x41e11 (s 3 (s 2 (d 0x1c17160600110010) (d 0x260b000600140010) (d 0x14160200110010)) (d 0x71c0e00090008) (d 0xc260400090008)),
    branch 0x42013 (s 2 (d 0x78c1a03000c0008) (d 0x6078c00090008) (d 0x1a060788000c0008)),
    straight 0x4220f 0x51b8700010000,straight 0x42610 0x50d0500010000,straight 0x42c25 0x5250700010000,
    straight 0x4300c 0x4190600010000,straight 0x43c33 0x1685168200050000,
    straight 0x44427 0x1306130300010000,straight 0x44a16 0x2103210400010000,
    straight 0x45a1f 0x4058200010000,straight 0x45c2f 0x4008300010000,
    branch 0x45e2e (s 3 (d 0x1240200090008) (d 0xc240400090008) (d 0x2010a000c0008)),
    straight 0x46008 0x41d8000010000,straight 0x4661e 0x4170700010000,
    straight 0x47802 0x2905290200010000,straight 0x48022 0x4238000010000,
    branch 0x4820a (s 2 (d 0xc2f8100090008) (d 0x60f0b00090008) (d 0xf0a000300090008)),
    straight 0x4902d 0xa830a8400010000,
    branch 0x4b406 (s 2 (d 0x32880000000c0008) (d 0xc238200090008) (d 0x23863288000d0008))]

private def lenses107 := library 107
  [8804960,8542815,8542817,8280672,9325151,9325153,8800861,8800867,8276573,8276579,7752287,7752289,
    9583199,9583201,8796764,8796772,8272476,8272484,7486047,7486049,9837152,9575005,9575011,9312860,
    9312868,8526437,8526427,7739996,7740004,7477853,7477859,7215712,9833055,9833057,8784485,8784475,
    8260197,8260187,7211615,7211617,9828960,9566813,9566819,9304668,9304676,8518245,8518235,7731804,
    7731812,7469661,7469667,7207520,9558623,9558625,8772188,8772196,8247900,8247908,7461471,7461473,
    9292383,9292385,8768093,8768099,8243805,8243811,7719519,7719521,8764000,8501855,8501857,8239712,
    9329181,9329187,7756317,7756323,9845277,9845283,9320997,9320987,7748133,7748123,7223837,7223843,
    9820701,9820707,9296421,9296411,7723557,7723547,7199261,7199267,9288221,9288227,7715357,7715363,
    9337312,8550877,8550883,7764448,10369504,8534503,8534489,6699488,10357213,9308647,7735769,6687203]

private def rules107 : List Rule :=
  [branch 0x4021f (s 2 (s 3 (s 2 (s 3 (d 0x23990e8300210020) (d 0x730a500210020) (d 0x2399000200210020)) (d 0x10160400190018) (d 0x1d160200190018)) (d 0x30910b8700110010) (d 0x3091000200110010)) (d 0x6308d00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4309d00190018) (d 0x309d000230990018) (s 0 (d 0x330a500210020) (d 0x1b0e0200240020) (d 0xe07002500240020))) (d 0x15000500110010))),
    straight 0x40428 0x5268500010000,
    branch 0x40819 (s 2 (s 3 (d 0x1109210400110010) (s 1 (d 0x1c000500190018) (d 0xf2587001d0018) (d 0x1c000100190018)) (d 0x517210300110010)) (d 0x6050d00090008) (d 0xc110500090008)),
    branch 0x40a09 (s 2 (s 3 (d 0x2584131600110010) (d 0x14258200110010) (d 0x220a000200140010)) (d 0x6130800090008) (d 0x3130e000c0008)),
    straight 0x40e30 0x606060300010000,
    branch 0x41010 (s 3 (s 2 (d 0x14058200110010) (d 0x1f08000600110010) (d 0x3261400140010)) (d 0x7260d00090008) (s 0 (d 0x14000000110010) (d 0x14120100110010) (d 0x14000400110010))),
    straight 0x41205 0x5170300010000,straight 0x4161d 0x40c8300010000,
    branch 0x41a1e (s 3 (s 2 (d 0x140a8500110010) (d 0x90f000600140010) (d 0x31b9000150010)) (d 0xd090300090008) (d 0x20904000c0008)),
    straight 0x42008 0x2a852a8000010000,
    branch 0x42835 (s 3 (d 0x2b8b000400090008) (d 0x2b8b0c0500090008) (d 0xc0c0300090008)),
    straight 0x43204 0x5150500010000,
    branch 0x43a0b (s 2 (s 3 (d 0x1484000d07960010) (d 0x1d09000700110010) (d 0x797148300110010)) (d 0x61d02078e0008) (d 0xc1d0500090008)),
    straight 0x43e01 0x3285000500040000,
    branch 0x45002 (s 2 (s 3 (d 0x2515118700140010) (d 0x14118300110010) (d 0x2511000200140010)) (d 0x6250d00090008) (s 1 (d 0x14000100110010) (d 0xb060500140010) (d 0x15000500110010))),
    straight 0x4522b 0x5010300010000,straight 0x46a14 0x5290200010000,straight 0x47607 0x4070300010000,
    branch 0x4780c (s 3 (s 2 (d 0x2381009700950010) (d 0x15238400110010) (s 1 (d 0x1c000100190018) (s 3 (d 0x24168600210020) (d 0x3099000200a50020) (d 0xa7168000250020)) (d 0x9f000500190018))) (d 0x7008d00090008) (d 0x8f000200090008)),
    loopAt 0x47a27 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0xc200500090008) (s 0 (d 0x497000400110010) (s 3 (d 0x1d1f0000190018) (d 0x161f0600190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x48f0003000d0008)),
    straight 0x48029 0x5108500010000,
    branch 0x4882e (s 3 (s 2 (s 3 (s 2 (d 0x23810fa500250020) (d 0x60fa500210020) (d 0x3308900240020)) (d 0x7008d00110018) (d 0x1c308700190018)) (d 0xf95000600140010) (d 0x820f9500110010)) (d 0xc168500090008) (d 0xc168300090008)),
    straight 0x48a26 0x3387338200010000,straight 0x4941b 0x41d8400010000,
    branch 0x49a0d (s 3 (s 2 (s 3 (d 0x2300181e001c0018) (d 0x2305001400190018) (s 0 (d 0x240b0100210020) (s 2 (d 0x224000500290028) (d 0x32180003182e0028) (d 0x18010024182e0028)) (d 0x25000400210020))) (d 0x20c000600110010) (d 0x15320600110010)) (d 0x7020700090008) (d 0x2180e000c0008)),
    straight 0x4a021 0x5030300010000,
    branch 0x4be2f (s 2 (s 3 (d 0x1a15090700140010) (d 0x14090300110010) (d 0x1a15000200140010)) (d 0x61a0d00090008) (d 0x31a08000c0008)),
    loopAt 0x4d41f ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (s 0 (d 0x3111240700110010) (d 0x15240300110010) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0x14018400110010) (d 0x15000500110010)))]

private def lenses109 := library 109
  [8534688,9054879,9054881,8792734,8792738,8268446,8268450,8006303,8006305,9050782,9050786,8002206,
    8002210,9308832,8522397,8522403,7735968,9042590,9042594,7994014,7994018,9038495,9038497,8776350,
    8776354,8252062,8252066,7989919,7989921,8510112,9333280,8546845,8546851,7760416,9591326,9591330,
    9067036,9067044,8018460,8018468,7494174,7494178,9849374,9849378,9062949,9062939,8014373,8014363,
    7227934,7227938,10107424,8534566,8534554,6961696,9841180,9841188,9579045,9579035,7481893,7481883,
    7219740,7219748,10095133,10095139,9308710,9308698,7735846,7735834,6949405,6949411,9824796,9824804,
    9562661,9562651,7465509,7465499,7203356,7203364,10082848,8509990,8509978,6937120,9816606,9816610,
    9030181,9030171,7981605,7981595,7195166,7195170,9550366,9550370,9026076,9026084,7977500,7977508,
    7453214,7453218,9284128,8497693,8497699,7711264,10119583,10119585,8808870,8808858,8284582,8284570,
    6973855,6973857]

private def rules109 : List Rule :=
  [branch 0x221 (s 2 (s 3 (d 0x34013401010d000d) (d 0x8340700110010) (d 0x20002010d000d)) (d 0x6080900090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4081900190018) (s 2 (d 0x119000600210020) (d 0x24000000210020) (d 0x2086001b00210020)) (d 0x1c0f8000190018)) (d 0x15000500110010))),
    straight 0x40427 0x4220600010000,straight 0x40a2c 0x5240100010000,
    branch 0x41226 (s 2 (d 0xd170300090008) (d 0x62c8900090008) (d 0x32c8e000c0008)),
    straight 0x41814 0x2b032b0400010000,
    branch 0x41a16 (s 2 (s 3 (d 0x15228000110010) (d 0x14228400110010) (d 0x2a97000200140010)) (d 0x62a8f00090008) (d 0xc100200090008)),
    branch 0x41c1c (s 3 (d 0x198f310400090008) (d 0x198f310300090008) (d 0x198f000200090008)),
    straight 0x42628 0x505050200040000,straight 0x4280c 0x41d8200010000,
    straight 0x4321e 0x403040400050000,
    branch 0x4380e (s 2 (d 0xf8f000500090008) (d 0xc208500090008) (d 0xf8f000300090008)),
    straight 0x43c19 0x50b8500010000,
    branch 0x44200 (s 2 (d 0xc098500090008) (d 0x6098200090008) (d 0x981000300090008)),
    branch 0x44636 (s 2 (d 0x2001108f00090008) (d 0xc200500090008) (d 0x108e000300090008)),
    straight 0x44c09 0x3104310100010000,straight 0x45631 0x2f032f0100010000,
    straight 0x45805 0x1387138200010000,straight 0x45a2e 0x3680368000040000,
    straight 0x45c2d 0x3503350300040001,straight 0x4622b 0x51e8200010000,
    straight 0x4682a 0x5118300010000,
    branch 0x46c23 (s 2 (d 0xd1d8200090008) (s 0 (d 0x1f97000400110010) (d 0x14118500110010) (d 0x14000000110010)) (d 0x1f8f000300090008)),
    branch 0x47a17 (s 3 (s 2 (s 3 (d 0x4228000190018) (d 0x1c228400190018) (d 0x2039d00190018)) (d 0x397000600110010) (d 0x1002039500110010)) (d 0x7038d00090008) (d 0xc2a8500090008)),
    straight 0x48634 0x2983298400010000,
    branch 0x48a13 (s 3 (d 0x370437040c0a0008) (d 0x700070c0a0008) (d 0xd370200090008)),
    branch 0x48c02 (s 2 (d 0xc300500090008) (d 0x61a8e00090008) (d 0x1a8f000300090008)),
    straight 0x4ac30 0x4060200010000,
    branch 0x4ae0d (s 2 (d 0xd120700090008) (d 0x6258900090008) (d 0xc120300090008))]

private def lenses113 := library 113
  [9058976,8534686,8534690,8010400,9317024,8530589,8530595,7744160,9308830,9308834,9046685,9046691,
    7998109,7998115,7735966,7735970,9300640,8514205,8514211,7727776,9034400,8510110,8510114,7985824,
    9587296,8538716,8538724,7490144,9570908,9570916,7473756,7473764,9554528,8505948,8505956,7457376,
    8550944,9333278,9333282,9071133,9071139,8022557,8022563,7760414,7760418,10107422,10107426,9058854,
    9058842,8010278,8010266,6961694,6961698,10103325,10103331,9316902,9316890,7744038,7744026,6957597,
    6957603,10357280,8522279,8522265,6687264,10086941,10086947,9300518,9300506,7727654,7727642,6941213,
    6941219,10082846,10082850,9034278,9034266,7985702,7985690,6937118,6937122,9284126,9284130,9021981,
    9021987,7973405,7973411,7711262,7711266,8493600,9857436,9857444,9595301,9595291,7498149,7498139,
    7235996,7236004,10115484,10115492,9591206,9591194,7494054,7494042,6969756,6969764,10111387,9849254,
    7227802,6965669,10078619,9816486,7195034,6932901]

private def rules113 : List Rule :=
  [straight 0x20f 0x1f851f8500050004,straight 0x4021a 0x40f0300010000,
    straight 0x40a37 0x904000500040000,straight 0x40e11 0x42a8500010000,
    straight 0x4120c 0x4308600010000,straight 0x4162d 0x50c0500010000,straight 0x41809 0x5370200010000,
    branch 0x41a0d (s 2 (d 0xb0400090008) (d 0x60b0200090008) (d 0xb01000300090008)),
    straight 0x41e00 0x4128200010000,
    loopAt 0x4202e ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x2c8c298400090008) (s 0 (d 0x2c94000400110010) (s 3 (d 0x1c158100190018) (d 0x2c9c158500190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x2c8c000300090008)),
    straight 0x42207 0x1e04000500040000,straight 0x42432 0x2a002a0200040000,
    straight 0x43227 0x42f8200010000,straight 0x43401 0xd070d0200010000,
    straight 0x43614 0x5270300010000,
    branch 0x43a2f (s 3 (s 2 (d 0x14098500110010) (d 0x3315000600110010) (d 0x3317000300110010)) (d 0x330f180700090008) (d 0x330f000200090008)),
    straight 0x44034 0x1903000500040000,straight 0x44a29 0x802080500010000,
    straight 0x45225 0x40b0400010000,straight 0x45a0b 0x40a0400010000,
    branch 0x45c10 (s 2 (d 0x280a040200090008) (d 0x6280d00090008) (d 0x280a000300090008)),
    straight 0x45e1d 0x5360700010000,straight 0x46412 0x41e8400010000,straight 0x47405 0x4068200010000,
    straight 0x4782c 0x4178300010000,
    branch 0x47a20 (s 3 (d 0x1c093384000c0008) (d 0x71c0900090008) (d 0x33831c0d000d0008)),
    branch 0x48a35 (s 2 (d 0x2c0a1a8400090008) (d 0xd1a8200090008) (d 0x2c0a000300090008)),
    straight 0x49419 0x4348600010000,
    branch 0x4ba1b (s 2 (d 0x1d08368600090008) (d 0x61d0d00090008) (d 0x31d0c000c0008)),
    loopAt 0x4e01a ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6100200090008) (d 0x31005000c0008))]

private def lenses127 := library 127
  [8792799,8792801,8268511,8268513,9050847,9050849,8788702,8788706,8264414,8264418,8002271,8002273,
    9042655,9042657,8780510,8780514,8256222,8256226,7994079,7994081,8776415,8776417,8252127,8252129,
    8805023,8805025,8280735,8280737,9321117,9321123,7748253,7748259,9837215,9837217,8788645,8788635,
    8264357,8264347,7215775,7215777,9829023,9829025,8780453,8780443,8256165,8256155,7207583,7207585,
    9296541,9296547,7723677,7723683,8764063,8764065,8239775,8239777,9333343,9333345,8809053,8809059,
    8284765,8284771,7760479,7760481,10107487,10107489,8796774,8796762,8272486,8272474,6961759,6961761,
    10099293,10099299,9312870,9312858,7740006,7739994,6953565,6953571,10091101,10091107,9304678,
    9304666,7731814,7731802,6945373,6945379,10082911,10082913,8772198,8772186,8247910,8247898,6937183,
    6937185,9284191,9284193,8759901,8759907,8235613,8235619,7711327,7711329,9861598,9861602,9075173,
    9075163,8026597,8026587,7240158,7240162,10377694,10377698,9066983,9066969,8018407,8018393,6707678,
    6707682,10365403,9841127,7219673,6695397,10349019,9824743,7203289,6679013]

private def rules127 : List Rule :=
  [branch 0x40436 (s 2 (s 3 (d 0x14110500110010) (d 0x73e9200150010) (d 0x8110300110010)) (d 0xc3e0200090008) (s 1 (d 0x14000100110010) (s 3 (d 0x43e9800190018) (d 0x1d098600190018) (s 0 (d 0x33ea000210020) (d 0x3023ea000210020) (s 2 (d 0x2c000600290028) (d 0x2e01002d002c0028) (d 0x3eaf000000290028)))) (d 0x15000500110010))),
    branch 0x40619 (s 3 (s 2 (s 3 (d 0x1d0e0200190018) (d 0xd9f0007001d0018) (d 0x20d9d00190018)) (d 0xd97000600110010) (d 0x14320100110010)) (d 0xd8f330500090008) (d 0x3300000200090008)),
    straight 0x4103a 0x2105000500040000,straight 0x41424 0x2603260200010000,
    straight 0x41a2e 0x4280200010000,
    branch 0x42614 (s 2 (d 0xc168500090008) (d 0x6168200090008) (d 0xe8f000300090008)),
    branch 0x42813 (s 3 (s 2 (d 0xf171c8500110010) (d 0xf17000600110010) (d 0x141c8300110010)) (s 1 (d 0xf000500110010) (d 0xf161d8000110010) (d 0x15000100110010)) (d 0xc1b8400090008)),
    straight 0x43203 0x5150500010000,
    loopAt 0x4363f ⟨⟨6140,-239,2300⟩,⟨2311,860,-6080⟩,⟨-80,6500,889⟩⟩ 6561 ⟨74,14,15⟩ ⟨0,-1,1⟩ (s 2 (s 3 (s 2 (d 0x1c158300190018) (d 0x10158500190018) (d 0x33d9c00190018)) (s 1 (d 0x1c000500190018) (s 2 (d 0x3a1d000000210020) (s 0 (d 0x2c000700290028) (d 0x2c080400290028) (s 3 (d 0x3db3000200310030) (d 0x35000400310030) (d 0x35240700310030))) (d 0x24048000210020)) (d 0x1c000100190018)) (d 0x14398700110010)) (d 0xc3a0200090008) (s 1 (d 0x14000100110010) (s 3 (d 0x43d9c00190018) (d 0x3d9c0507001c0018) (s 0 (d 0x242d0300210020) (d 0x7079200210020) (s 2 (d 0x2c000600290028) (s 1 (d 0x13db400310030) (d 0x3db3098100310030) (s 0 (s 1 (j 0 ⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩) (d 0x45000100410040) (d 0x443c8200410040)) (d 0x3c030400390038) (d 0x3c000700390038))) (d 0x22023dac00290028)))) (d 0x15000500110010))),
    straight 0x43837 0x982098500010000,
    branch 0x43a26 (s 3 (d 0xc0e0200090008) (s 1 (d 0x15188600110010) (d 0x1883000f32170010) (d 0x15000100110010)) (d 0x320b0002000d0008)),
    straight 0x43c31 0x50b0500010000,straight 0x4442a 0x1107110500010000,
    straight 0x4463c 0x5340500010000,straight 0x4480a 0x2182218300010000,
    straight 0x44c1d 0x4278200010000,straight 0x44e10 0x4270200010000,
    straight 0x4502f 0x3586358300010000,straight 0x45422 0x50c8300010000,
    branch 0x45c0d (s 2 (s 3 (d 0x3192198000110010) (d 0x15198400110010) (d 0xd0e000200140010)) (d 0xc0d0300090008) (d 0xd05000300090008)),
    branch 0x45e28 (s 2 (d 0xc138400090008) (d 0x63c8c00090008) (d 0xd138200090008)),
    straight 0x4621e 0x4058200010000,straight 0x46e1c 0x40c0400010000,straight 0x4703d 0x4120200010000,
    branch 0x4723b (s 3 (s 2 (s 3 (s 2 (d 0x24158300210020) (d 0x25158500210020) (d 0x303a700240020)) (s 1 (d 0x24000500210020) (s 2 (d 0x3ad00290028) (s 0 (d 0x703b000310030) (d 0x34080400310030) (s 3 (d 0x3c000200390038) (d 0x3bf000400390038) (d 0x2407003d003c0038))) (d 0x3af048000290028)) (d 0x24000100210020)) (d 0x1c398700190018)) (d 0x143a0200110010) (s 1 (d 0x1c000100190018) (d 0x1d078200190018) (d 0x11000500190018))) (d 0x7038d00090008) (d 0xc3d8600090008)),
    straight 0x47e1b 0x43f8600010000,straight 0x48438 0x1604000500040000,
    straight 0x48623 0x4240400010000,
    branch 0x48839 (s 2 (d 0xc210500090008) (s 0 (d 0x793000400110010) (s 3 (d 0x16000100190018) (s 1 (d 0x7a3000600210020) (d 0x1e000200210020) (s 2 (d 0x2c390600290028) (d 0x2c000500290028) (s 0 (d 0x7b33c8100310030) (s 3 (d 0x7bb000100390038) (s 1 (d 0x45000600410040) (d 0x44000200410040) (d 0x7c3178400410040)) (d 0x3c400000390038)) (s 1 (d 0x605a700390038) (d 0x3c030300390038) (d 0x3d000200390038))))) (d 0x79b058100190018)) (d 0x14000000110010)) (d 0x78b000300090008)),
    straight 0x48a08 0x4310500010000,straight 0x49202 0x4380600010000,
    straight 0x4de27 0x2203220200010000]

private def lenses131 := library 131
  [8796896,8534751,8534753,8272608,9312992,8526557,8526563,7740128,9308895,9308897,8784605,8784611,
    8260317,8260323,7736031,7736033,9304800,8518365,8518371,7731936,8772320,8510175,8510177,8248032,
    8813152,8551007,8551009,8288864,9853536,9591389,9591395,9329244,9329252,8542821,8542811,7756380,
    7756388,7494237,7494243,7232096,9849437,9849443,9325157,9325147,7752293,7752283,7227997,7228003,
    9845340,9845348,9583205,9583195,7486053,7486043,7223900,7223908,10361440,8526439,8526425,6691424,
    10357343,10357345,9833061,9833051,8784487,8784473,8260199,8260185,7211621,7211611,6687327,6687329,
    10353248,8518247,8518233,6683232,9820764,9820772,9558629,9558619,7461477,7461467,7199324,7199332,
    9816669,9816675,9292389,9292379,7719525,7719515,7195229,7195235,9812576,9550429,9550435,9288284,
    9288292,8501861,8501851,7715420,7715428,7453277,7453283,7191136,8755808,8493663,8493665,8231520,
    9337373,9337379,7764509,7764515,10369565,10369571,9320999,9320985,7748135,7748121,6699549,6699555,
    10344989,10344995,9296423,9296409,7723559,7723545,6674973,6674979,9280029,9280035,7707165,7707171]

private def rules131 : List Rule :=
  [straight 0x4021c 0x4230200010000,straight 0x4060b 0x4068200010000,
    straight 0x4081e 0x3385000500040000,
    branch 0x40a39 (s 3 (d 0xf0f0f8700090008) (d 0x70f0d00090008) (d 0xf0f000200090008)),
    straight 0x40c0f 0x4388300010000,straight 0x40e09 0x4220200010000,
    branch 0x41207 (s 3 (d 0xc0a0400090008) (d 0x7250f00090008) (d 0x250a000200090008)),
    straight 0x41603 0x985000500040000,straight 0x41c0e 0x4340400010000,
    straight 0x41e06 0x5370700010000,straight 0x42017 0x2882288500010000,
    branch 0x42838 (s 3 (d 0x1198700090008) (d 0xc198300090008) (s 0 (d 0x14000000110010) (s 2 (d 0x5001200190018) (d 0x1c0d0100190018) (s 1 (d 0x2352100210020) (d 0x3605352100210020) (s 3 (d 0x2d000700290028) (d 0x352b190400290028) (d 0x19a4000100290028)))) (d 0x14000400110010))),
    straight 0x42e10 0x2d022d0000010000,straight 0x43429 0x5108700010000,
    branch 0x43801 (s 3 (d 0xc020200090008) (d 0x7020700090008) (d 0x204000200090008)),
    straight 0x43a3b 0x4248500010000,straight 0x43c04 0x42d8000010000,straight 0x4480c 0x5008300010000,
    straight 0x4502c 0x5010300010000,straight 0x4603d 0x2c002c0200040000,
    straight 0x46823 0x4005400000040000,
    loopAt 0x47014 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x240e2c0200090008) (s 0 (d 0x152a8100110010) (s 3 (d 0x16000100190018) (d 0x16218000190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x240e000300090008)),
    straight 0x47421 0x2685268200010000,straight 0x48816 0x43f0600010000,
    straight 0x48c30 0x2900000500040000,straight 0x4901d 0x4360400010000,
    straight 0x49405 0x2a84000500040000,straight 0x4ae28 0x483048400010000,
    straight 0x4b41a 0x5270100010000,straight 0x4c034 0x4380200010000,
    straight 0x4c43a 0x3202320000010000,straight 0x4da3f 0x5398700010000,
    straight 0x4ee24 0x5088500010000,
    loopAt 0x5041c ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6200200090008) (d 0x20050003000d0008))]

private def lenses137 := library 137
  [8538848,9571040,8522460,8522468,7473888,8506080,8809120,8546975,8546977,8284832,10099360,8526502,
    8526490,6953632,10095263,10095265,8784550,8784538,8260262,8260250,6949535,6949537,10091168,8518310,
    8518298,6945440,8759968,8497823,8497825,8235680,9595486,9595490,9071196,9071204,8022620,8022628,
    7498334,7498338,10111582,10111586,9063014,9063002,8014438,8014426,6965854,6965858,10103388,
    10103396,9579110,9579098,7481958,7481946,6957660,6957668,10087004,10087012,9562726,9562714,7465574,
    7465562,6941276,6941284,10078814,10078818,9030246,9030234,7981670,7981658,6933086,6933090,9546334,
    9546338,9022044,9022052,7973468,7973476,7449182,7449186,9341472,8555037,8555043,7768608,10119711,
    10119713,8808998,8808986,8284710,8284698,6973983,6973985,10631712,8534552,8534568,6437408,10099238,
    10099226,6953510,6953498,10619421,9308712,7735832,6425123,10091046,10091034,6945318,6945306,
    10070559,10070561,8759846,8759834,8235558,8235546,6924831,6924833,10119644,10119652,9595366,
    9595354,7498214,7498202,6973916,6973924,10111462,10111450,6965734,6965722,10078694,10078682,
    6932966,6932954,10070492,10070500,9546214,9546202,7449062,7449050,6924764,6924772]

private def rules137 : List Rule :=
  [straight 0x225 0x184018400050004,
    branch 0x40233 (s 2 (d 0x503290c00090008) (d 0x6050600090008) (d 0x32908000c0008)),
    branch 0x4082a (s 2 (d 0x16063b8c000c0008) (d 0x63b8b00090008) (d 0x33b8c000c0008)),
    straight 0x40c0a 0xa04000500040000,
    branch 0x40e13 (s 2 (d 0x180f000500090008) (d 0x180f110200090008) (d 0x180f000300090008)),
    straight 0x41031 0x5260500010000,straight 0x41406 0x50c0300010000,
    branch 0x41611 (s 2 (s 3 (d 0x14078500110010) (d 0x783000800140010) (d 0x2313000200140010)) (d 0x6230900090008) (d 0xc420100090008)),
    straight 0x41823 0x3905000500040000,straight 0x41c19 0x5188700010000,
    straight 0x4202f 0x4338500010000,straight 0x4220b 0x4268000010000,straight 0x42607 0x5108300010000,
    straight 0x42c24 0x5200100010000,
    branch 0x4343e (s 2 (d 0xc098300090008) (d 0x63a8d00090008) (d 0xc098500090008)),
    straight 0x43829 0x503050400050000,straight 0x4443a 0x3c82000500040000,
    straight 0x4460c 0x4388400010000,straight 0x44816 0x4128600010000,straight 0x44a00 0x4030400010000,
    loopAt 0x44e38 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0xc3f0000090008) (s 0 (d 0xe000400110010) (s 3 (d 0x16000100190018) (d 0x199e1f0700190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x198e3f0600090008)),
    branch 0x4521c (s 2 (d 0xb8b000500090008) (d 0xb8b3d8300090008) (d 0xb8b000300090008)),
    straight 0x45404 0x4002400300040000,straight 0x4562b 0x2e862e8300010000,
    straight 0x45817 0x4040200010000,straight 0x47027 0x2104000500040000,
    straight 0x4723c 0x3683368100010000,straight 0x4961a 0x43f8700010000,
    straight 0x49a39 0x3484348500010000,straight 0x49e22 0x3987398200010000,
    straight 0x4ac01 0x2d85000500040000,straight 0x4b008 0x41b0200010000,
    straight 0x4b410 0x4378500010000,
    branch 0x4e00e (s 2 (d 0x208900090008) (d 0x6208900090008) (d 0xc2b8300090008)),
    straight 0x4e42c 0x5078500010000,
    loopAt 0x51033 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (s 0 (d 0x14040500110010) (d 0x2890040100110010) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0x140d8600110010) (d 0x15000500110010)))]

private def lenses139 := library 139
  [8800991,8800993,8276703,8276705,9321184,8534749,8534755,7748320,9575135,9575137,8788700,8788708,
    8264412,8264420,7477983,7477985,9308893,9308899,7736029,7736035,9566943,9566945,8780508,8780516,
    8256220,8256228,7469791,7469793,9296608,8510173,8510179,7723744,8768223,8768225,8243935,8243937,
    9337440,8551005,8551011,7764576,10369632,8534631,8534617,6699616,10357341,10357347,9308775,9308761,
    7735911,7735897,6687325,6687331,10345056,8510055,8510041,6675040,9280096,8493661,8493667,7707232,
    9861663,9861665,8813093,8813083,8288805,8288795,7240223,7240225,10377759,10377761,9853477,9853467,
    8804903,8804889,8280615,8280601,7232037,7232027,6707743,6707745,10361381,10361371,9837095,9837081,
    7215655,7215641,6691365,6691355,10353189,10353179,9828903,9828889,7207463,7207449,6683173,6683163,
    10336799,10336801,9812517,9812507,8763943,8763929,8239655,8239641,7191077,7191067,6666783,6666785,
    9804319,9804321,8755749,8755739,8231461,8231451,7182879,7182881,9861596,9861604,9599461,9599451,
    7502309,7502299,7240156,7240164,10377692,10377700,9591271,9591257,7494119,7494105,6707676,6707684,
    10373595,9849319,7227865,6703589,10340827,9816551,7195097,6670821]

private def rules139 : List Rule :=
  [branch 0x40232 (s 2 (d 0x1182098e000c0008) (d 0x6098800090008) (d 0x1185098800090008)),
    straight 0x4062c 0x51b8400010000,straight 0x40814 0x4378500010000,straight 0x40a23 0x5228500010000,
    straight 0x40e1c 0x42f0200010000,straight 0x4120e 0x43d8600010000,
    branch 0x41431 (s 2 (d 0xc128300090008) (d 0xd128700090008) (d 0x410f000300090008)),
    straight 0x41e39 0x2e02000500040000,straight 0x4221f 0x4605000500040000,
    branch 0x42641 (s 2 (d 0xc1f0300090008) (d 0x6110900090008) (d 0x110b0003000d0008)),
    branch 0x43025 (s 3 (d 0x21091b8400090008) (d 0x7210c00090008) (d 0xc1b8200090008)),
    branch 0x43219 (s 2 (d 0xc8200090008) (d 0x6100900090008) (d 0xc85000300090008)),
    straight 0x44a18 0x42c8500010000,straight 0x44e1d 0x5278200010000,straight 0x45016 0x5048500010000,
    straight 0x4523c 0x41d8500010000,straight 0x4542b 0x3482348500010000,
    straight 0x4562a 0x3500350000040001,straight 0x45803 0x1885188400040000,
    branch 0x45c3d (s 2 (d 0xd400300090008) (s 0 (d 0x14128500110010) (d 0xe128000110010) (d 0x14000000110010)) (d 0x1c0a000300090008)),
    straight 0x4620a 0x4450500010000,
    branch 0x46401 (s 3 (d 0xc0b0300090008) (d 0x70f8900090008) (d 0xb04000200090008)),
    straight 0x4720f 0x2586258300010000,straight 0x47829 0x4198200010000,
    straight 0x47a2e 0x1e041e0500010000,straight 0x47c42 0x4058200010000,
    straight 0x48213 0x784000500040000,straight 0x4843e 0x607060500050000,
    loopAt 0x4d005 ⟨⟨18170,385,-7558⟩,⟨7567,-1210,18130⟩,⟨-110,-19642,-1265⟩⟩ 19683 ⟨-142,-28,27⟩ ⟨0,-1,-1⟩ (s 2 (d 0xc278200090008) (d 0xd278600090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4369800190018) (s 2 (d 0x24120700210020) (d 0x24000000210020) (s 0 (d 0x2c000700290028) (d 0x336a800290028) (s 3 (d 0x35000200310030) (d 0x34340400310030) (s 1 (d 0x3c000500390038) (s 2 (d 0x45000000410040) (s 0 (d 0x4c390000490048) (j 0 ⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩) (d 0x20a6390436c80048)) (d 0x636c000410040)) (d 0x3c000100390038))))) (s 0 (d 0x336a000210020) (d 0x736a000250020) (s 2 (d 0x2c000600290028) (d 0x111481002d0028) (d 0x1e94000000290028)))) (d 0x15000500110010))),
    straight 0x4d811 0x3c863c8300010000,
    loopAt 0x4dc27 ⟨⟨-1210,385,-19642⟩,⟨7567,18170,-110⟩,⟨18130,-7558,-1265⟩⟩ 19683 ⟨-28,-142,27⟩ ⟨-1,0,-1⟩ (s 2 (d 0x12040000000c0008) (s 0 (d 0x1e91208100110010) (s 3 (d 0x16000100190018) (s 1 (d 0x25260400210020) (d 0x1e000200210020) (s 2 (d 0x2d000300290028) (d 0x2c000500290028) (s 0 (d 0x35390300310030) (d 0x390720a500310030) (s 1 (d 0x36258600390038) (s 3 (d 0x44000700410040) (s 0 (d 0x4c000000490048) (d 0x46000700490048) (j 0 ⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩)) (d 0x45338100410040)) (d 0x3d000200390038))))) (d 0x16340700190018)) (d 0x14000000110010)) (d 0x1e890003000d0008)),
    straight 0x4de07 0x2607260200010000,straight 0x4ea28 0x5108500010000,
    loopAt 0x4ee04 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0xc2e0200090008) (s 0 (d 0x2f90000400110010) (s 3 (d 0x1c2a8700190018) (d 0x2f982a8100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x32f88000c0008)),
    straight 0x4fa09 0x43e8300010000,
    loopAt 0x51432 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x608850a090008) (d 0x308820a0e0008))]

private def lenses149 := library 149
  [8792864,8530719,8530721,8268576,9050912,8526622,8526626,8002336,9046815,9046817,8784670,8784674,
    8260382,8260386,7998239,7998241,9042720,8518430,8518434,7994144,8776480,8514335,8514337,8252192,
    8551072,9333406,9333410,9071261,9071267,8022685,8022691,7760542,7760546,10107550,10107554,9058982,
    9058970,8010406,8010394,6961822,6961826,10103453,10103459,9317030,9317018,7744166,7744154,6957725,
    6957731,10357408,8522407,8522393,6687392,10087069,10087075,9300646,9300634,7727782,7727770,6941341,
    6941347,10082974,10082978,9034406,9034394,7985830,7985818,6937246,6937250,9284254,9284258,9022109,
    9022115,7973533,7973539,7711390,7711394,8493728,9079392,8555102,8555106,8030816,9595484,9595492,
    7498332,7498340,10111580,10111588,9587302,9587290,7490150,7490138,6965852,6965860,10627680,8530520,
    8530536,6433376,10619486,10619490,9046616,9046632,7998040,7998056,6425182,6425186,10611296,8514136,
    8514152,6416992,10078812,10078820,9554534,9554522,7457382,7457370,6933084,6933092,9546332,9546340,
    7449180,7449188,9013856,8489566,8489570,7965280,10123808,8550950,8550938,6978080,10381856,8546855,
    8546841,6711840,10357286,10357274,10095143,10095129,6949415,6949401,6687270,6687258,10332704,
    8497703,8497689,6662688,10066464,8493606,8493594,6920736]

private def rules149 : List Rule :=
  [straight 0x22c 0x41a0200010000,
    branch 0x4040c (s 2 (d 0xc05000500090008) (s 0 (d 0xe000400110010) (d 0x14420100110010) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0x14070000110010) (d 0x15000500110010))),
    straight 0x40846 0x4330300010000,straight 0x40a2f 0x2a82000500040000,
    branch 0x40c4a (s 3 (d 0xd430200090008) (d 0x70b0800090008) (d 0x43040b0800090008)),
    straight 0x4121f 0x4148200010000,straight 0x41802 0x5098300010000,
    branch 0x42636 (s 3 (d 0xc100600090008) (d 0xc100200090008) (d 0x390d000200090008)),
    straight 0x42821 0x1683168200010000,straight 0x42a44 0xf02000500040000,
    straight 0x43043 0x2481000500040000,straight 0x43433 0x4460600010000,
    straight 0x43e09 0x4230400010000,straight 0x44214 0x1203000500040000,
    branch 0x44442 (s 2 (s 3 (d 0x1302000800140010) (d 0x2910000700110010) (d 0x2917000200110010)) (d 0x6380500090008) (d 0xc380100090008)),
    branch 0x44a39 (s 2 (s 3 (d 0x3516100600110010) (d 0x15100200110010) (d 0x390d000200140010)) (s 0 (d 0x3510000400110010) (d 0x14118100110010) (d 0x14000000110010)) (d 0x350e000300090008)),
    straight 0x44c37 0x4302000500040000,
    branch 0x45800 (s 2 (s 3 (s 2 (d 0x1c128300190018) (d 0x271b0006001d0018) (d 0x3279600190018)) (d 0x143a8400110010) (d 0x153a8000110010)) (s 0 (d 0x2712000400110010) (s 3 (d 0x16000100190018) (d 0x1c138400190018) (d 0x16138100190018)) (d 0x14000000110010)) (d 0xc278300090008)),
    straight 0x45c48 0x1d05000500040000,
    branch 0x45e05 (s 3 (d 0xc130200090008) (d 0x7380800090008) (d 0x21304000c0008)),
    branch 0x46c13 (s 2 (s 3 (s 2 (d 0x1c0d8700190018) (d 0x2d980d8300190018) (d 0x32d9d00190018)) (d 0x700072d950015) (d 0x39832d9500110010)) (d 0x62d8d00090008) (d 0xd318500090008)),
    straight 0x46e26 0x4985498000010000,straight 0x47847 0x2282228500010000,
    branch 0x47c19 (s 2 (s 3 (s 2 (d 0x1c358500190018) (d 0x8993581001c0018) (d 0x3089c00190018)) (d 0x2b03089400110010) (d 0x891000200140010)) (d 0xc360400090008) (d 0x3602000d000c0008)),
    straight 0x47e41 0x4682468500010000,straight 0x4823f 0x44a8400010000,
    straight 0x48422 0x4358500010000,straight 0x48618 0x4180200010000,straight 0x48815 0x41b8500010000,
    straight 0x4902e 0x4218200010000,straight 0x49406 0x4080400010000,straight 0x49c3c 0x4108200010000,
    branch 0x49e04 (s 2 (s 3 (d 0x3692370400110010) (d 0x3692370000150010) (d 0x2989000200110010)) (d 0x6368f00090008) (d 0x368a000300090008)),
    straight 0x4a01e 0x52e8200010000,straight 0x4b825 0x2886288300010000,
    straight 0x4c41a 0x4283428600010000,
    branch 0x4ee45 (s 2 (d 0xd358500090008) (s 0 (d 0x2b10000400110010) (s 3 (d 0x2b18088000190018) (d 0x3591000400190018) (s 2 (s 3 (d 0x2c2b0400290028) (d 0x2b2e000100290028) (d 0x2d2b0000290028)) (d 0x2b26360100210020) (d 0x2b20000500210020))) (d 0x14000000110010)) (d 0x2b0e000300090008)),
    straight 0x4f83e 0x50c0500010000]

private def lenses151 := library 151
  [9067231,9067233,8805086,8805090,8280798,8280802,8018655,8018657,9841375,9841377,8792805,8792795,
    8268517,8268507,7219935,7219937,9837278,9837282,9050853,9050843,8002277,8002267,7215838,7215842,
    9829086,9829090,9042661,9042651,7994085,7994075,7207646,7207650,9824991,9824993,8776421,8776411,
    8252133,8252123,7203551,7203553,9026271,9026273,8764126,8764130,8239838,8239842,7977695,7977697,
    8813215,8813217,8288927,8288929,9853599,9853601,8805029,8805019,8280741,8280731,7232159,7232161,
    10361503,10361505,9837221,9837211,8788647,8788633,8264359,8264345,7215781,7215771,6691487,6691489,
    10353311,10353313,9829029,9829019,8780455,8780441,8256167,8256153,7207589,7207579,6683295,6683297,
    9812639,9812641,8764069,8764059,8239781,8239771,7191199,7191201,8755871,8755873,8231583,8231585,
    9857629,9857635,9333349,9333339,7760485,7760475,7236189,7236195,10115677,10115683,9329254,9329242,
    7756390,7756378,6969949,6969955,10107493,10107483,9845350,9845338,7223910,7223898,6961765,6961755,
    10082917,10082907,9820774,9820762,7199334,7199322,6937189,6937179,10074717,10074723,9288294,
    9288282,7715430,7715418,6928989,6928995,9808477,9808483,9284197,9284187,7711333,7711323,7187037,
    7187043,10385886,10385890,9075175,9075161,8026599,8026585,6715870,6715874]

private def rules151 : List Rule :=
  [straight 0x40a1b 0x4088300010000,straight 0x4101d 0x5160500010000,
    branch 0x4123e (s 3 (d 0x4a034a0300041f0f) (d 0x1f0f4a0700090008) (d 0x1f0f000200090008)),
    straight 0x41448 0x3f843f8100010000,
    branch 0x4161c (s 3 (d 0x1140d14080008) (d 0x7140d00090008) (d 0x2085140d00090008)),
    straight 0x41c10 0x1e061e0400010000,straight 0x41e17 0x3f023f0600010000,
    branch 0x4200e (s 3 (s 2 (d 0x4987498700002a91) (d 0x2a91000600140010) (d 0x4983000300110010)) (d 0x2a8b268300090008) (d 0x2a8b000200090008)),
    straight 0x42442 0x4230200010000,straight 0x42a27 0x4460400010000,
    straight 0x42e0f 0x4282428500010000,straight 0x43439 0xa030a0400010000,
    straight 0x43605 0x207020200010000,
    branch 0x43a08 (s 2 (d 0x15850b8800090008) (d 0x60b8d00090008) (d 0x1581000300090008)),
    branch 0x43c37 (s 3 (d 0xc148400090008) (d 0x7098900090008) (d 0x14800002000d0008)),
    straight 0x43e2f 0x43e0200010000,straight 0x44021 0x4b82000500040000,
    straight 0x44220 0x4a034a0300040001,straight 0x45a24 0x4085408200010000,
    straight 0x46638 0x41e8300010000,straight 0x46a13 0x1103110400010000,
    straight 0x47033 0x1907190200010000,straight 0x47c09 0x5188300010000,
    branch 0x4822e (s 2 (d 0xc1b8300090008) (s 0 (d 0x4493000400110010) (s 3 (d 0x4906490600010016) (d 0x16490200190018) (d 0x1c490500190018)) (d 0x14000000110010)) (d 0x448b000300090008)),
    branch 0x48412 (s 3 (d 0xc3a0300090008) (d 0x2b8b3a0500090008) (d 0x2b8b000200090008)),
    straight 0x4864a 0x2103210400010000,straight 0x4900a 0x4470400010000,
    straight 0x49443 0x2082208700010000,
    branch 0x4bc1a (s 3 (d 0xd370200090008) (d 0xc370600090008) (d 0x120d0002000d0008)),
    straight 0x4c01e 0x1182118500010000,straight 0x4c22a 0x1d02000500040000,
    straight 0x4d01f 0x5430400010000,straight 0x4d241 0x4438400010000,
    straight 0x4da36 0x2283228400040000,straight 0x4e015 0x4400000010000,
    branch 0x4e62d (s 2 (s 3 (s 2 (d 0x4a824a8200051c16) (d 0x1c4a8600190018) (d 0x31c1600190018)) (d 0x4792238000110010) (d 0x15238400110010)) (d 0xd1c0300090008) (d 0x478a000300090008)),
    straight 0x4f60b 0x406040300010000,straight 0x50835 0x5180500010000]

private def lenses157 := library 157
  [9059104,8534814,8534818,8010528,9317152,8530717,8530723,7744288,9308958,9308962,9046813,9046819,
    7998237,7998243,7736094,7736098,9300768,8514333,8514339,7727904,9034528,8510238,8510242,7985952,
    8547040,9587422,9587426,9063132,9063140,8014556,8014564,7490270,7490274,9579228,9579236,7482076,
    7482084,10095328,8522470,8522458,6949600,9562844,9562852,7465692,7465700,9554654,9554658,9030364,
    9030372,7981788,7981796,7457502,7457506,8497888,9075358,9075362,8026782,8026786,9591452,9591460,
    7494300,7494308,9849500,9849508,9587365,9587355,7490213,7490203,7228060,7228068,10365598,10365602,
    9054887,9054873,8006311,8006297,6695582,6695586,10349214,10349218,9038503,9038489,7989927,7989913,
    6679198,6679202,9816732,9816740,9554597,9554587,7457445,7457435,7195292,7195300,9550492,9550500,
    7453340,7453348,9018014,9018018,7969438,7969442,10119774,10119778,9071206,9071194,8022630,8022618,
    6974046,6974050,10103398,10103386,6957670,6957658,10087014,10087002,6941286,6941274,10070622,
    10070626,9022054,9022042,7973478,7973466,6924894,6924898,9865758,9865762,9079333,9079323,8030757,
    8030747,7244318,7244322,10639902,10639906,9067032,9067048,8018456,8018472,6445598,6445602,10627611,
    9841192,7219736,6433317,10611227,9824808,7203352,6416933,10119654,10119642,6973926,6973914,
    10070502,10070490,6924774,6924762]

private def rules157 : List Rule :=
  [branch 0x21c (s 2 (s 3 (s 2 (d 0x1c320500190018) (s 0 (d 0x24000400210020) (d 0x244e8200210020) (d 0x4e844e8400070000)) (d 0x3141800190018)) (d 0x141e8200110010) (d 0x1e84141600110010)) (d 0x6140800090008) (d 0xc1a8500090008)),
    branch 0x40621 (s 3 (d 0xc328400090008) (s 1 (d 0x1e16000500110010) (d 0xf4e0300110010) (d 0x4e054e0500060001)) (d 0x3280000200090008)),
    straight 0x40835 0x50b8500010000,straight 0x40c4d 0x4090200010000,
    branch 0x4122e (s 2 (d 0xd230200090008) (d 0x6278800090008) (d 0x32305278f0008)),
    straight 0x4141d 0x4458600010000,straight 0x41634 0x4200700010000,
    branch 0x4180d (s 2 (d 0x260300054c0f0008) (s 0 (d 0x4c11000400110010) (d 0x142c8700110010) (d 0x14000000110010)) (d 0x4c09000300090008)),
    straight 0x41a0c 0x4b874b8700040001,straight 0x41c42 0x43e8000010000,
    straight 0x42022 0x1683168400040000,
    branch 0x4243c (s 2 (d 0x108e368000090008) (d 0x6108c00090008) (d 0x108e000300090008)),
    straight 0x42639 0x4208300010000,straight 0x42c41 0x5410300010000,straight 0x43045 0x4378300010000,
    straight 0x43427 0x40a0400010000,
    branch 0x43800 (s 2 (d 0xd120200090008) (d 0x61b0800090008) (d 0x1205000300090008)),
    straight 0x43a0a 0x4a01000500040000,straight 0x44203 0x41f8300010000,
    branch 0x44410 (s 2 (d 0x190d0005190a0008) (d 0x190a218200090008) (d 0x190a000300090008)),
    branch 0x44e1a (s 2 (s 3 (d 0xc120d8200110010) (d 0xc12000700110010) (d 0xc13000200110010)) (s 0 (d 0xc12000400110010) (d 0xc124a8300110010) (d 0x14000000110010)) (d 0xc338300090008)),
    branch 0x45023 (s 2 (d 0xc050500090008) (d 0x6290e00090008) (d 0xd050300090008)),
    straight 0x45c09 0x1d061d0300010000,straight 0x45e32 0x5470200010000,
    straight 0x4623d 0x1585000500040000,straight 0x4663a 0x2803280400010000,
    straight 0x4680b 0x41d8300010000,straight 0x46a04 0x784000500040000,
    branch 0x47048 (s 2 (d 0x3d8b1884000d0008) (d 0x63d8b00090008) (d 0x3d8b0003000d0008)),
    straight 0x47213 0x2102210700040000,straight 0x47433 0x1c871c8200010000,
    branch 0x47812 (s 2 (s 3 (d 0x1713328400110010) (s 1 (d 0x1c000500190018) (d 0x1c4e0300190018) (d 0x4e054e0500060001)) (d 0x1711000200140010)) (d 0xc1e0300090008) (d 0x170b000300090008)),
    straight 0x47a31 0xf02000500040000,straight 0x4840e 0x3f043f0100010000,
    straight 0x49a06 0x5070300010000,straight 0x4aa38 0x4388200010000,
    branch 0x4b018 (s 2 (d 0x19813c8f00090008) (d 0x63c8f00090008) (d 0x3c8b000300090008)),
    straight 0x4b816 0x4984000500040000,straight 0x4d62f 0x4400700010000,
    straight 0x4f428 0x2a04000500040000]

private def lenses163 := library 163
  [9321247,9321249,8796957,8796963,8272669,8272675,7748383,7748385,9313053,9313059,7740189,7740195,
    9304861,9304867,7731997,7732003,9296671,9296673,8772381,8772387,8248093,8248099,7723807,7723809,
    9591519,9591521,8805084,8805092,8280796,8280804,7494367,7494369,9849567,9849569,8800997,8800987,
    8276709,8276699,7228127,7228129,9837276,9837284,9575141,9575131,7477989,7477979,7215836,7215844,
    9829084,9829092,9566949,9566939,7469797,7469787,7207644,7207652,9816799,9816801,8768229,8768219,
    8243941,8243931,7195359,7195361,9550559,9550561,8764124,8764132,8239836,8239844,7453407,7453409,
    8821344,8559199,8559201,8297056,9341533,9341539,7768669,7768675,10631773,10631779,9321048,9321064,
    7748184,7748200,6437469,6437475,10885728,8526423,8526441,6167136,10881631,8784489,8260183,6163041,
    10607197,10607203,9296472,9296488,7723608,7723624,6412893,6412899,9275997,9276003,7703133,7703139,
    10385951,10385953,9861669,9861659,8813095,8813081,8288807,8288793,7240229,7240219,6715935,6715937,
    10377765,10377755,9853479,9853465,7232039,7232025,6707749,6707739,10361383,10361369,6691367,
    6691353,10353191,10353177,6683175,6683161,10336805,10336795,9812519,9812505,7191079,7191065,
    6666789,6666779,10328607,10328609,9804325,9804315,8755751,8755737,8231463,8231449,7182885,7182875,
    6658591,6658593,10385884,10385892,9599463,9599449,7502311,7502297,6715868,6715876]

private def rules163 : List Rule :=
  [straight 0x40212 0x4260600010000,
    branch 0x40416 (s 3 (d 0x1398b398c0008) (d 0xc4b8100090008) (d 0xc4b8500090008)),
    straight 0x4081f 0xf060f0300010000,straight 0x40c11 0x4288300010000,
    straight 0x40e49 0x4138200010000,straight 0x41209 0x42f8200010000,straight 0x4140f 0x43d0300010000,
    straight 0x41651 0x3685368200050000,straight 0x41a33 0x4028200010000,
    branch 0x41e0a (s 2 (d 0x1d04378e37890008) (d 0x6378900090008) (d 0x378e000300090008)),
    straight 0x4202d 0x4050300010000,straight 0x42206 0x2703000500040000,
    straight 0x42401 0x4300400010000,straight 0x42843 0x4190300010000,
    straight 0x42a4f 0x1b04000500040000,straight 0x42c02 0x4305430200010000,
    branch 0x4321d (s 2 (d 0xd3b8600090008) (d 0x6040c00090008) (d 0x3040c000c0008)),
    branch 0x4361e (s 2 (d 0x2a8c3e02000c0008) (d 0x62a8800090008) (d 0x3e052a88000d0008)),
    straight 0x43a19 0x5088500010000,straight 0x43c1b 0x4320500010000,
    branch 0x43e04 (s 3 (d 0xd458100090008) (d 0xc458500090008) (s 0 (d 0x14000000110010) (d 0x3307189200140010) (d 0x14000400110010))),
    straight 0x44229 0x1f821f8500010000,straight 0x44a4a 0x4283428100010000,
    branch 0x44c30 (s 2 (d 0xc3f8200090008) (d 0x6340b00090008) (d 0x340a0003000d0008)),
    straight 0x46e4c 0x43c8700010000,
    branch 0x47246 (s 3 (d 0x1a8a178200090008) (d 0xd178400090008) (d 0x1a8a000200090008)),
    straight 0x4743b 0x4518600010000,straight 0x4763a 0x5003500300040001,
    straight 0x48614 0xe870e8200010000,straight 0x49425 0x43a0600010000,
    straight 0x49837 0x5380300010000,
    branch 0x49e15 (s 3 (d 0x384000400090008) (s 1 (d 0x1e92000500110010) (s 2 (d 0x1e9a090000190018) (s 0 (d 0x1ea2000700210020) (d 0x24128500210020) (s 3 (d 0x2c000200290028) (d 0x2c000400290028) (s 1 (d 0x2f000500310030) (d 0x2f380700310030) (d 0x2f380000310030)))) (d 0x17090600190018)) (d 0x15000100110010)) (d 0xc038200090008)),
    straight 0x4a031 0x3e863e8300050000,straight 0x4a20b 0x4370700010000,
    straight 0x4b407 0xc870c8200010000,
    loopAt 0x4ba39 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x128e4a0400090008) (s 0 (d 0x15108100110010) (s 3 (d 0x129e200700190018) (s 1 (d 0x12a6000600210020) (d 0x1e000200210020) (d 0x1e028300210020)) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x128e000300090008)),
    straight 0x4e00d 0x483048200010000,straight 0x4e450 0x43d8300010000,
    straight 0x4e626 0x4280200010000,
    branch 0x4ec10 (s 2 (d 0xa0b4b8400090008) (d 0xc4b8100090008) (d 0xa0b000300090008)),
    straight 0x4f421 0x40f8200010000,
    loopAt 0x54412 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6250600090008) (d 0x2503000300090008))]

private def lenses167 := library 167
  [9333471,9333473,8809181,8809187,8284893,8284899,7760607,7760609,10107615,10107617,8796902,8796890,
    8272614,8272602,6961887,6961889,10099421,10099427,9312998,9312986,7740134,7740122,6953693,6953699,
    10091229,10091235,9304806,9304794,7731942,7731930,6945501,6945507,10083039,10083041,8772326,
    8772314,8248038,8248026,6937311,6937313,9284319,9284321,8760029,8760035,8235741,8235747,7711455,
    7711457,9337501,9337507,7764637,7764643,10369693,10369699,9321127,9321113,7748263,7748249,6699677,
    6699683,10345117,10345123,9296551,9296537,7723687,7723673,6675101,6675107,9280157,9280163,7707293,
    7707299,9083487,9083489,8821342,8821346,8297054,8297058,8034911,8034913,10123871,10123873,8813158,
    8813146,8288870,8288858,6978143,6978145,10381919,10381921,9857637,9857627,8809063,8809049,8284775,
    8284761,7236197,7236187,6711903,6711905,10115685,10115675,9853542,9853530,7232102,7232090,6969957,
    6969947,10889823,10889825,8792663,8792681,8268375,8268393,6171231,6171233,10885726,10361446,
    10361434,10099303,10099289,9050729,8002135,6953575,6953561,6691430,6691418,6167138,10877534,
    10353254,10353242,10091111,10091097,9042537,7993943,6945383,6945369,6683238,6683226,6158946,
    10074725,10074715,9812582,9812570,7191142,7191130,6928997,6928987,10332767,10332769,9808485,
    9808475,8759911,8759897,8235623,8235609,7187045,7187035,6662751,6662753,10066527,10066529,8755814,
    8755802,8231526,8231514,6920799,6920801]

private def rules167 : List Rule :=
  [straight 0x40432 0x41e0400010000,straight 0x40612 0x4278600010000,
    straight 0x40816 0x3b01000500040000,straight 0x40a3b 0x2d83000500040000,
    branch 0x40c38 (s 3 (s 2 (d 0x15138400110010) (d 0x4613000600140010) (s 1 (d 0x1c000100190018) (d 0x1c4a8200190018) (d 0x461e000500190018))) (d 0x7460b46090008) (d 0xc340300090008)),
    branch 0x41245 (s 2 (d 0xd0b8200090008) (d 0x63b8c00090008) (d 0xc0b8400090008)),
    branch 0x41414 (s 3 (d 0xc030200090008) (d 0x7030700090008) (d 0x230b000200090008)),
    straight 0x41820 0x4110500010000,
    branch 0x41e26 (s 2 (d 0x320e000500090008) (d 0x320e4a8200090008) (d 0xd4a8500090008)),
    straight 0x42036 0xe85000500040000,
    branch 0x42252 (s 2 (d 0xc400200090008) (d 0x6480800090008) (d 0x480d000300090008)),
    straight 0x42403 0x5400200010000,straight 0x4280a 0x1d84000500040000,
    branch 0x42c04 (s 2 (s 3 (d 0x15290300110010) (d 0x72a1600140010) (d 0x2a11290700110010)) (d 0xd538400090008) (s 1 (d 0x14000100110010) (d 0x3885000b2a160010) (d 0x15000500110010))),
    straight 0x43253 0x1c02000500040000,straight 0x4400c 0x386038300010000,
    straight 0x4442b 0x1083108400010000,straight 0x44a30 0x43c0300010000,
    straight 0x45622 0x4040200010000,
    branch 0x45c50 (s 2 (d 0xc2b8200090008) (d 0x6510800090008) (d 0xd2b8600090008)),
    branch 0x46025 (s 2 (d 0xc4d8100090008) (d 0x62f0e00090008) (d 0x2f094d8500090008)),
    branch 0x46402 (s 2 (d 0xc020300090008) (d 0x6020600090008) (d 0x30205000c0008)),
    straight 0x46a0e 0xd85000500040000,straight 0x46c10 0x4130200010000,
    branch 0x46e43 (s 3 (d 0xc070200090008) (s 1 (d 0x4992000500110010) (d 0x142f8400110010) (d 0x15000100110010)) (d 0x498a0002000d0008)),
    straight 0x47e2f 0x4100400010000,straight 0x48449 0x282000500040000,
    straight 0x49242 0xd05000500040000,straight 0x4a02e 0x3182000500040000,
    straight 0x4a619 0x41b8300010000,straight 0x4aa11 0x5490400010000,
    straight 0x4b22a 0x3002000500040000,straight 0x4c409 0x5205520000050000,
    branch 0x4c837 (s 2 (s 3 (s 2 (d 0x1c138400190018) (d 0x309e000600190018) (s 1 (d 0x30a0000100210020) (d 0x30a04a8200210020) (d 0x24000500210020))) (d 0x3096000700110010) (d 0x3090340300110010)) (d 0xd460400090008) (d 0x3088000300090008)),
    straight 0x4cc1c 0x53d0700010000,
    branch 0x4d805 (s 2 (d 0x278600090008) (d 0xc278200090008) (d 0x468f0003000d0008)),
    straight 0x4de06 0x4270200010000,straight 0x4f03f 0x4030200010000,
    branch 0x4fa4e (s 2 (d 0xd4e0400090008) (d 0xc4e0000090008) (s 1 (d 0x14000100110010) (d 0x2e803e1300150010) (d 0x15000500110010))),
    straight 0x5020f 0x2903000500040000,
    branch 0x51641 (s 2 (s 3 (d 0x2c87000800140010) (d 0x152c8300110010) (d 0x4311000200140010)) (d 0x6430900090008) (d 0x5005430900090008)),
    straight 0x53235 0x1282128500010000]

private def lenses173 := library 173
  [8530784,9046880,8522590,8522594,7998304,8514400,9067296,8543006,8543010,8018720,9325342,9325346,
    9063197,9063203,8014621,8014627,7752478,7752482,9583390,9583394,9059100,9059108,8010524,8010532,
    7486238,7486242,9841440,9579293,9579299,9317148,9317156,8530725,8530715,7744284,7744292,7482141,
    7482147,7220000,9833246,9833250,9046821,9046811,7998245,7998235,7211806,7211810,9825056,9562909,
    9562915,9300764,9300772,8514341,8514331,7727900,7727908,7465757,7465763,7203616,9558814,9558818,
    9034524,9034532,7985948,7985956,7461662,7461666,9292574,9292578,9030429,9030435,7981853,7981859,
    7719710,7719714,9026336,8502046,8502050,7977760,9595616,8547036,8547044,7498464,10111712,8538854,
    8538842,6965984,10095324,10095332,9571046,9571034,7473894,7473882,6949596,6949604,10078944,8506086,
    8506074,6933216,9546464,8497884,8497892,7449312,9341600,8555165,8555171,7768736,10119839,10119841,
    8809126,8809114,8284838,8284826,6974111,6974113,10631840,8534680,8534696,6437536,10099366,10099354,
    6953638,6953626,10619549,10619555,9308824,9308840,7735960,7735976,6425245,6425251,10091174,
    10091162,6945446,6945434,10607264,8510104,8510120,6412960,10070687,10070689,8759974,8759962,
    8235686,8235674,6924959,6924961,9276064,8489629,8489635,7703200,10127901,10127907,9341478,9341466,
    7768614,7768602,6982173,6982179,10643997,10644003,9333272,9333288,7760408,7760424,6449693,6449699,
    10631706,10107432,6961688,6437414,10607130,10082856,6937112,6412838]

private def rules173 : List Rule :=
  [straight 0x250 0x205020500050004,
    branch 0x4063f (s 2 (d 0x8064e88000c0008) (d 0x64e8800090008) (d 0x8034e8800090008)),
    branch 0x40c54 (s 3 (s 2 (d 0x4e80000c1a960010) (d 0x1a93000600110010) (d 0x154e8600110010)) (d 0x7080700090008) (d 0x1a8b000200090008)),
    straight 0x41621 0x5106510300010000,straight 0x41c1d 0x5258500010000,
    branch 0x4204b (s 2 (d 0x4c05220900090008) (d 0xc4c0300090008) (d 0x220b000300090008)),
    straight 0x42246 0x4381438400050000,straight 0x4243b 0x4203420200010000,
    straight 0x4261a 0x4098300010000,
    branch 0x42822 (s 3 (d 0x230c000123090008) (d 0x7230900090008) (d 0xc188300090008)),
    straight 0x42a3a 0x5704570100010000,straight 0x42c2a 0x43e0300010000,
    straight 0x43639 0x4288200010000,
    branch 0x43c27 (s 2 (d 0x402000d000c0008) (d 0x61f0900090008) (s 1 (d 0x14000100110010) (d 0x15330600110010) (d 0x15000500110010))),
    straight 0x4404f 0x5278300010000,straight 0x44414 0x1204000500040000,
    straight 0x44625 0x4168200010000,
    branch 0x44a23 (s 3 (d 0xc290200090008) (d 0x7268800090008) (d 0x2904000200090008)),
    branch 0x44e1e (s 3 (d 0x883110e000c0008) (s 1 (d 0x1116178000110010) (s 2 (d 0x1c090500190018) (d 0x111e000500190018) (d 0x17090100190018)) (d 0x15000100110010)) (d 0x2110e000c0008)),
    straight 0x45416 0x3407340200010000,straight 0x45849 0x4490400010000,
    straight 0x45c55 0x3084000500040000,straight 0x46040 0x4418300010000,
    straight 0x46c47 0x2405000500040000,straight 0x46e3d 0x4002400500010000,
    straight 0x4721b 0x2b832b8400010000,straight 0x47a37 0x5440400010000,
    branch 0x48030 (s 3 (d 0xd308400090008) (d 0xc308200090008) (d 0x380b0002000d0008)),
    straight 0x48c11 0x4350600010000,straight 0x4a000 0x4008200010000,
    branch 0x4a806 (s 2 (d 0xe05158900090008) (d 0x6158900090008) (s 1 (d 0x14000100110010) (d 0x1596068600110010) (d 0x15000500110010))),
    straight 0x4b02e 0x42e0200010000,
    branch 0x4b638 (s 2 (s 3 (d 0x15290200110010) (d 0x70b9600140010) (d 0x29040b9600140010)) (d 0xc268500090008) (d 0x2681000300090008)),
    straight 0x4bc20 0x42f8500010000,straight 0x4c410 0x4210400010000,
    straight 0x4c82c 0x3906390300010000,
    branch 0x4cc36 (s 3 (d 0x1500128c00090008) (d 0x7128c00090008) (d 0xd150400090008)),
    straight 0x4dc03 0x54f8500010000,straight 0x4e412 0x4480400010000,
    branch 0x4e615 (s 2 (s 3 (d 0x14308400110010) (d 0x4d90308200110010) (d 0x380b000200110010)) (d 0x6380600090008) (d 0x4d88000300090008)),
    branch 0x4ea52 (s 2 (d 0x118a000500090008) (d 0x118a138200090008) (d 0xc138500090008)),
    branch 0x5180b (s 3 (s 2 (d 0x1706000c56130010) (d 0x5613000600110010) (d 0x5613000300110010)) (d 0x560b190500090008) (d 0x560b000200090008)),
    straight 0x5200e 0x41d0400010000,
    branch 0x52613 (s 3 (d 0x4f04218800090008) (d 0xc4f0200090008) (s 0 (d 0x14000000110010) (d 0x15478700110010) (d 0x14000400110010)))]

private def lenses179 := library 179
  [8797024,8534879,8534881,8272736,9313120,8526685,8526691,7740256,9309023,9309025,8784733,8784739,
    8260445,8260451,7736159,7736161,9304928,8518493,8518499,7732064,8772448,8510303,8510305,8248160,
    9329439,9329441,8805149,8805155,8280861,8280867,7756575,7756577,9845535,9845537,8796965,8796955,
    8272677,8272667,7224095,7224097,9837341,9837347,9313061,9313051,7740197,7740187,7215901,7215907,
    9829149,9829155,9304869,9304859,7732005,7731995,7207709,7207715,9820959,9820961,8772389,8772379,
    8248101,8248091,7199519,7199521,9288479,9288481,8764189,8764195,8239901,8239907,7715615,7715617,
    9337568,8551133,8551139,7764704,10369760,8534759,8534745,6699744,10357469,10357475,9308903,9308889,
    7736039,7736025,6687453,6687459,10345184,8510183,8510169,6675168,9280224,8493789,8493795,7707360,
    9607775,9607777,8821340,8821348,8297052,8297060,7510623,7510625,9865821,9865827,9341541,9341531,
    7768677,7768667,7244381,7244387,10386016,8551015,8551001,6716000,10639965,10639971,9329240,9329256,
    7756376,7756392,6445661,6445667,10898015,10898017,8800855,8800873,8276567,8276585,6179423,6179425,
    10631781,10631771,9845336,9845352,7223896,7223912,6437477,6437467,10885724,9575017,7477847,6167140,
    10357351,10357337,6687335,6687321,10877532,9566825,7469655,6158948,10607205,10607195,9820760,
    9820776,7199320,7199336,6412901,6412891,10599005,10599011,9288280,9288296,7715416,7715432,6404701,
    6404707,10328672,8493671,8493657,6658656,9800285,9800291,9276005,9275995,7703141,7703131,7178845,
    7178851]

private def rules179 : List Rule :=
  [straight 0x4024e 0x44a0200010000,straight 0x4060d 0x683068400010000,
    straight 0x40a2a 0x4570500010000,
    branch 0x40c3a (s 2 (s 3 (s 2 (d 0x45164c0200190018) (d 0x469f4c0500190018) (d 0x3469a00190018)) (d 0x7469200150010) (d 0x144d8400110010)) (d 0xd450200090008) (d 0x468f000300090008)),
    straight 0x40e20 0x1505000500040000,
    branch 0x41656 (s 2 (d 0xc370200090008) (d 0x6578800090008) (d 0x3706000d000c0008)),
    straight 0x41a03 0x5098300010000,straight 0x41c37 0x5020300010000,
    straight 0x42052 0x2c832c8400010000,
    branch 0x4221c (s 3 (d 0x10c8300090008) (d 0x71f8800090008) (s 0 (d 0x14000000110010) (s 2 (d 0x51f9800190018) (d 0x4181001200190018) (s 1 (d 0x21fa000210020) (d 0x1a000600240020) (d 0x24448300210020))) (d 0x14000400110010))),
    straight 0x42a33 0x41e0200010000,
    branch 0x42c36 (s 2 (s 3 (s 2 (s 3 (d 0x4d000d9d1da10020) (d 0x71da100210020) (d 0x244d0400210020)) (d 0x1d408600190018) (d 0x31d9900190018)) (d 0x14588500110010) (d 0x1d91000200140010)) (d 0x61d8900090008) (d 0xd82000d000c0008)),
    straight 0x4301a 0x5250300010000,straight 0x43418 0x4290300010000,
    branch 0x43811 (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x4c024516242b0028) (d 0x4c05242900290028) (d 0x242b0003002c0028)) (d 0x7242100210020) (d 0x184d8400210020)) (d 0x1c450200190018) (d 0x3241900190018)) (d 0x14468500110010) (d 0x2413000200110010)) (d 0x6240900090008) (d 0xc348300090008)),
    straight 0x44639 0x50c8300010000,straight 0x44e27 0x5604560100010000,
    straight 0x45241 0x4538400010000,
    branch 0x45405 (s 2 (d 0x32833d8800090008) (d 0x63d8800090008) (d 0x33d88000c0008)),
    branch 0x45c3f (s 3 (d 0xc178400090008) (d 0x70e8c00090008) (d 0x20e8e000c0008)),
    branch 0x45e51 (s 3 (d 0x4f0f4a83000c0008) (d 0x74f0900090008) (s 0 (d 0x14000000110010) (s 2 (d 0x1c210700190018) (d 0x21020012001d0018) (s 1 (d 0x25140600210020) (d 0x1a000600240020) (d 0x1403000500210020))) (d 0x14000400110010))),
    branch 0x4604d (s 2 (d 0xc038500090008) (d 0xc038300090008) (d 0x3518b000c0008)),
    branch 0x4641e (s 3 (d 0x45800001410f0008) (d 0x7410d00090008) (d 0xc458400090008)),
    loopAt 0x46615 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x1485000500090008) (s 0 (d 0x1692000400110010) (s 3 (d 0x169a000100190018) (d 0x1c1c0700190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x168a000300090008)),
    branch 0x46c16 (s 3 (d 0xf83170e000c0008) (s 1 (d 0x1713000500110010) (d 0xf1c8600110010) (d 0x15000100110010)) (d 0x2170e000c0008)),
    branch 0x46e0e (s 2 (d 0x88b0005088a0008) (d 0xc3b0500090008) (d 0x88b000300090008)),
    straight 0x47406 0x3203320200040000,straight 0x48229 0x5a045a0100010000,
    straight 0x48847 0x4418000010000,
    branch 0x49a30 (s 2 (s 3 (s 2 (s 3 (d 0x1107469a45260020) (d 0x25110300210020) (d 0x2110445200020)) (d 0x1c240400190018) (d 0x46920003451f0018)) (d 0x4516348700110010) (d 0x14348300110010)) (d 0xd468500090008) (d 0x450e0003000d0008)),
    branch 0x49c01 (s 3 (d 0x82550f00090008) (d 0x7550f00090008) (d 0x84000200090008)),
    straight 0x4a410 0x4260200010000,straight 0x4ac0b 0x5460200010000,
    straight 0x4c42f 0x3d063d0300010000,straight 0x4c624 0x44c8500010000,
    straight 0x4d844 0x4308700010000,straight 0x4e63c 0x4010200010000,straight 0x4e82e 0x5148500010000,
    straight 0x4ea38 0x2a032a0400010000,straight 0x4ee40 0x4080400010000,
    straight 0x4f423 0x51c8500010000,straight 0x4f63e 0x2d022d0500010000,
    branch 0x51e50 (s 3 (s 2 (s 3 (s 2 (d 0x4f913f8600250020) (d 0x6582600210020) (d 0x58213f8300210020)) (d 0x1d430300190018) (d 0x2581e00190018)) (d 0x5811000600140010) (d 0x144f8500110010)) (d 0x7580e00090008) (d 0xc400300090008)),
    straight 0x52607 0x2201220400040000,
    branch 0x52a32 (s 3 (d 0xd328200090008) (d 0x7470900090008) (d 0x3286470900090008)),
    loopAt 0x5644e ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6490200090008) (d 0x49050003000d0008))]

private def lenses181 := library 181
  [9055070,9055074,8006494,8006498,9038686,9038690,7990110,7990114,8809248,8547103,8547105,8284960,
    10099488,8526630,8526618,6953760,10095391,10095393,8784678,8784666,8260390,8260378,6949663,6949665,
    10091296,8518438,8518426,6945568,8760096,8497951,8497953,8235808,8559264,9603743,9603745,8817308,
    8817316,8293020,8293028,7506591,7506593,9599644,9599652,7502492,7502500,10119837,10119843,9333414,
    9333402,7760550,7760538,6974109,6974115,10635935,10635937,10373788,10373796,9587367,9587353,
    8800920,8800936,8276632,8276648,7490215,7490201,6703772,6703780,6441631,6441633,10107558,10107546,
    6961830,6961818,10623644,10623652,9575064,9575080,7477912,7477928,6429340,6429348,10881696,8522391,
    8522409,6163104,10615452,10615460,9566872,9566888,7469720,7469736,6421148,6421156,10082982,
    10082970,6937254,6937242,10603167,10603169,10341020,10341028,9554599,9554585,8768152,8768168,
    8243864,8243880,7457447,7457433,6671004,6671012,6408863,6408865,10070685,10070691,9284262,9284250,
    7711398,7711386,6924957,6924963,9542300,9542308,7445148,7445156,9538207,9538209,8751772,8751780,
    8227484,8227492,7441055,7441057,8485536,10127968,8555110,8555098,6982240,10644064,8546904,8546920,
    6449760,10619494,10619482,10095192,10095208,6949464,6949480,6425190,6425178,10594912,8497752,
    8497768,6400608,10062432,8489574,8489562,6916704,10390046,10390050,9079335,9079321,8030759,8030745,
    6720030,6720034,10648094,10648098,9075224,9075240,8026648,8026664,6453790,6453794,10627609,
    10365480,6695448,6433319,10611225,10349096,6679064,6416935]

private def rules181 : List Rule :=
  [branch 0x213 (s 2 (s 3 (d 0x8388400110010) (s 1 (d 0x1c000500190018) (d 0x2a1f2586001c0018) (d 0x1c000100190018)) (d 0x1709000200110010)) (d 0x62a0900090008) (s 1 (d 0x14000100110010) (d 0x1d802a1100110010) (d 0x15000500110010))),
    straight 0x4041e 0x40f0400010000,straight 0x40c0c 0x40b0200010000,
    straight 0x41048 0x1103000500040000,straight 0x41244 0x2e04000500040000,
    straight 0x41449 0x5428500010000,straight 0x41638 0x4588600010000,straight 0x41806 0x50d0300010000,
    branch 0x41a53 (s 3 (d 0xd1f8300090008) (d 0x73a8800090008) (s 0 (d 0x14000000110010) (d 0x2d013a9000110010) (d 0x14000400110010))),
    straight 0x41e5a 0x40e0400010000,
    branch 0x4242f (s 3 (d 0x1807000d000c0008) (d 0x74109410e0008) (d 0xc180300090008)),
    branch 0x42600 (s 2 (d 0xc2f0100090008) (d 0x108e2f0500090008) (d 0x3108e000c0008)),
    straight 0x42858 0x2d85000500040000,straight 0x42a3d 0x4383000500040000,
    straight 0x42e46 0x3602360500010000,
    branch 0x43032 (s 2 (d 0xc260200090008) (d 0x6300900090008) (d 0x26050003000d0008)),
    straight 0x43c02 0x40c0400010000,straight 0x44c21 0x4500700010000,
    straight 0x45451 0x5b05000500040000,straight 0x45c45 0x44b0200010000,
    straight 0x45e12 0x42e8400010000,straight 0x46031 0x404040400040000,
    straight 0x46230 0x382038000010000,straight 0x46418 0x3b80000500040000,
    straight 0x4700b 0x55a8400010000,straight 0x47659 0x4885488400050000,
    straight 0x47a15 0x4458300010000,straight 0x47c4d 0x1f071f0200010000,
    straight 0x4843f 0x5158700010000,straight 0x48c17 0x3680000500040000,
    straight 0x49008 0x1b871b8500010000,
    branch 0x4980e (s 2 (d 0xc228200090008) (d 0x6390800090008) (s 1 (d 0x14000100110010) (d 0x14250200110010) (d 0x15000500110010))),
    straight 0x49a3e 0x42c8300010000,straight 0x4aa4b 0x5150300010000,
    branch 0x4b23b (s 2 (d 0xc5b0500090008) (d 0x6468d00090008) (s 1 (d 0x14000100110010) (d 0x4e87000b00110010) (d 0x15000500110010))),
    branch 0x4b40f (s 2 (d 0xc110300090008) (s 0 (d 0x1012000400110010) (d 0x10123c8200110010) (d 0x14000000110010)) (d 0x3100a000c0008)),
    straight 0x4ba14 0x1f861f8300010000,straight 0x4c40d 0x3080000500040000,
    straight 0x4c82a 0x5186518300010000,straight 0x4d455 0x3203320400010000,
    straight 0x4d80a 0x5228200010000,straight 0x4e02e 0x4483448200050000,
    branch 0x4e209 (s 2 (d 0xc3a0100090008) (d 0x130f3a0500090008) (d 0x130f000300090008)),
    straight 0x4ec42 0x5328100010000,
    branch 0x52826 (s 2 (d 0xd4e8400090008) (d 0x6590b00090008) (d 0xc4e8000090008)),
    straight 0x54e4c 0x43c0000010000]

private def lenses191 := library 191
  [9321310,9321314,9059165,9059171,8010589,8010595,7748446,7748450,9317213,9317219,7744349,7744355,
    9300829,9300835,7727965,7727971,9296734,9296738,9034589,9034595,7986013,7986019,7723870,7723874,
    9857757,9857763,9333477,9333467,7760613,7760603,7236317,7236323,10115805,10115811,9329382,9329370,
    7756518,7756506,6970077,6970083,10107621,10107611,9845478,9845466,7224038,7224026,6961893,6961883,
    10083045,10083035,9820902,9820890,7199462,7199450,6937317,6937307,10074845,10074851,9288422,
    9288410,7715558,7715546,6929117,6929123,9808605,9808611,9284325,9284315,7711461,7711451,7187165,
    7187171,9345695,9345697,8821405,8821411,8297117,8297123,7772831,7772833,10893983,10893985,8796823,
    8796841,8272535,8272553,6175391,6175393,10885789,10885795,9312919,9312937,7740055,7740073,6167197,
    6167203,10877597,10877603,9304727,9304745,7731863,7731881,6159005,6159011,10869407,10869409,
    8772247,8772265,8247959,8247977,6150815,6150817,9271967,9271969,8747677,8747683,8223389,8223395,
    7699103,7699105,9869918,9869922,9083493,9083483,8034917,8034907,7248478,7248482,10123877,10123867,
    9861734,9861722,7240294,7240282,6978149,6978139,10381925,10381915,9857639,9857625,7236199,7236185,
    6711909,6711899,10902110,10902114,10377830,10377818,10115687,10115673,9067095,9067113,8018519,
    8018537,6969959,6969945,6707814,6707802,6183518,6183522,10889819,9841257,7219799,6171237,10873435,
    9824873,7203415,6154853,10336870,10336858,10074727,10074713,6928999,6928985,6666854,6666842,
    10332773,10332763,9808487,9808473,7187047,7187033,6662757,6662747,10066533,10066523,9804390,
    9804378,7182950,7182938,6920805,6920795]

private def rules191 : List Rule :=
  [branch 0x40c42 (s 2 (d 0xd400600090008) (d 0xc400200090008) (d 0x520e0003000d0008)),
    straight 0x41231 0x5d81000500040000,
    branch 0x41459 (s 2 (d 0xc5c8100090008) (d 0x5c840006200b0008) (d 0x200a000300090008)),
    branch 0x41620 (s 2 (d 0x33824d0d000d0008) (d 0x64d0d00090008) (d 0xc338400090008)),
    straight 0x4184c 0x4060200010000,straight 0x41e1b 0x1605160200050000,
    branch 0x4223d (s 2 (d 0x4a052a8c00090008) (d 0x62a8c00090008) (d 0x2a8b000300090008)),
    branch 0x4261c (s 3 (d 0xc030200090008) (d 0x1d8b030700090008) (d 0x1d8b000200090008)),
    straight 0x42849 0x4480600010000,straight 0x42e3b 0x4360500010000,straight 0x43256 0x44e0600010000,
    branch 0x4360f (s 3 (d 0x11894207000c0008) (d 0x7118d00090008) (d 0x42020002000d0008)),
    branch 0x43813 (s 2 (d 0x170c0000000c0008) (d 0x6170c00090008) (d 0x170c4e83000c0008)),
    straight 0x43c5d 0x105010200040000,straight 0x43e27 0x4470600010000,
    straight 0x44454 0x45e0400010000,straight 0x44844 0x3b01000500040000,
    straight 0x44e1f 0x5583558100010000,
    branch 0x45033 (s 2 (d 0x230a178400090008) (d 0xd178200090008) (d 0x230a000300090008)),
    straight 0x46837 0x4490300010000,straight 0x46e34 0x43c8700010000,
    branch 0x47617 (s 2 (d 0x42052e8800090008) (d 0x62e8800090008) (d 0x2e8c4202000c0008)),
    straight 0x47a11 0x4320300010000,straight 0x48c10 0x4030200010000,
    branch 0x48e2d (s 3 (d 0xc5b0000090008) (s 1 (d 0x3c14000500110010) (d 0x3c140f0100110010) (d 0x15000100110010)) (d 0x3c0c000200090008)),
    branch 0x4904e (s 2 (d 0x340a438200090008) (d 0x6340b00090008) (d 0x340a000300090008)),
    straight 0x49214 0x55c8100010000,straight 0x49658 0x1507150500010000,
    straight 0x4980c 0x983098400010000,straight 0x49c48 0x43a8400010000,
    straight 0x4a645 0x4348500010000,straight 0x4a822 0x44e8400010000,
    straight 0x4b04b 0xd860d8300010000,straight 0x4c41e 0x5090500010000,
    branch 0x4c62b (s 2 (d 0x10890b8400090008) (d 0x6108c00090008) (d 0x108d0003000d0008)),
    straight 0x4cc0a 0x1003100400040000,straight 0x4d219 0x4460300010000,
    branch 0x4d425 (s 3 (d 0x5f8b3386000c0008) (d 0xc338000090008) (s 0 (d 0x14000000110010) (s 2 (d 0x55f9900190018) (d 0x43815f9900190018) (d 0x5f9b0000001c0018)) (d 0x14000400110010))),
    branch 0x4f453 (s 3 (d 0x3b8d3885000d0008) (d 0x73b8d00090008) (d 0x38803b8d00090008)),
    straight 0x4f624 0x4300400010000,straight 0x4fa06 0x3d833d8200040000,
    straight 0x51828 0x5180200010000,straight 0x51c09 0x5785000500040000,
    straight 0x52447 0x42c0400010000,straight 0x5285c 0x2404240100010000,
    straight 0x53455 0x4450300010000,
    branch 0x53e0b (s 2 (s 3 (d 0x14410300110010) (d 0x7511100150010) (d 0x5111000200140010)) (d 0x6510900090008) (d 0x51093084000c0008)),
    straight 0x55e46 0x4050300010000]

private def lenses193 := library 193
  [9063262,9063266,8014686,8014690,9579358,9579362,9055068,9055076,8006492,8006500,7482206,7482210,
    9562974,9562978,9038684,9038692,7990108,7990116,7465822,7465826,9030494,9030498,7981918,7981922,
    8551200,9333534,9333538,9071389,9071395,8022813,8022819,7760670,7760674,10107678,10107682,9059110,
    9059098,8010534,8010522,6961950,6961954,10103581,10103587,9317158,9317146,7744294,7744282,6957853,
    6957859,10357536,8522535,8522521,6687520,10087197,10087203,9300774,9300762,7727910,7727898,6941469,
    6941475,10083102,10083106,9034534,9034522,7985958,7985946,6937374,6937378,9284382,9284386,9022237,
    9022243,7973661,7973667,7711518,7711522,8493856,9079518,9079522,8030942,8030946,10119904,8547046,
    8547034,6974176,10627806,10627810,9054936,9054952,8006360,8006376,6433502,6433506,10095334,
    10095322,6949606,6949594,10611422,10611426,9038552,9038568,7989976,7989992,6417118,6417122,
    10070752,8497894,8497882,6925024,9013982,9013986,7965406,7965410,9865886,9865890,9079461,9079451,
    8030885,8030875,7244446,7244450,10640030,10640034,9067160,9067176,8018584,8018600,6445726,6445730,
    10627749,10627739,9841304,9841320,7219864,7219880,6433445,6433435,10611365,10611355,9824920,
    9824936,7203480,7203496,6417061,6417051,10599070,10599074,9026200,9026216,7977624,7977640,6404766,
    6404770,9800350,9800354,9013925,9013915,7965349,7965339,7178910,7178914,10652191,10652193,10390044,
    10390052,9603623,9603609,8817176,8817192,8292888,8292904,7506471,7506457,6720028,6720036,6457887,
    6457889,10648092,10648100,9599512,9599528,7502360,7502376,6453788,6453796,10635801,10373672,
    6703640,6441511,10603033,10340904,6670872,6408743]

private def rules193 : List Rule :=
  [straight 0x251 0x1985198500050004,straight 0x40222 0x4310600010000,
    straight 0x40e17 0x4e81000500040000,straight 0x4101e 0xf070f0200010000,
    straight 0x41433 0x5278300010000,
    loopAt 0x41838 ⟨⟨223,-22,94⟩,⟨74,-113,-202⟩,⟨62,214,-97⟩⟩ 243 ⟨13,1,3⟩ ⟨0,1,0⟩ (s 2 (d 0x5702398d00090008) (d 0x6398d00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4399d00190018) (s 2 (s 3 (j 0 ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩) (d 0x398439ad00290028) (d 0x3982000400290028)) (d 0x24000000210020) (d 0xd85002500240020)) (d 0x1c240300190018)) (d 0x15000500110010))),
    straight 0x41a47 0x5120300010000,straight 0x41c1f 0x5430700010000,straight 0x42045 0x43c0600010000,
    branch 0x42211 (s 3 (d 0x29872987370f000c) (d 0x7370800090008) (d 0xc298300090008)),
    branch 0x42658 (s 3 (d 0xc4c8000090008) (d 0x7610900090008) (s 0 (d 0x14000000110010) (d 0x14228700110010) (d 0x14000400110010))),
    straight 0x42a29 0x982098500010000,straight 0x42e07 0x4506450400010000,
    branch 0x43034 (s 2 (d 0x3c8600090008) (d 0x6108c00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x1c4f8200190018) (s 2 (s 3 (d 0x2d108700290028) (d 0x2c108100290028) (d 0x410ac002c0028)) (d 0x24000000210020) (d 0x24248700210020)) (d 0x4f86109c00190018)) (d 0x15000500110010))),
    straight 0x4342d 0x1302130300010000,straight 0x43657 0x40f8200010000,
    straight 0x43c08 0x1b831b8400010000,straight 0x43e0e 0x3e82000500040000,
    branch 0x44401 (s 2 (d 0x36090008) (d 0x6360900090008) (d 0xc2a8200090008)),
    branch 0x4483d (s 2 (s 3 (s 2 (d 0x10118500190018) (s 0 (d 0x24000400210020) (d 0x34065e2500210020) (d 0x25000000210020)) (d 0x1c118300190018)) (d 0x75e1500150010) (d 0x15078400110010)) (d 0xc050300090008) (d 0x30505000c0008)),
    straight 0x45215 0x40c0400010000,
    branch 0x4582e (s 2 (s 3 (d 0x15140400110010) (s 1 (d 0x1c000500190018) (d 0x1c328700190018) (d 0x1c000100190018)) (d 0x14140200110010)) (d 0x6038d00090008) (d 0xc090500090008)),
    straight 0x45a1a 0x41c8200010000,straight 0x46235 0x3402340500010000,
    branch 0x46459 (s 2 (s 3 (d 0x15500000110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x24398400210020) (d 0x39800da500210020) (s 3 (d 0x2d0d8700290028) (d 0x57140d8100290028) (d 0x2c000400290028))) (d 0x1c000100190018)) (d 0xd91000200140010)) (d 0x60d8d00090008) (d 0x2401000300090008)),
    branch 0x4660a (s 3 (d 0x5483548300042c0f) (d 0x2c0f548700090008) (d 0x2c0f000200090008)),
    loopAt 0x46e56 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x4d8d528700090008) (s 0 (d 0x4d95000400110010) (s 3 (d 0x4d9d000100190018) (d 0x3b020004001c0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0xc528300090008)),
    straight 0x4700c 0x3e073e0500010000,straight 0x47250 0x4058200010000,
    straight 0x47e3a 0x3485348000040000,straight 0x4883b 0x5303000500040000,
    straight 0x48e0d 0x4168200010000,straight 0x4a039 0x50b0500010000,straight 0x4a200 0x40c8200010000,
    straight 0x4a855 0x5882000500040000,straight 0x4aa54 0x5483548300040001,
    straight 0x4ac37 0x4410400010000,straight 0x4b232 0x5110500010000,straight 0x4b82a 0x43f8600010000,
    straight 0x4d213 0x5686568300010000,straight 0x4d41b 0x4158300010000,
    straight 0x4f810 0x4420500010000,straight 0x50824 0x4608600010000,
    branch 0x50c44 (s 3 (d 0x190319035f080008) (d 0x5f08190500090008) (d 0x200025f080008)),
    straight 0x50e3f 0x4288600010000,straight 0x51831 0x2e022e0500010000,
    straight 0x51a18 0x1185000500040000,
    branch 0x5262c (s 2 (d 0xc118500090008) (s 0 (d 0x793000400110010) (d 0x793340600110010) (d 0x14000000110010)) (d 0x78b000300090008)),
    straight 0x52e5c 0x4285428200010000,
    loopAt 0x58022 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6300500090008) (d 0x33002000c0008))]

private def lenses197 := library 197
  [8526752,8784800,8522655,8522657,8260512,8518560,9075488,8551198,8551202,8026912,9595679,9595681,
    8809244,8809252,8284956,8284964,7498527,7498529,10111775,10111777,8801062,8801050,8276774,8276762,
    6966047,6966049,10365728,8530727,8530713,6695712,10099484,10099492,9575206,9575194,7478054,7478042,
    6953756,6953764,10357534,10357538,9046823,9046809,7998247,7998233,6687518,6687522,10091292,
    10091300,9567014,9567002,7469862,7469850,6945564,6945572,10349344,8514343,8514329,6679328,10079007,
    10079009,8768294,8768282,8244006,8243994,6933279,6933281,9546527,9546529,8760092,8760100,8235804,
    8235812,7449375,7449377,9018144,8493854,8493858,7969568,10119902,10119906,9071334,9071322,8022758,
    8022746,6974174,6974178,10103526,10103514,6957798,6957786,10087142,10087130,6941414,6941402,
    10070750,10070754,9022182,9022170,7973606,7973594,6925022,6925026,9607840,8559260,8559268,7510688,
    10119845,10119835,9857702,9857690,7236262,7236250,6974117,6974107,10115750,10115738,6970022,
    6970010,10898080,8538775,8538793,6179488,10881692,10881700,9570967,9570985,7473815,7473833,6163100,
    6163108,10865312,8506007,8506025,6146720,10074790,10074778,6929062,6929050,10070693,10070683,
    9808550,9808538,7187110,7187098,6924965,6924955,9534112,8485532,8485540,7436960,10127964,10127972,
    9603686,9603674,7506534,7506522,6982236,6982244,10644060,10644068,9595480,9595496,7498328,7498344,
    6449756,6449764,10635878,10635866,10111576,10111592,6965848,6965864,6441574,6441562,10603110,
    10603098,10078808,10078824,6933080,6933096,6408806,6408794,10594908,10594916,9546328,9546344,
    7449176,7449192,6400604,6400612,10062428,10062436,9538150,9538138,7440998,7440986,6916700,6916708]

private def rules197 : List Rule :=
  [straight 0x20e 0x184018400050004,straight 0x40625 0x43b0600010000,
    branch 0x40a22 (s 3 (d 0xd2d0400090008) (d 0x1b0a2d0200090008) (d 0x1b0a000200090008)),
    straight 0x40c5f 0x41c8200010000,straight 0x4103b 0x45c8200010000,straight 0x41450 0x4570600010000,
    straight 0x41c00 0x4030400010000,
    branch 0x41e5e (s 3 (d 0xd468100090008) (d 0x70f8a00090008) (d 0xc468500090008)),
    straight 0x42030 0x4358700010000,
    branch 0x42221 (s 2 (d 0xc188500090008) (d 0x6038d00090008) (d 0x38f000300090008)),
    branch 0x4285c (s 2 (d 0xc0d8500090008) (d 0x60b8d00090008) (s 1 (d 0x14000100110010) (d 0xc06001500140010) (d 0x15000500110010))),
    branch 0x42e58 (s 2 (s 3 (d 0x8100300110010) (d 0x4a94000700110010) (d 0x4a93000200110010)) (d 0x6268400090008) (d 0x34a8c000c0008)),
    straight 0x43a34 0x5060300010000,
    branch 0x43e5a (s 3 (d 0x2f0a000400090008) (d 0x2f0a588500090008) (d 0x2f0a000200090008)),
    branch 0x4404a (s 2 (d 0x5f8800090008) (d 0x65f8800090008) (d 0xc3e0100090008)),
    branch 0x44e3c (s 2 (d 0x418f588200090008) (s 0 (d 0x4193000400110010) (d 0x155f8100110010) (d 0x14000000110010)) (d 0x418b000300090008)),
    straight 0x45046 0x5618500010000,
    branch 0x45845 (s 2 (s 3 (d 0x916378200110010) (d 0x910000700110010) (d 0x916000200110010)) (d 0xd1e0500090008) (d 0x90e000300090008)),
    straight 0x45e60 0x3e853e8200010000,straight 0x46010 0x4360300010000,
    straight 0x46451 0x42f8500010000,straight 0x46640 0x4528600010000,
    branch 0x4681d (s 2 (d 0xe02098a098f0008) (d 0x98f0e0500090008) (d 0x98f000300090008)),
    straight 0x4703a 0x4170400010000,straight 0x47608 0x4560200010000,straight 0x48033 0x5600100010000,
    straight 0x48c28 0x45b0000010000,straight 0x4a00a 0x6081000500040000,
    straight 0x4a232 0x2b062b0300010000,straight 0x4b017 0x4408200010000,
    straight 0x4bc0f 0x703000500040000,straight 0x4ca2f 0x4420200010000,
    branch 0x4cc06 (s 2 (s 3 (d 0x16170a0300110010) (d 0x2509000700110010) (s 0 (d 0x1d000000190018) (d 0x4707161e001c0018) (d 0x4700161800190018))) (d 0x6160800090008) (d 0x2505160800090008)),
    branch 0x4d214 (s 2 (s 3 (d 0x15598000110010) (d 0x72e0a00150010) (d 0x8598600110010)) (d 0x6108900090008) (d 0xc2e0400090008)),
    branch 0x4d61f (s 2 (d 0x4d862a0c000d0008) (d 0x62a0c00090008) (d 0x34d83000c0008)),
    branch 0x4d843 (s 3 (d 0xc598000090008) (d 0x72e0a00090008) (d 0xc598600090008)),
    straight 0x4e04c 0x4508300010000,straight 0x4ec48 0x1a04000500040000,
    straight 0x4ee42 0x3802000500040000,straight 0x4f255 0x55a0300010000,
    straight 0x4f620 0x45e8000010000,
    branch 0x4fa4f (s 2 (d 0xc460400090008) (d 0x6460200090008) (d 0xa8e0003000d0008)),
    straight 0x5002c 0x40a0300010000,straight 0x50459 0x4308500010000,straight 0x5064e 0x43a8200010000,
    straight 0x51227 0x4b044b0100010000,straight 0x51638 0x4048200010000,
    straight 0x54003 0x4370300010000,
    branch 0x54605 (s 3 (d 0xd200400090008) (s 1 (d 0x816000500110010) (d 0x816360000110010) (d 0x15000100110010)) (d 0x80e000200090008)),
    branch 0x54811 (s 3 (d 0x1b8c1f841b890008) (d 0x71b8c00090008) (d 0x1b890002000d0008))]

private def lenses199 := library 199
  [8788895,8788897,8264607,8264609,8780703,8780705,8256415,8256417,9067359,9067361,8805214,8805218,
    8280926,8280930,8018783,8018785,9841503,9841505,8792933,8792923,8268645,8268635,7220063,7220065,
    9837406,9837410,9050981,9050971,8002405,8002395,7215966,7215970,9829214,9829218,9042789,9042779,
    7994213,7994203,7207774,7207778,9825119,9825121,8776549,8776539,8252261,8252251,7203679,7203681,
    9026399,9026401,8764254,8764258,8239966,8239970,7977823,7977825,9861854,9861858,9075429,9075419,
    8026853,8026843,7240414,7240418,10377950,10377954,9067239,9067225,8018663,8018649,6707934,6707938,
    10365669,10365659,9841383,9841369,7219943,7219929,6695653,6695643,10349285,10349275,9824999,
    9824985,7203559,7203545,6679269,6679259,10336990,10336994,9026279,9026265,7977703,7977689,6666974,
    6666978,9804510,9804514,9018085,9018075,7969509,7969499,7183070,7183074,9345693,9345699,7772829,
    7772835,10386079,10386081,9861797,9861787,8813223,8813209,8288935,8288921,7240357,7240347,6716063,
    6716065,10377893,10377883,9853607,9853593,7232167,7232153,6707877,6707867,10893981,10893987,
    9321111,9321129,7748247,7748265,6175389,6175395,10361511,10361497,6691495,6691481,10353319,
    10353305,6683303,6683289,10869405,10869411,9296535,9296553,7723671,7723689,6150813,6150819,
    10336933,10336923,9812647,9812633,7191207,7191193,6666917,6666907,10328735,10328737,9804453,
    9804443,8755879,8755865,8231591,8231577,7183013,7183003,6658719,6658721,9271965,9271971,7699101,
    7699107,10132063,10132065,8821350,8821338,8297062,8297050,6986335,6986337,10906207,10906209,
    8809047,8809065,8284759,8284777,6187615,6187617,10885722,10099305,6953559,6167142,10877530,
    10091113,6945367,6158950]

private def rules199 : List Rule :=
  [straight 0x40858 0x2806280400010000,
    branch 0x40c13 (s 3 (d 0x408f4f8300090008) (s 1 (d 0x4091000500110010) (d 0xf0b8700110010) (d 0x140b8000110010)) (d 0x40894f8400090008)),
    straight 0x41234 0x42f8400010000,
    branch 0x4143b (s 2 (d 0x1d8e308400090008) (s 0 (d 0x1d96000400110010) (s 3 (d 0x1d9e000100190018) (d 0x1d9e588400190018) (d 0x16588200190018)) (d 0x14000000110010)) (d 0x1d8e000300090008)),
    straight 0x41a20 0x905000500040000,straight 0x41c14 0x4300400010000,
    straight 0x41e2a 0x5510100010000,straight 0x42606 0x5350700010000,
    straight 0x42c32 0x2e85000500040000,straight 0x4302f 0x5400200010000,
    straight 0x43647 0x2a85000500040000,
    branch 0x43c21 (s 2 (s 3 (d 0x41970b0200110010) (d 0xb04419000110010) (d 0x4e8a000200140010)) (d 0x6418e00090008) (d 0xc4e8500090008)),
    straight 0x43e56 0x6404640300010000,
    branch 0x4400d (s 2 (d 0xc118500090008) (d 0x6048d00090008) (d 0x1181048d00090008)),
    straight 0x4421e 0x5420700010000,straight 0x44a35 0x4800000500040000,
    straight 0x44e5f 0x505050200040000,straight 0x4540f 0x43b8600010000,
    straight 0x4565a 0x4703470400010000,straight 0x4584b 0x4160200010000,
    straight 0x45e18 0x4518500010000,
    branch 0x46645 (s 2 (d 0xc110500090008) (d 0x6070d00090008) (d 0x1101000300090008)),
    straight 0x46809 0x5340500010000,straight 0x46a25 0x4538500010000,straight 0x46e4d 0x5618200010000,
    branch 0x4743c (s 3 (d 0x498000043e8c0008) (d 0x3e8e498400090008) (d 0x3e8e000200090008)),
    branch 0x4783a (s 2 (d 0xc098300090008) (d 0xc098500090008) (d 0x4e0b000300090008)),
    branch 0x47e48 (s 3 (d 0x4c8b0c8500090008) (s 1 (d 0x4c93000500110010) (s 2 (d 0x4c9b000000190018) (d 0x1700054c9c0018) (d 0x4c9b290600190018)) (d 0x15000100110010)) (d 0xc0c8300090008)),
    straight 0x48838 0x4100400010000,straight 0x48a33 0x5108500010000,
    straight 0x48e1b 0x2f022f0000010000,straight 0x49a37 0x4638200010000,
    straight 0x49e2e 0x40f0200010000,
    branch 0x4a24c (s 2 (d 0x59091a04000d0008) (d 0x6590d00090008) (d 0x59090003000d0008)),
    branch 0x4b004 (s 3 (s 2 (d 0x14110500110010) (d 0x1102000600110010) (d 0x3110100140010)) (d 0xc070200090008) (d 0x704000200090008)),
    straight 0x4b42b 0x4398200010000,straight 0x4b85d 0x82008200040000,
    straight 0x4ba5c 0x107010500050000,straight 0x4d027 0x5150500010000,
    straight 0x4e21f 0x45a8200010000,straight 0x4f651 0x4620400010000,
    straight 0x4f82c 0x1304000500040000,straight 0x4fc15 0x4438000010000,
    straight 0x4fe3f 0x5484548100010000,straight 0x5180a 0x4288500010000,
    straight 0x51e44 0x5060300010000,straight 0x52a16 0x2683000500040000,
    branch 0x5324f (s 2 (d 0xc4f0400090008) (d 0x60a0c00090008) (d 0x4f020a0e000c0008)),
    branch 0x56449 (s 2 (d 0xc490100090008) (d 0x3608490500090008) (d 0x360e000300090008)),
    straight 0x5660e 0x4200200010000]

private def lenses211 := library 211
  [9591647,9591649,8805212,8805220,8280924,8280932,7494495,7494497,9849695,9849697,8801125,8801115,
    8276837,8276827,7228255,7228257,9837404,9837412,9575269,9575259,7478117,7478107,7215964,7215972,
    9829212,9829220,9567077,9567067,7469925,7469915,7207772,7207780,9816927,9816929,8768357,8768347,
    8244069,8244059,7195487,7195489,9550687,9550689,8764252,8764260,8239964,8239972,7453535,7453537,
    9337629,9337635,7764765,7764771,10369821,10369827,9321255,9321241,7748391,7748377,6699805,6699811,
    10345245,10345251,9296679,9296665,7723815,7723801,6675229,6675235,9280285,9280291,7707421,7707427,
    9345760,8559325,8559331,7772896,9865951,9865953,8817381,8817371,8293093,8293083,7244511,7244513,
    9861852,9861860,9599717,9599707,7502565,7502555,7240412,7240420,10640095,10640097,10377948,
    10377956,9591527,9591513,8805080,8805096,8280792,8280808,7494375,7494361,6707932,6707940,6445791,
    6445793,10373861,10373851,9849575,9849561,7228135,7228121,6703845,6703835,10894048,8534743,8534761,
    6175456,10623717,10623707,9837272,9837288,7215832,7215848,6429413,6429403,10881757,10881763,
    9308887,9308905,7736023,7736041,6163165,6163171,10615525,10615515,9829080,9829096,7207640,7207656,
    6421221,6421211,10869472,8510167,8510185,6150880,10341093,10341083,9816807,9816793,7195367,7195353,
    6671077,6671067,10599135,10599137,10336988,10336996,9550567,9550553,8764120,8764136,8239832,
    8239848,7453415,7453401,6666972,6666980,6404831,6404833,9804508,9804516,9542373,9542363,7445221,
    7445211,7183068,7183076,9800415,9800417,8751845,8751835,8227557,8227547,7178975,7178977,9272032,
    8485597,8485603,7699168,10394208,8559207,8559193,6724192,10910304,8550999,8551017,6191712,10881625,
    10357353,6687319,6163047,10385959,10385945,6715943,6715929,10328615,10328601,6658599,6658585]

private def rules211 : List Rule :=
  [straight 0x4025d 0x4620600010000,straight 0x4064a 0x4428600010000,
    straight 0x40830 0x786078400010000,
    branch 0x40a5e (s 2 (d 0x2c0d4981000c0008) (d 0x2c0f498500090008) (d 0x2c0f000300090008)),
    straight 0x40e2b 0x4702470500010000,
    branch 0x41835 (s 2 (d 0xe8d0000000c0008) (d 0x60e8d00090008) (d 0xa050e8d00090008)),
    straight 0x41c0f 0x6705670200050000,straight 0x41e0e 0x6687668700040001,
    straight 0x4284d 0x4248700010000,
    branch 0x42c58 (s 2 (s 3 (s 2 (s 3 (d 0x2265b0100210020) (d 0x255b0500210020) (d 0x226000200210020)) (d 0x5811000600190018) (d 0x21e2e8500190018)) (d 0x7021400150010) (d 0x143b8300110010)) (d 0x6580200090008) (d 0x20e000300090008)),
    branch 0x42e25 (s 3 (d 0x2e8f5b0100090008) (d 0x2e8f5b0500090008) (d 0x2e8f000200090008)),
    straight 0x4301e 0x5c815c8400040000,
    branch 0x43659 (s 2 (d 0xd008300090008) (s 0 (d 0xe000400110010) (s 3 (d 0x1d2d8400190018) (s 1 (d 0x1e000600210020) (d 0x1e000200210020) (d 0x24488000210020)) (d 0x162d8100190018)) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0xb598116930010) (d 0x15000500110010))),
    straight 0x43867 0x5370500010000,
    loopAt 0x43c18 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0xd3d8300090008) (s 0 (d 0x4816000400110010) (s 3 (d 0x481e000100190018) (d 0x481e3e0000190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x480e000300090008)),
    straight 0x43e54 0x5348200010000,
    branch 0x44024 (s 2 (d 0x6806680600001c89) (d 0x61c8d00090008) (d 0x31c8c000c0008)),
    straight 0x44462 0x3386338300010000,straight 0x44820 0x2004000500040000,
    straight 0x44a17 0x2703000500040000,straight 0x45040 0x1285000500040000,
    branch 0x4522e (s 2 (d 0x1f0b698400090008) (d 0x1f0b698100090008) (d 0x698769870003000c)),
    straight 0x4543d 0x2d82000500040000,straight 0x45607 0x5528400010000,
    straight 0x45a39 0x4503450400010000,straight 0x45c29 0x1982000500040000,
    straight 0x46e4b 0x3283328600010000,straight 0x4722d 0x4288200010000,
    straight 0x47456 0x5110500010000,straight 0x4763b 0x6382638300010000,
    straight 0x47a2a 0x4500500010000,straight 0x48028 0x40f0200010000,
    branch 0x48c5f (s 2 (d 0x440e4c0200090008) (s 0 (d 0x4410000400110010) (d 0x141b0100110010) (d 0x14000000110010)) (d 0x34408000c0008)),
    branch 0x49403 (s 3 (d 0x4e84498900090008) (d 0x7498900090008) (s 0 (d 0x14000000110010) (d 0x5e03001500140010) (d 0x14000400110010))),
    straight 0x49637 0x5460700010000,straight 0x4a665 0x4510200010000,
    branch 0x4a81f (s 3 (d 0xc1a8300090008) (d 0x570b1a8500090008) (d 0x570b000200090008)),
    straight 0x4b21b 0x4100400010000,
    branch 0x4bc05 (s 2 (d 0x368d0000000c0008) (d 0x6368d00090008) (d 0xc100500090008)),
    branch 0x4ca53 (s 2 (s 3 (d 0x4c83389500110010) (d 0x7389500150010) (d 0x4089000200110010)) (d 0xd408500090008) (s 1 (d 0x14000100110010) (d 0x14290000110010) (d 0x15000500110010))),
    branch 0x4d81c (s 3 (s 2 (s 3 (d 0x58195b0100190018) (d 0x1c5b0500190018) (d 0x23b9700190018)) (d 0x5811000600140010) (d 0x142e8500110010)) (d 0x7580e00090008) (d 0xd3b8300090008)),
    straight 0x4e222 0x4378300010000,straight 0x4e846 0x2586258700010000,
    straight 0x4ec01 0x6283000500040000,straight 0x4f616 0xd05000500040000,
    straight 0x4fa3a 0x5180500010000,straight 0x50a21 0x41a0200010000,
    branch 0x50c14 (s 3 (s 2 (d 0x4897278700110010) (d 0x4891000600140010) (d 0x14278300110010)) (d 0x488f530300090008) (d 0x488f000200090008)),
    straight 0x53a2c 0x4e814e8400050000,straight 0x53c0c 0x5068300010000,
    straight 0x54604 0x4008300010000,straight 0x54e36 0x5b015b0400040000,
    straight 0x5644e 0x41d8200010000,
    loopAt 0x5a45d ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6618600090008) (d 0x6183000300090008))]

private def lenses223 := library 223
  [8805279,8805281,8280991,8280993,9321373,9321379,7748509,7748515,9837471,9837473,8788901,8788891,
    8264613,8264603,7216031,7216033,9829279,9829281,8780709,8780699,8256421,8256411,7207839,7207841,
    9296797,9296803,7723933,7723939,8764319,8764321,8240031,8240033,9075551,9075553,8813406,8813410,
    8289118,8289122,8026975,8026977,9333597,9333603,7760733,7760739,9853790,9853794,9067365,9067355,
    8018789,8018779,7232350,7232354,10107741,10107747,9321318,9321306,7748454,7748442,6962013,6962019,
    10365791,10365793,9841509,9841499,8792935,8792921,8268647,8268633,7220069,7220059,6695775,6695777,
    10361694,10361698,9050983,9050969,8002407,8002393,6691678,6691682,10353502,10353506,9042791,
    9042777,7994215,7994201,6683486,6683490,10349407,10349409,9825125,9825115,8776551,8776537,8252263,
    8252249,7203685,7203675,6679391,6679393,10083165,10083171,9296742,9296730,7723878,7723866,6937437,
    6937443,9812830,9812834,9026405,9026395,7977829,7977819,7191390,7191394,9284445,9284451,7711581,
    7711587,9018207,9018209,8756062,8756066,8231774,8231778,7969631,7969633,8825567,8825569,8301279,
    8301281,10386142,10386146,9075431,9075417,8026855,8026841,6716126,6716130,10365671,10365657,
    6695655,6695641,11147999,11148001,8788694,8788714,8264406,8264426,5905119,5905121,11139807,
    11139809,8780502,8780522,8256214,8256234,5896927,5896929,10349287,10349273,6679271,6679257,
    10328798,10328802,9018087,9018073,7969511,7969497,6658782,6658786,8743647,8743649,8219359,8219361,
    10386085,10386075,9861799,9861785,7240359,7240345,6716069,6716059,10377895,10377881,6707879,
    6707865,10336935,10336921,6666919,6666905,10328741,10328731,9804455,9804441,7183015,7183001,
    6658725,6658715,10132069,10132059,9869926,9869914,7248486,7248474,6986341,6986331,10906213,
    10906203,9857623,9857641,7236183,7236201,6187621,6187611,10902106,10115689,6969943,6183526,
    10861146,10074729,6928983,6142566]

private def rules223 : List Rule :=
  [straight 0x40415 0x5488500010000,
    branch 0x4065c (s 2 (d 0x5c892c84000c0008) (d 0x65c8900090008) (d 0x5c8e0003000d0008)),
    straight 0x40a21 0x2b822b8500010000,
    branch 0x41612 (s 2 (d 0xc188300090008) (d 0x6680800090008) (s 1 (d 0x14000100110010) (d 0x4380681000110010) (d 0x15000500110010))),
    straight 0x41845 0x4240200010000,straight 0x41a3e 0x46b0200010000,
    straight 0x41e4f 0x4287428500010000,straight 0x42250 0x4640000010000,
    straight 0x4240b 0x46e0400010000,straight 0x42a02 0x5410700010000,straight 0x42e5e 0x4008200010000,
    branch 0x43261 (s 2 (s 3 (s 2 (d 0x1d6d0300190018) (d 0x1c6d0700190018) (d 0x3081d00190018)) (d 0x14068300110010) (d 0x815000200140010)) (d 0x6080d00090008) (s 1 (d 0x14000100110010) (d 0x14020000110010) (d 0x15000500110010))),
    straight 0x43658 0x53d0500010000,straight 0x43a4b 0x2005200200040000,
    branch 0x43e3d (s 2 (d 0x39023588000c0008) (d 0x6358800090008) (d 0x3905358800090008)),
    straight 0x44205 0x53f0500010000,
    branch 0x44424 (s 3 (s 2 (d 0x14640000110010) (d 0x1c17640400110010) (d 0x31c1600140010)) (s 1 (d 0x1c17000500110010) (d 0xf2b0700110010) (d 0x15000100110010)) (d 0xc280400090008)),
    straight 0x44668 0x4508500010000,straight 0x44c59 0x2182218500010000,
    branch 0x44e28 (s 2 (s 3 (d 0x146d8200110010) (d 0xe166d8600110010) (d 0x60d000200110010)) (d 0x60e0900090008) (s 1 (d 0x14000100110010) (s 3 (d 0x1c148700190018) (s 2 (d 0x2e81002500240020) (d 0x24000000210020) (s 0 (d 0x2c000700290028) (d 0x3002300290028) (d 0x5d850012002c0028))) (d 0x14800013001d0018)) (d 0x15000500110010))),
    branch 0x45027 (s 3 (d 0x1010300090008) (d 0x70d8800090008) (d 0x104000200090008)),
    straight 0x4543a 0x3e033e0400010000,
    branch 0x46033 (s 2 (d 0x538b388400090008) (s 0 (d 0x5393000400110010) (d 0x5393668100110010) (d 0x14000000110010)) (d 0x538b000300090008)),
    straight 0x4645d 0x2b04000500040000,straight 0x46a55 0x4500400010000,
    branch 0x4766a (s 2 (d 0xc3c8500090008) (d 0x1d8e3c8200090008) (d 0x1d8e000300090008)),
    branch 0x47a1f (s 2 (s 3 (d 0x155f8500110010) (d 0x73c1000150010) (d 0x5f833c1100110010)) (d 0x63c0900090008) (s 1 (d 0x14000100110010) (s 3 (d 0x1c028700190018) (s 2 (d 0xa81002500240020) (d 0x24000000210020) (s 0 (d 0x2c000700290028) (d 0x33c2900290028) (d 0x3c296b02002c0028))) (s 0 (d 0x33c2100210020) (d 0x24100200210020) (d 0x10043c2100210020))) (d 0x15000500110010))),
    straight 0x4886e 0x4368500010000,straight 0x48a0c 0x53c8500010000,straight 0x49469 0x45d0300010000,
    branch 0x4961d (s 2 (d 0x1b01178d00090008) (d 0xc1b0500090008) (d 0x178f0003000d0008)),
    straight 0x4a011 0x6385000500040000,straight 0x4a267 0x4668200010000,
    branch 0x4b01b (s 3 (s 2 (s 3 (s 2 (d 0x24690500210020) (d 0x623a000210020) (d 0x19690300210020)) (d 0x72398001c0018) (d 0x1d0c0400190018)) (s 0 (d 0x1c100100190018) (d 0x1c100700190018) (d 0x1c000000190018)) (d 0x282239000110010)) (d 0x7238d00090008) (d 0xd0a8500090008)),
    branch 0x4b226 (s 3 (d 0xc5b0600090008) (d 0x72a0800090008) (d 0xd5b0200090008)),
    straight 0x4bc17 0x4050300010000,
    branch 0x4cc6b (s 3 (d 0x6d82000d000c0008) (d 0xc6d8600090008) (s 0 (d 0x14000000110010) (d 0x14588000110010) (d 0x14000400110010))),
    straight 0x4d023 0x4502000500040000,
    branch 0x4d43b (s 3 (d 0xc2d8300090008) (d 0x73b0800090008) (d 0x2d84000200090008)),
    straight 0x4d666 0x585058200040000,straight 0x4dc44 0x1a031a0400040000,
    straight 0x4de65 0x54a0700010000,straight 0x4ec4a 0x6205620000050000,
    straight 0x4f051 0x46c0000010000,straight 0x4f46f 0x44e0300010000,
    straight 0x4f652 0x1f85000500040000,straight 0x4fc19 0x5010300010000,
    branch 0x50432 (s 3 (d 0xc5f8500090008) (d 0x7220800090008) (d 0x5f830002220f0008)),
    straight 0x50603 0x4618500010000,
    branch 0x51435 (s 3 (s 2 (d 0x2c84421300110010) (d 0x4213000600140010) (d 0x3421400150010)) (d 0xc5c8300090008) (d 0x5c87000d000c0008)),
    straight 0x51a64 0x3902390000010000,
    branch 0x5200f (s 3 (d 0x528b4e0300090008) (d 0x528b4e0700090008) (d 0x2528b000c0008)),
    straight 0x5420d 0x46d0300010000,
    branch 0x54a2a (s 3 (d 0xd258500090008) (d 0x72c0d00090008) (d 0x2583000d000c0008)),
    straight 0x55830 0x5184518300010000,
    branch 0x57622 (s 2 (s 3 (d 0x14258500110010) (d 0x2c0d000700110010) (d 0x14258300110010)) (d 0x6340800090008) (s 1 (d 0x14000100110010) (d 0x14610200110010) (d 0x15000500110010)))]

private def lenses227 := library 227
  [8788960,8526815,8526817,8264672,8784863,8784865,8260575,8260577,8780768,8518623,8518625,8256480,
    9337696,8551261,8551267,7764832,10369888,8534887,8534873,6699872,10357597,10357603,9309031,9309017,
    7736167,7736153,6687581,6687587,10345312,8510311,8510297,6675296,9280352,8493917,8493923,7707488,
    8821535,8821537,8297247,8297249,9861917,9861923,9337637,9337627,7764773,7764763,7240477,7240483,
    10378013,10378019,9329447,9329433,7756583,7756569,6707997,6708003,10369829,10369819,9845543,
    9845529,7224103,7224089,6699813,6699803,10885919,10885921,8788759,8788777,8264471,8264489,6167327,
    6167329,10877727,10877729,8780567,8780585,8256279,8256297,6159135,6159137,10345253,10345243,
    9820967,9820953,7199527,7199513,6675237,6675227,10337053,10337059,9288487,9288473,7715623,7715609,
    6667037,6667043,9804573,9804579,9280293,9280283,7707429,7707419,7183133,7183139,8747807,8747809,
    8223519,8223521,9870048,9607901,9607907,9345756,9345764,8559333,8559323,7772892,7772900,7510749,
    7510755,7248608,10902240,8542935,8542953,6183648,10898141,10898147,9325271,9325289,7752407,7752425,
    6179549,6179555,10894044,10894052,9583319,9583337,7486167,7486185,6175452,6175460,10881765,
    10881755,9833175,9833193,7211735,7211753,6163173,6163163,10869468,10869476,9558743,9558761,7461591,
    7461609,6150876,6150884,10865373,10865379,9292503,9292521,7719639,7719657,6146781,6146787,10861280,
    8501975,8501993,6142688,9796320,9534173,9534179,9272028,9272036,8485605,8485595,7699164,7699172,
    7437021,7437027,7174880,10656351,10656353,10394204,10394212,9607783,9607769,8821336,8821352,
    8297048,8297064,7510631,7510617,6724188,6724196,6462047,6462049,10914399,10914401,8817239,8817257,
    8292951,8292969,6195807,6195809,10910300,10910308,9599575,9599593,7502423,7502441,6191708,6191716,
    10898009,10373737,6703703,6179431,10885720,10623593,6429271,6167144,10877528,10615401,6421079,
    6158952,10865241,10340969,6670935,6146663]

private def rules227 : List Rule :=
  [straight 0x4020f 0x4038200010000,
    branch 0x4041a (s 2 (d 0xc660200090008) (d 0x6700b00090008) (d 0xd660600090008)),
    straight 0x4085e 0x4308400010000,
    branch 0x40c48 (s 2 (s 3 (s 2 (s 3 (d 0x24308400210020) (d 0x76aa200210020) (d 0x6aa7000200210020)) (d 0x6a9f220500190018) (d 0x1c220300190018)) (d 0x14708400110010) (s 0 (d 0x1c570300190018) (s 2 (d 0x24118200210020) (d 0x36aa200210020) (s 1 (d 0x2d000200290028) (d 0x2d3a0700290028) (d 0x6aaf3a0300290028))) (d 0x10000400190018))) (d 0x66a8a00090008) (d 0x36a8f000c0008)),
    straight 0x40e4b 0x1382000500040000,straight 0x41826 0x4710500010000,
    straight 0x41a71 0x4648600010000,
    branch 0x41c16 (s 2 (d 0x180e178600090008) (d 0x6180c00090008) (d 0x180e000300090008)),
    branch 0x41e01 (s 3 (d 0xc3e0400090008) (d 0x58a3e0200090008) (d 0x2058a000c0008)),
    branch 0x42469 (s 3 (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x34168200310030) (d 0x36aa000600310030) (d 0x306b500310030)) (d 0x2d250500290028) (d 0x36a2250300290028)) (d 0x606a400210020) (d 0x24678300210020)) (d 0x3692000700190018) (d 0x2069d00190018)) (d 0x14688600110010) (d 0x14688200110010)) (d 0x7068c00090008) (s 0 (d 0x14000000110010) (s 2 (d 0x5001200190018) (s 3 (d 0x6a1688400240020) (d 0x24000100210020) (s 1 (d 0x2c000600290028) (d 0x2002200290028) (s 2 (d 0x34000300310030) (d 0x3202003500340030) (d 0x3205002a00310030)))) (d 0x125407001c0018)) (d 0x14000400110010))),
    straight 0x4281f 0x51d8700010000,straight 0x42a64 0x4500500010000,
    straight 0x42c0e 0x2c84000500040000,straight 0x43033 0x3987398200010000,
    straight 0x43402 0x6202000500040000,straight 0x43c25 0x44c8200010000,
    straight 0x4403f 0x50a8500010000,straight 0x44451 0x41d0300010000,straight 0x4485c 0x5598500010000,
    straight 0x44a1e 0x4510500010000,straight 0x45213 0x5d075d0600010000,
    straight 0x46036 0x43b8200010000,straight 0x46618 0x4468300010000,straight 0x46854 0x43a0600010000,
    straight 0x46c30 0x44e8500010000,straight 0x47463 0x41e0300010000,
    branch 0x47e20 (s 2 (d 0x560400090008) (d 0x6078d00090008) (d 0x5601000300090008)),
    branch 0x49607 (s 2 (d 0x250f168200090008) (s 0 (d 0x2517000400110010) (d 0x141f8700110010) (d 0x14000000110010)) (d 0x250f0003000d0008)),
    straight 0x49c50 0x40d0200010000,straight 0x4a04e 0x50f0300010000,straight 0x4a222 0x5158700010000,
    straight 0x4a668 0x3c85000500040000,straight 0x4a834 0x44b0500010000,
    straight 0x4b25d 0x4904490300010000,straight 0x4b439 0x41c8700010000,
    straight 0x4b824 0x4518000010000,straight 0x4bc04 0x41c0400010000,straight 0x4c023 0x55e0700010000,
    straight 0x4c63a 0x5198700010000,
    branch 0x4ce70 (s 2 (d 0x218e0000218c0008) (d 0xc668500090008) (d 0x6681218e000d0008)),
    branch 0x4d053 (s 3 (s 2 (s 3 (d 0x369a5785369d0018) (s 1 (d 0x24000500210020) (s 2 (d 0x36a83d8500290028) (d 0x3d80111a36aa0028) (d 0x636aa002d0028)) (d 0x24000100210020)) (d 0x2369d00190018)) (d 0x3695000600140010) (d 0x15110400110010)) (d 0x7368d00090008) (s 0 (d 0x14000000110010) (d 0x14550700110010) (d 0x14000400110010))),
    straight 0x4e20d 0x6f01000500040000,
    branch 0x4e667 (s 3 (d 0xd600200090008) (d 0x7258800090008) (d 0xc600600090008)),
    straight 0x4ee41 0x4238200010000,straight 0x4f26a 0x5048500010000,straight 0x4f412 0x40e8500010000,
    straight 0x4fe15 0x4d024d0500010000,
    branch 0x50c59 (s 2 (s 3 (s 2 (d 0x5340500190018) (d 0x72120006001d0018) (d 0x33d9d00190018)) (d 0x22843d9500110010) (d 0x3d90228200110010)) (d 0xc720500090008) (s 1 (d 0x14000100110010) (s 3 (d 0x1c110300190018) (s 2 (s 3 (d 0x36813dac002d0028) (d 0x230001002c0028) (d 0x3684002300290028)) (d 0x24000000210020) (d 0x680001b00250020)) (s 0 (d 0x33da100210020) (d 0x24388600210020) (d 0x38823da500210020))) (d 0x15000500110010))),
    straight 0x52235 0x4568500010000,straight 0x53606 0x6082000500040000,
    loopAt 0x5446c ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x2881000500090008) (s 0 (d 0x1416000400110010) (s 3 (d 0x1c360700190018) (d 0x36000004141e0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x140e000300090008)),
    straight 0x5545a 0x3183318100010000,straight 0x55c52 0x4a834a8400010000,
    branch 0x57a0c (s 2 (d 0xc130300090008) (d 0x66b8800090008) (d 0x6b8f000300090008)),
    straight 0x58060 0x6600660200010000,straight 0x58814 0x2d832d8100010000,
    branch 0x5a029 (s 2 (s 3 (d 0x15308400110010) (d 0x7093000700110010) (s 0 (d 0x1d000000190018) (d 0x102a0100190018) (d 0x10000400190018))) (d 0x6220500090008) (d 0xc220300090008)),
    loopAt 0x5c40f ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6028200090008) (d 0x285000300090008))]

private def lenses229 := library 229
  [8530912,9047008,8522718,8522722,7998432,8514528,9067422,9067426,8018846,8018850,9587615,9587617,
    8801180,8801188,8276892,8276900,7490463,7490465,9841566,9841570,9055141,9055131,8006565,8006555,
    7220126,7220130,9575324,9575332,7478172,7478180,9567132,9567140,7469980,7469988,9825182,9825186,
    9038757,9038747,7990181,7990171,7203742,7203746,9554847,9554849,8768412,8768420,8244124,8244132,
    7457695,7457697,9026462,9026466,7977886,7977890,9083680,8559390,8559394,8035104,10124064,8551206,
    8551194,6978336,10382112,8547111,8547097,6712096,10890016,8530711,8530729,6171424,10881822,
    10881826,10357542,10357530,10095399,10095385,9046807,9046825,7998231,7998249,6949671,6949657,
    6687526,6687514,6163230,6163234,10873632,8514327,8514345,6155040,10332960,8497959,8497945,6662944,
    10066720,8493862,8493850,6920992,9009952,8485662,8485666,7961376,9087710,9087714,8039134,8039138,
    10119910,10119898,6974182,6974170,11152094,11152098,9054934,9054954,8006358,8006378,5909214,
    5909218,11135710,11135714,9038550,9038570,7989974,7989994,5892830,5892834,10070758,10070746,
    6925030,6925018,9005790,9005794,7957214,7957218,9874078,9874082,9087653,9087643,8039077,8039067,
    7252638,7252642,10652319,10652321,10390172,10390180,9603751,9603737,8817304,8817320,8293016,
    8293032,7506599,7506585,6720156,6720164,6458015,6458017,10648220,10648228,9599640,9599656,7502488,
    7502504,6453916,6453924,11164318,11164322,9067158,9067178,8018582,8018602,5921438,5921442,10635943,
    10635929,10373784,10373800,6703768,6703784,6441639,6441625,11152027,9841322,7219862,5909157,
    10623640,10623656,6429336,6429352,10615448,10615464,6421144,6421160,11135643,9824938,7203478,
    5892773,10603175,10603161,10341016,10341032,6671000,6671016,6408871,6408857,10590876,10590884,
    9542296,9542312,7445144,7445160,6396572,6396580,10586783,10586785,10324636,10324644,9538215,
    9538201,8751768,8751784,8227480,8227496,7441063,7441049,6654620,6654628,6392479,6392481]

private def rules229 : List Rule :=
  [straight 0x26b 0x205020500050004,straight 0x40425 0x52e8400010000,straight 0x40815 0x4378300010000,
    straight 0x40a40 0x6582658000010000,straight 0x40c6e 0x42c0200010000,
    straight 0x41227 0x5087508200010000,
    branch 0x41e47 (s 3 (d 0x6c0d000400090008) (d 0xc4c0200090008) (d 0x6c0d000200090008)),
    straight 0x42236 0x1703170100010000,straight 0x4283d 0x5f045f0300010000,
    branch 0x42a04 (s 3 (d 0x4100410000040001) (d 0x340e410400090008) (d 0x2340e000c0008)),
    straight 0x42c6d 0x3807380500010000,
    branch 0x43235 (s 3 (d 0x17030001000c0008) (d 0x7120900090008) (d 0x1704000200090008)),
    straight 0x43c6a 0x1685168200040000,straight 0x43e63 0x1e82000500040000,
    straight 0x4422e 0x54a0300010000,straight 0x44450 0x4628600010000,straight 0x4462f 0x4708500010000,
    straight 0x44a02 0x2885288400040000,straight 0x44c3a 0x42b8500010000,
    straight 0x44e09 0x4590300010000,straight 0x4606c 0x1183118400010000,
    straight 0x46839 0x3882000500040000,straight 0x46a19 0x486048300010000,
    straight 0x46c11 0xe84000500040000,straight 0x47234 0x4390300010000,
    straight 0x47426 0x41d0200010000,straight 0x47a14 0x6e80000500040000,
    branch 0x47c37 (s 2 (s 3 (d 0x5a03129100110010) (d 0x7129400140010) (d 0x1291000200140010)) (d 0xc550300090008) (d 0x5507128900090008)),
    straight 0x48005 0x46a0500010000,straight 0x48265 0x4586458300010000,
    branch 0x48e0f (s 2 (d 0x9034e8c00090008) (d 0x64e8c00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x2087001d001c0018) (d 0x20814e9c00190018)) (d 0x14720600110010))),
    branch 0x49666 (s 2 (s 3 (d 0x3587358700040001) (d 0x4289000700110010) (d 0x15358300110010)) (d 0x6428200090008) (d 0x4284000d000c0008)),
    branch 0x4a022 (s 2 (d 0x5c8c5082000c0008) (d 0x65c8c00090008) (d 0x50850003000d0008)),
    branch 0x4a64a (s 3 (d 0x5b8c6684000c0008) (d 0x75b8c00090008) (d 0x5b89000200090008)),
    branch 0x4bc5f (s 2 (d 0x36093e0500090008) (s 0 (d 0x3617000400110010) (d 0x3617268100110010) (d 0x14000000110010)) (d 0x360f000300090008)),
    straight 0x4be5e 0x3587358700040001,straight 0x4c072 0x1f02000500040000,
    straight 0x4c61f 0x4248300010000,
    branch 0x4ca41 (s 3 (d 0xc4f8300090008) (d 0x7618a00090008) (s 0 (d 0x14000000110010) (d 0x15288700110010) (d 0x14000400110010))),
    straight 0x4cc4b 0x2405000500040000,straight 0x4ce64 0x55e8200010000,
    straight 0x4d41e 0xf030f0400040000,straight 0x4d600 0x4008200010000,
    straight 0x4d830 0x4050200010000,straight 0x4da16 0x5338300010000,straight 0x4dc06 0x5280300010000,
    branch 0x4de44 (s 3 (d 0xc458600090008) (d 0x7490900090008) (d 0xc458200090008)),
    branch 0x4e460 (s 2 (s 3 (d 0x2d93470600110010) (d 0x72d9200150010) (d 0x15470200110010)) (d 0xc498300090008) (d 0x2d8b000300090008)),
    branch 0x50267 (s 3 (d 0xd380500090008) (d 0x74a8e00090008) (d 0xc380300090008)),
    branch 0x5221b (s 2 (s 3 (d 0x1613458600110010) (d 0x1613000700110010) (d 0x1613000200110010)) (d 0xc490300090008) (d 0x4905160900090008)),
    straight 0x53653 0x4682000500040000,
    branch 0x53a33 (s 2 (s 3 (d 0x14720500110010) (d 0x7196000700110010) (s 0 (d 0x1d000000190018) (d 0x1c438100190018) (d 0x10000400190018))) (d 0x6718900090008) (d 0x3718e000c0008)),
    straight 0x5426f 0x4680500010000,straight 0x55c3e 0x1382138500010000,
    straight 0x56448 0x4500700010000,straight 0x56c23 0x45a8200010000,
    branch 0x56e21 (s 2 (d 0x5d05640d64080008) (d 0xc5d0200090008) (d 0x640d000300090008)),
    straight 0x59454 0x5158500010000]

private def lenses233 := library 233
  [9055200,8530910,8530914,8006624,9047006,9047010,7998430,7998434,9038816,8514526,8514530,7990240,
    8809376,8547231,8547233,8285088,10099616,8526758,8526746,6953888,10095519,10095521,8784806,8784794,
    8260518,8260506,6949791,6949793,10091424,8518566,8518554,6945696,8760224,8498079,8498081,8235936,
    8555360,10619744,8522584,8522600,6425440,8489824,9083678,9083682,8035102,8035106,9866016,9603869,
    9603875,9341724,9341732,8555301,8555291,7768860,7768868,7506717,7506723,7244576,10124062,10124066,
    9075494,9075482,8026918,8026906,6978334,6978338,10382110,10382114,9071399,9071385,8022823,8022809,
    6712094,6712098,10640160,8543000,8543016,6445856,10636061,10636067,9325336,9325352,7752472,7752488,
    6441757,6441763,10631964,10631972,9583384,9583400,7486232,7486248,6437660,6437668,10890014,
    10890018,10365734,10365722,10103591,10103577,9054999,9055017,8006423,8006441,6957863,6957849,
    6695718,6695706,6171422,6171426,10619685,10619675,9833240,9833256,7211800,7211816,6425381,6425371,
    10873630,10873634,10349350,10349338,10087207,10087193,9038615,9038633,7990039,7990057,6941479,
    6941465,6679334,6679322,6155038,6155042,10607388,10607396,9558808,9558824,7461656,7461672,6413084,
    6413092,10603293,10603299,9292568,9292584,7719704,7719720,6408989,6408995,10599200,8502040,8502056,
    6404896,10332958,10332962,9022247,9022233,7973671,7973657,6662942,6662946,10066718,10066722,
    9018150,9018138,7969574,7969562,6920990,6920994,9800480,9538333,9538339,9276188,9276196,8489765,
    8489755,7703324,7703332,7441181,7441187,7179040,9009950,9009954,7961374,7961378,10132124,10132132,
    9607846,9607834,7510694,7510682,6986396,6986404,10906268,10906276,9595543,9595561,7498391,7498409,
    6187676,6187684,10898086,10898074,10111639,10111657,6965911,6965929,6179494,6179482,10865318,
    10865306,10078871,10078889,6933143,6933161,6146726,6146714,10857116,10857124,9546391,9546409,
    7449239,7449257,6138524,6138532,10058396,10058404,9534118,9534106,7436966,7436954,6912668,6912676]

private def rules233 : List Rule :=
  [straight 0x259 0x1384138400050004,straight 0x4026d 0x4030300010000,
    straight 0x40a30 0x6106610300010000,straight 0x40c0e 0x40d0200010000,
    straight 0x40e4f 0x1603000500040000,
    branch 0x41453 (s 2 (d 0x348a000500090008) (d 0x348a380200090008) (d 0xd380500090008)),
    straight 0x41a17 0x5568100010000,straight 0x41c06 0xf05000500040000,
    straight 0x41e46 0x5400000500040000,straight 0x4264d 0x44d0400010000,
    branch 0x42c64 (s 3 (d 0x4308678400090008) (d 0x430a678200090008) (d 0x430a000200090008)),
    straight 0x42e0d 0x2a862a8400010000,straight 0x43628 0x4298600010000,
    straight 0x43c41 0x4728500010000,
    branch 0x43e49 (s 2 (s 3 (s 2 (d 0x102010200105198) (s 0 (d 0x24000400210020) (d 0x5810581001851a0) (d 0x1851a0)) (d 0x3000300105198)) (d 0x14058500110010) (d 0x5190000200140010)) (d 0x6518800090008) (d 0xc270200090008)),
    straight 0x4443f 0x6285628200050000,straight 0x44845 0x4560400010000,
    branch 0x44a5d (s 3 (d 0x698b340700090008) (s 1 (d 0x6993000500110010) (d 0xf5a0300110010) (d 0x145a0600110010)) (d 0x698b000200090008)),
    straight 0x4501b 0x4507450100050000,straight 0x45265 0x5618500010000,
    branch 0x4566c (s 3 (s 2 (d 0x151b8200110010) (d 0x3c08000600140010) (d 0x6814000300110010)) (d 0xc3c0500090008) (d 0x2680c000c0008)),
    branch 0x45a31 (s 2 (d 0xc310500090008) (d 0x63a0f3a090008) (s 1 (d 0x14000100110010) (s 3 (d 0x43a1f00190018) (s 2 (d 0x6311a00240020) (d 0x24000000210020) (d 0x24668000210020)) (d 0x134283001c0018)) (d 0x14190000110010))),
    branch 0x45e36 (s 3 (d 0x2e80200c00090008) (d 0x7200c00090008) (d 0xd2e8400090008)),
    branch 0x4622d (s 2 (s 3 (d 0x60406044c160014) (d 0x700074c160014) (s 0 (d 0x1d000000190018) (d 0x8700874c1e001c) (d 0x400044c1e001c))) (d 0x64c0e00090008) (d 0xd008300090008)),
    straight 0x46812 0x5440100010000,straight 0x46c2f 0x53c8100010000,
    branch 0x47635 (s 2 (d 0xc4b0500090008) (d 0x63e8800090008) (s 1 (d 0x14000100110010) (d 0x144f8000110010) (d 0x15000500110010))),
    straight 0x47c3e 0x4060400010000,straight 0x4821e 0x4690000010000,straight 0x48632 0x5068300010000,
    straight 0x48a24 0x42b0400010000,straight 0x4921f 0x4250200010000,straight 0x49a13 0x45b0400010000,
    straight 0x4a270 0x2a022a0700010000,straight 0x4b073 0x4378300010000,
    straight 0x4b200 0x4150400010000,
    branch 0x4ba25 (s 3 (s 2 (d 0x144b0500110010) (d 0x6013000600140010) (s 1 (d 0x1c000100190018) (d 0x1c4f8000190018) (d 0x6019000500190018))) (d 0xd3e8400090008) (d 0xc3e8200090008)),
    branch 0x4c472 (s 2 (d 0x220f000500090008) (d 0x220f290500090008) (d 0x220f000300090008)),
    straight 0x4c66e 0x4470400010000,straight 0x4dc63 0x5900000500040000,
    straight 0x4e051 0x4448200010000,straight 0x4e462 0x51d8300010000,
    branch 0x4ec58 (s 3 (d 0xc080200090008) (d 0x7080700090008) (d 0x804000200090008)),
    branch 0x4f801 (s 2 (d 0x1020102058a0008) (s 0 (d 0x592000400110010) (d 0x581058105920010) (d 0x5920010)) (d 0x30003058a0008)),
    branch 0x4fa2b (s 2 (d 0xc0f0500090008) (d 0xc0f0300090008) (d 0x3630a000c0008)),
    straight 0x4fc52 0x4230300010000,
    branch 0x50829 (s 2 (d 0xd5d8700090008) (d 0xc5d8300090008) (d 0x718d000300090008)),
    loopAt 0x50a16 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x4401000500090008) (s 0 (d 0x1716000400110010) (s 3 (d 0x1c5d0700190018) (d 0x5d000004171e0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x170e000300090008)),
    branch 0x52c0a (s 2 (d 0xc280500090008) (d 0x6228f00090008) (d 0x228e000300090008)),
    straight 0x52e6b 0x5408300010000,straight 0x53227 0x5070300010000,
    branch 0x53407 (s 3 (s 2 (s 3 (d 0x6814430000190018) (d 0x3c1f430500190018) (d 0x200023c180019)) (d 0x3c17000600110010) (d 0x15678600110010)) (d 0xc680200090008) (d 0x3c0f000200090008)),
    straight 0x5460f 0x4360600010000,straight 0x55422 0x46a8200010000,
    straight 0x5683b 0x3f84000500040000,straight 0x56e43 0x50e8500010000,
    straight 0x57205 0x4620300010000,straight 0x58450 0xe020e0500010000,
    branch 0x5ae34 (s 2 (d 0x5781598900090008) (d 0x6598900090008) (d 0x57875989000d0008)),
    loopAt 0x5d06d ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6040200090008) (d 0x405000300090008))]

private def lenses239 := library 239
  [9059295,9059297,8797150,8797154,8272862,8272866,8010719,8010721,9317343,9317345,8793053,8793059,
    8268765,8268771,7744479,7744481,9313246,9313250,9051101,9051107,8002525,8002531,7740382,7740386,
    9305054,9305058,9042909,9042915,7994333,7994339,7732190,7732194,9300959,9300961,8776669,8776675,
    8252381,8252387,7728095,7728097,9034719,9034721,8772574,8772578,8248286,8248290,7986143,7986145,
    9329565,9329571,7756701,7756707,9845661,9845667,9321381,9321371,7748517,7748507,7224221,7224227,
    9821085,9821091,9296805,9296795,7723941,7723931,7199645,7199651,9288605,9288611,7715741,7715747,
    9857885,9857891,9333605,9333595,7760741,7760731,7236445,7236451,10115933,10115939,9329510,9329498,
    7756646,7756634,6970205,6970211,10107749,10107739,9845606,9845594,7224166,7224154,6962021,6962011,
    10083173,10083163,9821030,9821018,7199590,7199578,6937445,6937435,10074973,10074979,9288550,
    9288538,7715686,7715674,6929245,6929251,9808733,9808739,9284453,9284443,7711589,7711579,7187293,
    7187299,9349853,9349859,7776989,7776995,10132191,10132193,8821478,8821466,8297190,8297178,6986463,
    6986465,10906335,10906337,8809175,8809193,8284887,8284905,6187743,6187745,11156189,11156195,
    9321174,9321194,7748310,7748330,5913309,5913315,10885862,10885850,10099415,10099433,6953687,
    6953705,6167270,6167258,10877670,10877658,10091223,10091241,6945495,6945513,6159078,6159066,
    11131613,11131619,9296598,9296618,7723734,7723754,5888733,5888739,10857183,10857185,8760023,
    8760041,8235735,8235753,6138591,6138593,10058463,10058465,8747750,8747738,8223462,8223450,6912735,
    6912737,9267933,9267939,7695069,7695075,10394269,10394275,9345703,9345689,7772839,7772825,6724253,
    6724259,10910365,10910371,9337495,9337513,7764631,7764649,6191773,6191779,10893991,10893977,
    10369687,10369705,6699671,6699689,6175399,6175385,10869415,10869401,10345111,10345129,6675095,
    6675113,6150823,6150809,10853021,10853027,9280151,9280169,7707287,7707305,6134429,6134435,10320541,
    10320547,9271975,9271961,7699111,7699097,6650525,6650531]

private def rules239 : List Rule :=
  [straight 0x40a5a 0x42e0300010000,straight 0x40c15 0x4468300010000,straight 0x41025 0x5578400010000,
    branch 0x41237 (s 2 (d 0xd6f8400090008) (s 0 (d 0x6c93000400110010) (s 3 (d 0x6c9b000100190018) (d 0x16100700190018) (d 0x6c9b100000190018)) (d 0x14000000110010)) (d 0x6c8b000300090008)),
    straight 0x42430 0x43b0400010000,straight 0x42670 0x6b046b0300010000,
    straight 0x42a06 0x53d0700010000,
    branch 0x42c5e (s 2 (s 3 (d 0x15550500110010) (d 0x14550300110010) (s 0 (d 0x1d000000190018) (d 0xe95290000190018) (d 0x10000400190018))) (d 0x60e8600090008) (d 0xe82000d000c0008)),
    branch 0x42e43 (s 3 (d 0x14a0200090008) (s 1 (d 0xf000500110010) (d 0xf370700110010) (d 0x15000100110010)) (d 0xc4a0400090008)),
    straight 0x4322a 0x5684568300040000,straight 0x4344c 0x40f8200010000,
    straight 0x43656 0x44c8200010000,
    branch 0x4406d (s 2 (d 0x738e438300090008) (d 0x6438600090008) (d 0x3738e000c0008)),
    straight 0x44a08 0x4d024d0300010000,straight 0x45419 0x4202000500040000,
    straight 0x45676 0x41f8300010000,straight 0x45a54 0x5d00000500040000,
    straight 0x45e35 0x7282728600010000,straight 0x4644b 0x51e8500010000,
    branch 0x4664f (s 3 (d 0xd278200090008) (d 0x27870007240b0008) (d 0x240a000200090008)),
    straight 0x46a2f 0x6f046f0300010000,straight 0x46e09 0x6307630200010000,
    branch 0x47258 (s 3 (d 0xc4b0300090008) (s 1 (d 0x7593000500110010) (d 0x7593460100110010) (d 0x15000100110010)) (d 0x758b000200090008)),
    straight 0x47445 0x4290300010000,
    branch 0x47a71 (s 3 (d 0xd448200090008) (d 0x44870007740b0008) (d 0x740a0002000d0008)),
    straight 0x47e67 0x42d8300010000,straight 0x48617 0x4018200010000,
    straight 0x4885b 0x5284528300040000,straight 0x48a3a 0x4248300010000,
    straight 0x48e6b 0x4048300010000,straight 0x4981a 0x1702170500010000,
    straight 0x49a5d 0x4288300010000,straight 0x49e33 0x4218400010000,straight 0x4ac1b 0x4580300010000,
    straight 0x4b039 0x56c0200010000,
    branch 0x4b22e (s 3 (d 0x58f7303000d0008) (d 0x7058d00090008) (d 0xc730500090008)),
    straight 0x4b405 0x2982298700010000,straight 0x4b644 0x43e0200010000,
    straight 0x4ce3f 0x42a0300010000,
    branch 0x4d647 (s 2 (d 0xc0a0500090008) (s 0 (d 0x116000400110010) (s 3 (d 0x16000100190018) (d 0x1d378100190018) (d 0x16378700190018)) (d 0x14000000110010)) (d 0x10f0003000d0008)),
    straight 0x4da20 0x7804780100010000,straight 0x4dc61 0x42f8200010000,
    straight 0x4e013 0x4718200010000,straight 0x4f22b 0x2083208400040000,
    straight 0x4f628 0x4548600010000,
    branch 0x4fc3d (s 3 (d 0xd780100090008) (d 0x7640c00090008) (d 0x7805000d000c0008)),
    branch 0x51434 (s 2 (d 0x7282068e000c0008) (d 0x6068c00090008) (d 0xc728400090008)),
    straight 0x51c6e 0x2582258700010000,
    branch 0x52216 (s 2 (d 0x5580000d000c0008) (s 0 (d 0x796000400110010) (s 3 (d 0x79e000100190018) (d 0x161a0100190018) (d 0x79b1a07001c0018)) (d 0x14000000110010)) (d 0xc558400090008)),
    straight 0x5244d 0x3883388400010000,straight 0x5341e 0x45a8400010000,
    straight 0x5362d 0x54e0200010000,
    branch 0x54832 (s 2 (d 0xd248300090008) (d 0x6248600090008) (d 0x238a000300090008)),
    branch 0x54a3e (s 2 (d 0x410a0000000c0008) (d 0xd688700090008) (d 0xc688100090008)),
    straight 0x5624a 0x44d8200010000,
    branch 0x57665 (s 3 (d 0xc0d8400090008) (d 0x70b0c00090008) (s 0 (d 0x14000000110010) (d 0x15148100110010) (d 0x14000400110010))),
    straight 0x57e12 0x3006300400010000,
    branch 0x58259 (s 2 (d 0xc548400090008) (d 0xd548200090008) (s 1 (d 0x14000100110010) (d 0x2c010d9400110010) (d 0x15000500110010))),
    straight 0x58e74 0x5480700010000,straight 0x5a255 0x4570500010000]

private def lenses241 := library 241
  [8539104,9571296,8522716,8522724,7474144,8506336,9333664,8547229,8547235,7760800,9591710,9591714,
    9067420,9067428,8018844,8018852,7494558,7494562,9849758,9849762,9063333,9063323,8014757,8014747,
    7228318,7228322,10107808,8534950,8534938,6962080,9841564,9841572,9579429,9579419,7482277,7482267,
    7220124,7220132,10095517,10095523,9309094,9309082,7736230,7736218,6949789,6949795,9825180,9825188,
    9563045,9563035,7465893,7465883,7203740,7203748,10083232,8510374,8510362,6937504,9816990,9816994,
    9030565,9030555,7981989,7981979,7195550,7195554,9550750,9550754,9026460,9026468,7977884,7977892,
    7453598,7453602,9284512,8498077,8498083,7711648,9079646,9079650,8031070,8031074,10120032,8547174,
    8547162,6974304,10627934,10627938,9055064,9055080,8006488,8006504,6433630,6433634,10095462,
    10095450,6949734,6949722,10611550,10611554,9038680,9038696,7990104,7990120,6417246,6417250,
    10070880,8498022,8498010,6925152,9014110,9014114,7965534,7965538,9607968,8559388,8559396,7510816,
    10119973,10119963,9857830,9857818,7236390,7236378,6974245,6974235,10115878,10115866,6970150,
    6970138,10898208,8538903,8538921,6179616,10881820,10881828,9571095,9571113,7473943,7473961,6163228,
    6163236,10865440,8506135,8506153,6146848,10074918,10074906,6929190,6929178,10070821,10070811,
    9808678,9808666,7187238,7187226,6925093,6925083,9534240,8485660,8485668,7437088,9611998,9612002,
    9087708,9087716,8039132,8039140,7514846,7514850,11160286,11160290,9063126,9063146,8014550,8014570,
    5917406,5917410,11152092,11152100,9579222,9579242,7482070,7482090,5909212,5909220,11135708,
    11135716,9562838,9562858,7465686,7465706,5892828,5892836,11127518,11127522,9030358,9030378,7981782,
    7981802,5884638,5884642,9530078,9530082,9005788,9005796,7957212,7957220,7432926,7432930,9874076,
    9874084,9611941,9611931,7514789,7514779,7252636,7252644,11164316,11164324,9591446,9591466,7494294,
    7494314,5921436,5921444,11160219,9849514,7228054,5917349,11127451,9816746,7195286,5884581,10652199,
    10652185,10390040,10390056,6720024,6720040,6457895,6457881]

private def rules241 : List Rule :=
  [straight 0x240 0x184018400050004,
    branch 0x40226 (s 2 (d 0x28052f8900090008) (d 0x62f8900090008) (d 0x2f8f0003000d0008)),
    branch 0x40455 (s 2 (s 3 (s 2 (d 0x161f1f0400190018) (d 0x6161e001c0018) (d 0x3161800190018)) (d 0x140a0300110010) (s 0 (d 0x1d000000190018) (d 0x4c07161e001c0018) (d 0x10000400190018))) (d 0x6160800090008) (d 0x3160e000c0008)),
    straight 0x4063a 0x4480200010000,straight 0x40e33 0x1d831d8400010000,
    straight 0x41214 0x46c8600010000,straight 0x41664 0x2382238500010000,
    straight 0x4186c 0x4728600010000,straight 0x41e10 0x7902000500040000,
    straight 0x4200f 0x7683768300040001,
    branch 0x42222 (s 3 (d 0x1058300090008) (d 0x71d0900090008) (d 0x5840002000d0008)),
    branch 0x42613 (s 2 (d 0x29892d0500090008) (d 0x298f2d0200090008) (d 0x298f000300090008)),
    branch 0x42809 (s 3 (s 2 (d 0x14558500110010) (d 0x7316000600110010) (d 0x7316558100150010)) (d 0x730e580200090008) (d 0x730e000200090008)),
    straight 0x42a2f 0x5a82000500040000,straight 0x4322d 0x45b0300010000,
    straight 0x43a6b 0x7384000500040000,
    branch 0x43e16 (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x2c1f0400290028) (d 0x1e2a000600290028) (d 0x1e2f000300290028)) (d 0x250a0300210020) (d 0x21e221e270020)) (d 0x27050010001c0018) (d 0x31e1800190018)) (d 0x14160400110010) (d 0x1e17000200110010)) (s 0 (d 0x14158700110010) (s 3 (d 0x16000100190018) (d 0x1d178000190018) (d 0x1600071e180018)) (d 0x14000000110010)) (d 0x502000d000c0008)),
    straight 0x44069 0x4a054a0200010000,
    branch 0x44411 (s 3 (s 2 (d 0x141f0400110010) (d 0x60a0c27110010) (d 0x1f02271000140010)) (d 0x7270800090008) (s 0 (d 0x14000000110010) (d 0x4c07271100110010) (d 0x14000400110010))),
    branch 0x44c01 (s 3 (d 0xc2e8400090008) (d 0x72a8e00090008) (d 0x2a8f000200090008)),
    straight 0x45267 0x5558500010000,straight 0x45831 0x5378500010000,
    branch 0x45a19 (s 3 (d 0xc590400090008) (d 0x7568c00090008) (d 0x568c5900000c0008)),
    straight 0x45e15 0x5703000500040000,straight 0x4622c 0x42f0400010000,
    branch 0x4646a (s 2 (d 0x530b00090008) (d 0x6530b00090008) (d 0x4f81530b00090008)),
    straight 0x46607 0x4090200010000,straight 0x46a4b 0x4550600010000,straight 0x46c4f 0x5440100010000,
    straight 0x46e3b 0x2c82000500040000,
    branch 0x47071 (s 2 (s 3 (d 0x26004d1200140010) (d 0x15260400110010) (s 0 (d 0x1c138100190018) (s 2 (d 0x1182001200210020) (d 0x1200030a9e0020) (d 0x24118600210020)) (d 0x4d1b000400190018))) (d 0xc0a8300090008) (d 0x4d0b000300090008)),
    straight 0x47403 0x4602460300010000,straight 0x47637 0x2d072d0500050000,
    straight 0x47a50 0x3b063b0200010000,straight 0x48000 0x4030400010000,
    branch 0x49e36 (s 2 (d 0x6884000d000c0008) (d 0x63a0c00090008) (s 1 (d 0x14000100110010) (d 0x5c00000b00150010) (d 0x15000500110010))),
    straight 0x4a03d 0x4478500010000,
    branch 0x4aa02 (s 2 (d 0x682000d000c0008) (d 0x61c0900090008) (d 0x685000300090008)),
    straight 0x4b873 0x2e862e8400010000,
    branch 0x4bc46 (s 3 (d 0x110b000400090008) (d 0xc170400090008) (d 0x110b000200090008)),
    straight 0x4c045 0x1085108200040000,straight 0x4ca63 0x4c054c0000010000,
    branch 0x4ce29 (s 3 (d 0x2782520d00090008) (d 0x7520d00090008) (s 0 (d 0x14000000110010) (d 0x5215538100140010) (d 0x14000400110010))),
    straight 0x4d432 0x5598500010000,straight 0x4d61d 0x6b866b8300010000,
    straight 0x4d80c 0x5748400010000,
    branch 0x4e65c (s 2 (d 0xc680100090008) (d 0x6380900090008) (d 0x380b0003000d0008)),
    branch 0x4f04e (s 2 (d 0xd118200090008) (s 0 (d 0x14400500110010) (d 0xe400000110010) (d 0x14000000110010)) (d 0x31185000c0008)),
    branch 0x4f634 (s 2 (d 0xc4b0400090008) (d 0x6130b00090008) (d 0xc4b0000090008)),
    branch 0x4f817 (s 2 (d 0x54085e0500090008) (s 0 (d 0x5410000400110010) (d 0xe2c0600110010) (d 0x14000000110010)) (d 0xc5e0100090008)),
    straight 0x50038 0x54b0400010000,
    branch 0x51020 (s 2 (d 0xd0b0300090008) (s 0 (d 0x14268700110010) (s 3 (d 0x4e1a000100190018) (s 1 (d 0x4e22000600210020) (d 0x24120500210020) (d 0x26921203001e0020)) (d 0x4e1a140400190018)) (d 0x14000000110010)) (d 0x4e0a000300090008)),
    straight 0x51a0b 0x4128200010000,straight 0x51c65 0x44f0000010000,
    branch 0x54678 (s 3 (s 2 (d 0x4d02261000110010) (d 0x144d0400110010) (d 0x3261000150010)) (d 0x7260800090008) (s 0 (d 0x14000000110010) (d 0x1d80000a00150010) (d 0x14000400110010))),
    straight 0x54c35 0x5605000500040000,straight 0x5565e 0x1f031f0400010000,
    loopAt 0x55860 ⟨⟨-22,7,-14⟩,⟨7,26,2⟩,⟨14,-2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 3 (d 0xc0d0200090008) (s 1 (d 0x1e92258600110010) (s 2 (d 0x1c0c8500190018) (d 0x170c8100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x15000100110010)) (d 0x21e8a1e8f0008)),
    straight 0x57a76 0x4078200010000,straight 0x5b475 0x45c8000010000,straight 0x5b61f 0x4250400010000,
    loopAt 0x5e026 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6308500090008) (d 0x30820003000d0008))]

private def lenses251 := library 251
  [8805344,8543199,8543201,8281056,9325535,9325537,8801245,8801251,8276957,8276963,7752671,7752673,
    9583583,9583585,8797148,8797156,8272860,8272868,7486431,7486433,9837536,9575389,9575395,9313244,
    9313252,8526821,8526811,7740380,7740388,7478237,7478243,7216096,9833439,9833441,8784869,8784859,
    8260581,8260571,7211999,7212001,9829344,9567197,9567203,9305052,9305060,8518629,8518619,7732188,
    7732196,7470045,7470051,7207904,9559007,9559009,8772572,8772580,8248284,8248292,7461855,7461857,
    9292767,9292769,8768477,8768483,8244189,8244195,7719903,7719905,8764384,8502239,8502241,8240096,
    8821600,8559455,8559457,8297312,9341789,9341795,7768925,7768931,10632029,10632035,9321304,9321320,
    7748440,7748456,6437725,6437731,10885984,8526679,8526697,6167392,10881887,10881889,8784727,8784745,
    8260439,8260457,6163295,6163297,10877792,8518487,8518505,6159200,10607453,10607459,9296728,9296744,
    7723864,7723880,6413149,6413155,9276253,9276259,7703389,7703395,8747872,8485727,8485729,8223584,
    9870111,9870113,8821541,8821531,8297253,8297243,7248671,7248673,10386205,10386211,9337639,9337625,
    7764775,7764761,6716189,6716195,10902303,10902305,8805143,8805161,8280855,8280873,6183711,6183713,
    10369831,10369817,6699815,6699801,10885925,10885915,9837335,9837353,7215895,7215913,6167333,
    6167323,10877733,10877723,9829143,9829161,7207703,7207721,6159141,6159131,10345255,10345241,
    6675239,6675225,10861343,10861345,8764183,8764201,8239895,8239913,6142751,6142753,10328861,
    10328867,9280295,9280281,7707431,7707417,6658845,6658851,9796383,9796385,8747813,8747803,8223525,
    8223515,7174943,7174945,9353952,8567517,8567523,7781088,10394336,8559335,8559321,6724320,10910432,
    8551127,8551145,6191840,11418336,8534741,8534763,5651168,11406045,10881767,10881753,10357463,
    10357481,9308907,7736021,6687447,6687465,6163175,6163161,5638883,10853088,8493783,8493801,6134496,
    10320608,8485607,8485593,6650592,10656357,10656347,9869912,9869928,7248472,7248488,6462053,6462043,
    10914405,10914395,9865815,9865833,7244375,7244393,6195813,6195803,10902104,10639977,6445655,
    6183528,10861144,10599017,6404695,6142568]

private def rules251 : List Rule :=
  [branch 0x4025b (s 2 (d 0x2603000500090008) (d 0x6260600090008) (d 0x32605000c0008)),
    branch 0x40632 (s 3 (d 0xd640200090008) (d 0x7230800090008) (d 0x6404230800090008)),
    branch 0x40a0f (s 2 (s 3 (s 2 (d 0x5d010005001c0018) (s 0 (d 0x24000400210020) (d 0x7b83132000210020) (d 0x25000000210020)) (d 0x1c5d0500190018)) (d 0x1316438400110010) (d 0x14438200110010)) (d 0x6130800090008) (d 0x32201000c0008)),
    branch 0x40c58 (s 2 (d 0x5e0400090008) (d 0xc5e0000090008) (d 0x7c0e0003000d0008)),
    branch 0x40e2f (s 3 (s 2 (s 3 (d 0x471e208400190018) (d 0x471e0007001d0018) (s 0 (d 0x4726000000210020) (d 0x24108100210020) (d 0x25000400210020))) (d 0x4716000600110010) (d 0x4714000300110010)) (d 0xc5a0400090008) (d 0x470e000200090008)),
    straight 0x4120d 0x3083308400010000,straight 0x41844 0x51b0500010000,
    straight 0x41a09 0x5338300010000,straight 0x41e05 0x5170300010000,straight 0x42070 0x54e8100010000,
    straight 0x42659 0x4590500010000,straight 0x4283a 0x4248200010000,
    straight 0x42c2d 0x7205720000040000,straight 0x43668 0x4607460500050000,
    straight 0x43c4b 0x41c0300010000,
    branch 0x4504d (s 2 (s 3 (d 0x12d8d00140010) (d 0x7c93000700110010) (s 0 (d 0x1d000000190018) (s 2 (d 0x52d9d00240020) (d 0x18420100210020) (d 0x7ca1420500210020)) (d 0x57077c9e00190018))) (d 0xc2d8300090008) (d 0x37c8b000c0008)),
    straight 0x4527a 0x2a022a0700010000,straight 0x45a16 0x4700400010000,
    straight 0x45c31 0x53a0500010000,straight 0x45e07 0x4f84000500040000,
    straight 0x4604a 0x4208400010000,straight 0x46403 0x4140400010000,
    straight 0x46e39 0x6d026d0500010000,straight 0x47237 0x4718400010000,
    straight 0x47848 0x4390500010000,straight 0x48224 0x5f815f8000040000,
    branch 0x48465 (s 2 (s 3 (s 2 (d 0x1d2d8500190018) (d 0x5a9a2d8300190018) (d 0x37c8b00190018)) (d 0x147c8400110010) (d 0x5a97000200140010)) (d 0x65a8f00090008) (d 0xc458200090008)),
    straight 0x48a2a 0x47d0500010000,
    branch 0x48c76 (s 2 (s 3 (d 0x4f844f1000110010) (d 0x74f1200150010) (d 0x498e000200140010)) (d 0xd498200090008) (d 0x4f0f0003000d0008)),
    straight 0x4903c 0x42b8200010000,straight 0x4926a 0x46a8300010000,straight 0x49430 0x4198400010000,
    straight 0x4961e 0x40e0200010000,straight 0x49a28 0x7506750700010000,
    branch 0x49c15 (s 2 (s 3 (d 0x8710500110010) (d 0x1697710300110010) (d 0x1697000200110010)) (d 0x6008600090008) (d 0x3168a000c0008)),
    straight 0x4a050 0x6786678300010000,
    loopAt 0x4a46e ⟨⟨55,44,40⟩,⟨20,-65,44⟩,⟨56,-20,-55⟩⟩ 81 ⟨8,2,3⟩ ⟨0,-1,1⟩ (s 2 (s 3 (d 0x7602539100110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x24530600210020) (d 0x17530100250020) (j 0 ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩)) (d 0x1c000100190018)) (d 0x5396760600110010)) (d 0x6538900090008) (d 0xc4b8200090008)),
    branch 0x4ae64 (s 2 (d 0xc368400090008) (d 0x60b0c00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x1c168600190018) (s 2 (s 3 (d 0x71060b2c00290028) (d 0x1710300290028) (d 0x237100002c0028)) (d 0x24000000210020) (d 0x5008500210020)) (s 0 (d 0x30b2400210020) (d 0x70b2400210020) (d 0x16880e0700250020))) (d 0x15000500110010))),
    straight 0x4b006 0x7602000500040000,
    branch 0x4b213 (s 2 (d 0x5d01000543880008) (s 0 (d 0xe000400110010) (d 0xe7b8300110010) (d 0x14000000110010)) (d 0xd5d0500090008)),
    branch 0x4b87b (s 2 (d 0x178200090008) (d 0x61e0900090008) (s 1 (d 0x14000100110010) (d 0x34011e1100110010) (d 0x15000500110010))),
    branch 0x4c857 (s 3 (d 0xc208400090008) (d 0x7040c00090008) (s 0 (d 0x14000000110010) (d 0x416108100110010) (d 0x14000400110010))),
    straight 0x4ca42 0x5540400010000,straight 0x4ea5d 0x5600500010000,
    straight 0x4f429 0x2983298400010000,straight 0x5005c 0x606060300010000,
    straight 0x50a46 0x5f00000500040000,straight 0x5141c 0x4250200010000,
    straight 0x51610 0x45e8500010000,straight 0x51a52 0x4286428300010000,
    straight 0x52249 0x46f8500010000,
    branch 0x5261b (s 3 (d 0x5d005009000d0008) (d 0x7500900090008) (d 0x5d04500900090008)),
    straight 0x53c75 0x5480200010000,straight 0x54001 0x6685000500040000,
    straight 0x54e43 0x4228400010000,
    branch 0x56e0c (s 3 (s 2 (d 0x55d0100140010) (s 0 (d 0x1d000400190018) (d 0x1d7b8300190018) (d 0x1c000000190018)) (d 0x2212000300110010)) (d 0x4384220800090008) (d 0xd438200090008)),
    branch 0x57054 (s 2 (d 0x330200090008) (d 0x6148c00090008) (d 0xc330400090008)),
    branch 0x58214 (s 2 (d 0x328b000500090008) (s 0 (d 0x3293000400110010) (s 3 (d 0x329b000100190018) (d 0x329b5c0300190018) (d 0x329b5c0700190018)) (d 0x14000000110010)) (d 0x328b000300090008)),
    straight 0x5942e 0x42c0200010000,straight 0x5a245 0x7b807b8700040000,
    loopAt 0x5ae41 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x478e720000090008) (s 0 (d 0x4796000400110010) (s 3 (d 0x479e000100190018) (d 0x56040004479e0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0xd720400090008)),
    straight 0x5be71 0x4320400010000,
    branch 0x5cc4e (s 3 (s 2 (d 0x15330200110010) (d 0x148c000600110010) (d 0x14330400110010)) (d 0x71d0900090008) (d 0xc148300090008)),
    loopAt 0x5f45b ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (s 0 (d 0x14250500110010) (d 0x6190250100110010) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0x143a8600110010) (d 0x15000500110010)))]

private def lenses257 := library 257
  [8526880,8784928,8522783,8522785,8260640,8518688,9587680,8539100,8539108,7490528,9571292,9571300,
    7474140,7474148,9554912,8506332,8506340,7457760,9857952,9595805,9595811,9333660,9333668,8547237,
    8547227,7760796,7760804,7498653,7498659,7236512,10116000,8543142,8543130,6970272,10111901,10111907,
    9325478,9325466,7752614,7752602,6966173,6966179,10107804,10107812,9583526,9583514,7486374,7486362,
    6962076,6962084,10095525,10095515,9833382,9833370,7211942,7211930,6949797,6949787,10083228,
    10083236,9558950,9558938,7461798,7461786,6937500,6937508,10079133,10079139,9292710,9292698,7719846,
    7719834,6933405,6933411,10075040,8502182,8502170,6929312,9808800,9546653,9546659,9284508,9284516,
    8498085,8498075,7711644,7711652,7449501,7449507,7187360,10120028,10120036,9595750,9595738,7498598,
    7498586,6974300,6974308,10111846,10111834,6966118,6966106,10079078,10079066,6933350,6933338,
    10070876,10070884,9546598,9546586,7449446,7449434,6925148,6925156,9349918,9349922,9087773,9087779,
    8039197,8039203,7777054,7777058,9607964,9607972,7510812,7510820,10390304,8555303,8555289,6720288,
    10648352,8551192,8551208,6454048,10898204,10898212,9587479,9587497,7490327,7490345,6179612,6179620,
    11156254,11156258,9059094,9059114,8010518,8010538,5913374,5913378,11152157,11152163,9317142,
    9317162,7744278,7744298,5909277,5909283,10619687,10619673,10357528,10357544,6687512,6687528,
    6425383,6425369,11135773,11135779,9300758,9300778,7727894,7727914,5892893,5892899,11131678,
    11131682,9034518,9034538,7985942,7985962,5888798,5888802,10865436,10865444,9554711,9554729,7457559,
    7457577,6146844,6146852,10591008,8493848,8493864,6396704,10324768,8489767,8489753,6654752,9534236,
    9534244,7437084,7437092,9267998,9268002,9005853,9005859,7957277,7957283,7695134,7695138,10136288,
    8563430,8563418,6990560,10128102,10128090,6982374,6982362,11168480,10644198,10644186,10119896,
    10119912,8547030,8547050,6974168,6974184,6449894,6449882,5925600,11143910,11143898,10095318,
    10095338,6949590,6949610,5901030,5901018,11119328,10595046,10595034,10070744,10070760,8497878,
    8497898,6925016,6925032,6400742,6400730,5876448,10062566,10062554,6916838,6916826,10054368,8481510,
    8481498,6908640]

private def rules257 : List Rule :=
  [straight 0x210 0x4018200010000,straight 0x40244 0x4068200010000,straight 0x4085c 0x56e8500010000,
    straight 0x40a69 0x4e864e8400010000,straight 0x40e53 0x3e82000500040000,
    straight 0x41645 0x1f031f0400010000,straight 0x41c2e 0x4807480100010000,
    straight 0x41e33 0x40b0300010000,
    branch 0x42000 (s 2 (d 0x30a6d8300090008) (s 0 (d 0x312000400110010) (d 0x312608200110010) (d 0x14000000110010)) (d 0xc6d8500090008)),
    branch 0x42449 (s 2 (s 3 (d 0x27122e8200110010) (d 0x142e8700110010) (d 0x6c0d000200110010)) (d 0xc6c0300090008) (d 0x270a000300090008)),
    straight 0x42841 0x3106310300010000,straight 0x42a67 0x45a0500010000,
    straight 0x42c55 0x4306430400010000,
    branch 0x42e40 (s 3 (d 0x798b1a0500090008) (d 0x798b1a0300090008) (d 0x798b000200090008)),
    straight 0x4427f 0x44f8700010000,straight 0x44422 0x4090400010000,
    straight 0x4466d 0x4282428700010000,straight 0x45037 0x54d0700010000,
    straight 0x45254 0x7082708700010000,straight 0x45458 0x41c8400010000,
    straight 0x45c0e 0x5398300010000,straight 0x46078 0x4150200010000,
    straight 0x4660f 0x1607160500010000,straight 0x4684c 0x4738300010000,
    straight 0x46a46 0x2b822b8500010000,straight 0x46e28 0x4883488200010000,
    branch 0x47657 (s 2 (d 0xc1d8400090008) (d 0x6318900090008) (d 0x1d81318d000d0008)),
    straight 0x48017 0x5710200010000,straight 0x48214 0x3585358200010000,
    straight 0x48651 0x7885788000010000,
    branch 0x48801 (s 3 (d 0x1104000400090008) (d 0xc110200090008) (d 0x2088a000c0008)),
    straight 0x48a0b 0x4138200010000,straight 0x48c35 0x2084000500040000,
    straight 0x48e5e 0x4698700010000,straight 0x49212 0x42d0400010000,
    straight 0x49834 0x6a876a8200010000,
    branch 0x4a243 (s 2 (s 3 (d 0x14230400110010) (d 0x6c90230200110010) (d 0x300b000200110010)) (d 0x6c88300600090008) (d 0x6c88000300090008)),
    branch 0x4a607 (s 2 (d 0x5c0f3d0200090008) (d 0x65c0800090008) (d 0x3d06000d000c0008)),
    straight 0x4a829 0x7483748400010000,straight 0x4aa16 0x6181618400040000,
    branch 0x4b02a (s 2 (d 0x71842a8a000c0008) (d 0xd718200090008) (d 0x32a8a000c0008)),
    straight 0x4b67e 0x4140200010000,
    branch 0x4b804 (s 3 (d 0x2f026b8900090008) (d 0x76b8900090008) (s 0 (d 0x14000000110010) (d 0xa13806b910010) (d 0x14000400110010))),
    branch 0x4ba31 (s 2 (d 0xc468200090008) (d 0x6658800090008) (d 0x4686000d000c0008)),
    straight 0x4bc47 0x46d8300010000,straight 0x4c660 0x45d0500010000,
    straight 0x4d064 0x1a85000500040000,straight 0x4d205 0x6701000500040000,
    straight 0x4d861 0x4120300010000,straight 0x4da23 0x5083508200010000,
    loopAt 0x4dc7a ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x5801000500090008) (s 0 (d 0x3f10000400110010) (s 3 (d 0x1c650700190018) (d 0x650000043f1e0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x3f08580500090008)),
    branch 0x4f46e (s 2 (s 3 (d 0x5b93668400110010) (d 0x15668000110010) (d 0x5b91000200110010)) (d 0x450545055b890008) (d 0x5b8b000300090008)),
    straight 0x50421 0x6203620100050000,straight 0x5065b 0x1703170400010000,
    straight 0x51230 0x50a8300010000,straight 0x53415 0x4e024e0700010000,
    straight 0x53a68 0x5260300010000,straight 0x5406c 0x2883288400010000,
    branch 0x54263 (s 2 (d 0xc3e0300090008) (d 0x65e0900090008) (d 0xc3e0700090008)),
    straight 0x5442d 0x43b8600010000,
    branch 0x54e3d (s 3 (d 0xd230400090008) (d 0x7300c00090008) (d 0x300b0002000d0008)),
    straight 0x5543b 0x4368500010000,
    branch 0x5885a (s 3 (d 0xd1e0500090008) (d 0xc1e0300090008) (d 0x2328c000c0008)),
    straight 0x5a05d 0x45a8000010000,straight 0x5a85f 0x44f0400010000,
    loopAt 0x60044 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6058200090008) (d 0x585000300090008))]

private def lenses263 := library 263
  [8809439,8809441,8285151,8285153,9329630,9329634,9067485,9067491,8018909,8018915,7756766,7756770,
    9845726,9845730,9059301,9059291,8010725,8010715,7224286,7224290,9841629,9841635,9317349,9317339,
    7744485,7744475,7220189,7220195,10099679,10099681,8788966,8788954,8264678,8264666,6953951,6953953,
    10091487,10091489,8780774,8780762,8256486,8256474,6945759,6945761,9825245,9825251,9300965,9300955,
    7728101,7728091,7203805,7203811,9821150,9821154,9034725,9034715,7986149,7986139,7199710,7199714,
    9288670,9288674,9026525,9026531,7977949,7977955,7715806,7715810,8760287,8760289,8235999,8236001,
    9337757,9337763,7764893,7764899,10369949,10369955,9321383,9321369,7748519,7748505,6699933,6699939,
    10345373,10345379,9296807,9296793,7723943,7723929,6675357,6675363,9280413,9280419,7707549,7707555,
    9345886,9345890,9083741,9083747,8035165,8035171,7773022,7773026,10124125,10124131,9337702,9337690,
    7764838,7764826,6978397,6978403,10382173,10382179,9333607,9333593,7760743,7760729,6712157,6712163,
    10894174,10894178,10369894,10369882,10107751,10107737,9059159,9059177,8010583,8010601,6962023,
    6962009,6699878,6699866,6175582,6175586,10890077,10890083,9317207,9317225,7744343,7744361,6171485,
    6171491,10873693,10873699,9300823,9300841,7727959,7727977,6155101,6155107,10869598,10869602,
    10345318,10345306,10083175,10083161,9034583,9034601,7986007,7986025,6937447,6937433,6675302,
    6675290,6151006,6151010,10333021,10333027,9284455,9284441,7711591,7711577,6663005,6663011,10066781,
    10066787,9280358,9280346,7707494,7707482,6921053,6921059,9272158,9272162,9010013,9010019,7961437,
    7961443,7699294,7699298,10132197,10132187,9870054,9870042,7248614,7248602,6986469,6986459,10906341,
    10906331,9857751,9857769,7236311,7236329,6187749,6187739,10902246,10902234,10115799,10115817,
    6970071,6970089,6183654,6183642,10861286,10861274,10074839,10074857,6929111,6929129,6142694,
    6142682,10857189,10857179,9808599,9808617,7187159,7187177,6138597,6138587,10058469,10058459,
    9796326,9796314,7174886,7174874,6912741,6912731,10918559,10918561,8821399,8821417,8297111,8297129,
    6199967,6199969,10885783,10885801,6167191,6167209,10877591,10877609,6158999,6159017,10844831,
    10844833,8747671,8747689,8223383,8223401,6126239,6126241]

private def rules263 : List Rule :=
  [branch 0x4041c (s 3 (d 0xc830100090008) (d 0x77b0b00090008) (d 0xc830500090008)),
    straight 0x4064c 0x2507250200010000,
    branch 0x41078 (s 2 (s 3 (d 0x14030300110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x34a1000000210020) (d 0x181e0100210020) (d 0x171e0500250020)) (d 0x1c000100190018)) (d 0x3491000200110010)) (d 0x6348c00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4349d00190018) (d 0x108e0002001c0018) (d 0x6e06001300190018)) (d 0x15000500110010))),
    straight 0x4123c 0x4c834c8400010000,straight 0x4143e 0x5600500010000,
    straight 0x41a39 0x4b84000500040000,straight 0x41c83 0x4788700010000,
    straight 0x41e21 0x5530400010000,
    branch 0x42064 (s 3 (s 2 (s 3 (d 0x7105001400190018) (d 0x81f0007001d0018) (d 0x2121300190018)) (d 0x817740400110010) (d 0x14740000110010)) (d 0xc120400090008) (d 0x80f000200090008)),
    straight 0x43802 0x7e827e8300040000,
    branch 0x43a5a (s 3 (d 0xc6b8400090008) (d 0x130f6b8200090008) (d 0x130f0002000d0008)),
    straight 0x43c40 0x4208400010000,straight 0x44045 0x5728400010000,
    straight 0x44667 0x4f054f0200010000,
    branch 0x44843 (s 3 (d 0xd768100090008) (d 0x7628b00090008) (d 0x7685000d000c0008)),
    straight 0x44a3a 0x40c0200010000,straight 0x44c32 0x4238400010000,
    straight 0x45a80 0x2c032c0400010000,
    branch 0x4603b (s 3 (s 2 (d 0x144b0500110010) (d 0x144b0300110010) (d 0x618a000300110010)) (d 0x7360c00090008) (s 0 (d 0x14000000110010) (d 0x7586361400110010) (d 0x14000400110010))),
    branch 0x46426 (s 2 (d 0x160a000500090008) (d 0x160a1c0200090008) (d 0x160a000300090008)),
    straight 0x46a5f 0x4678400010000,straight 0x4720d 0x55f0500010000,straight 0x47425 0x5078300010000,
    branch 0x47630 (s 2 (d 0x3d8d0000000c0008) (d 0xc1a0500090008) (d 0x1a033d8d00090008)),
    straight 0x47a6f 0x5690500010000,straight 0x47c0a 0x4538400010000,
    branch 0x48624 (s 2 (d 0xc400300090008) (d 0x66d0a00090008) (d 0x36d0b000c0008)),
    branch 0x48872 (s 2 (d 0xc108500090008) (s 0 (d 0x15658500110010) (s 3 (d 0x16000100190018) (d 0x16660400190018) (d 0x1c660100190018)) (d 0x14000000110010)) (d 0x68f0003000d0008)),
    straight 0x48c7e 0x3885388200050000,
    branch 0x48e54 (s 2 (d 0xc168500090008) (d 0x60e0d00090008) (s 1 (d 0x14000100110010) (d 0x14018000110010) (d 0x15000500110010))),
    branch 0x49073 (s 2 (d 0x58200090008) (s 0 (d 0xe000400110010) (s 3 (d 0x16000100190018) (d 0x1d1a8000190018) (d 0x1600071f180018)) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (s 3 (d 0x37011f1800190018) (d 0x1c370700190018) (d 0x100131f1a0018)) (d 0x15000500110010))),
    straight 0x4a847 0x1f851f8000050000,straight 0x4aa7b 0x4a84000500040000,
    straight 0x4c64f 0x4488500010000,straight 0x4c810 0x40b8300010000,
    straight 0x4ce23 0x3a863a8300010000,
    branch 0x4da4a (s 3 (d 0xc448300090008) (s 1 (d 0x7493000500110010) (d 0xf440100110010) (d 0x15000100110010)) (d 0x748b000200090008)),
    straight 0x4e258 0x4298200010000,straight 0x4e648 0x4098200010000,
    branch 0x4f008 (s 2 (d 0x5283390d00090008) (d 0x6390d00090008) (d 0xc528500090008)),
    straight 0x4f655 0x5102510500010000,
    branch 0x4fc46 (s 2 (s 3 (s 2 (d 0x1d6d8200190018) (d 0x1e91000600190018) (d 0x3351d00190018)) (d 0xf87000700110010) (d 0x140f8300110010)) (d 0x6350d00090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4351d00190018) (d 0x1c150700190018) (s 0 (d 0x3352500210020) (d 0x7001b00250020) (d 0x241b0200210020))) (d 0x15000500110010))),
    straight 0x5002d 0x2882288500010000,
    branch 0x5026a (s 3 (d 0xd658200090008) (d 0x7660d00090008) (s 0 (d 0x14000000110010) (s 2 (d 0x1c068100190018) (d 0x30012661a0018) (d 0x686001200190018)) (d 0x14000400110010))),
    straight 0x5060e 0x7903000500040000,
    branch 0x51079 (s 2 (s 3 (s 2 (d 0x10851085141d001d) (d 0x60006141d001d) (d 0x3141800190018)) (d 0x14068300110010) (d 0x684000200110010)) (d 0x6140800090008) (d 0x1e05140800090008)),
    straight 0x5166b 0x3b073b0200010000,straight 0x51c7f 0x1385000500040000,
    straight 0x52451 0x4500300010000,
    branch 0x52a44 (s 3 (s 2 (d 0x146d8200110010) (d 0x1e93000600110010) (d 0x146d8400110010)) (d 0x70f8700090008) (d 0x1e8b000200090008)),
    straight 0x5303d 0x7605760000010000,straight 0x5387c 0x4183418400040000,
    straight 0x53a81 0x56e0700010000,straight 0x55035 0x6086608300010000,
    branch 0x5522f (s 2 (d 0xd500300090008) (d 0x67a0d00090008) (d 0xc500500090008)),
    branch 0x55a1d (s 2 (d 0xd0200090008) (d 0x6240900090008) (s 1 (d 0x14000100110010) (d 0x2e06241000150010) (d 0x15000500110010))),
    straight 0x55e71 0x4248200010000,straight 0x56c75 0x4984000500040000,
    straight 0x57063 0x5e80000500040000,straight 0x57603 0x2b032b0400010000,
    straight 0x57a6d 0x7384738300010000,
    branch 0x58420 (s 3 (d 0x54056a88000d0008) (d 0x76a8800090008) (d 0x6a8c5400000c0008)),
    branch 0x58e1e (s 2 (s 3 (d 0x140b8300110010) (d 0x70d9000140010) (d 0xd95000200140010)) (d 0x60d8d00090008) (d 0x22850d8800090008)),
    straight 0x59609 0x45f8400010000,straight 0x5b05e 0x47f8600010000,
    branch 0x5cc0f (s 2 (s 3 (d 0x14768100110010) (d 0x628b000700110010) (d 0x14768500110010)) (d 0x6370c00090008) (s 1 (d 0x14000100110010) (d 0x4581000b00150010) (d 0x15000500110010)))]

private def lenses269 := library 269
  [9059360,8535070,8535074,8010784,9317408,8530973,8530979,7744544,9309214,9309218,9047069,9047075,
    7998493,7998499,7736350,7736354,9301024,8514589,8514595,7728160,9034784,8510494,8510498,7986208,
    9071582,9071586,8023006,8023010,10103774,10103778,9055206,9055194,8006630,8006618,6958046,6958050,
    10087390,10087394,9038822,9038810,7990246,7990234,6941662,6941666,9022430,9022434,7973854,7973858,
    9341856,8555421,8555427,7768992,10120095,10120097,8809382,8809370,8285094,8285082,6974367,6974369,
    10632096,8534936,8534952,6437792,10099622,10099610,6953894,6953882,10619805,10619811,9309080,
    9309096,7736216,7736232,6425501,6425507,10091430,10091418,6945702,6945690,10607520,8510360,8510376,
    6413216,10070943,10070945,8760230,8760218,8235942,8235930,6925215,6925217,9276320,8489885,8489891,
    7703456,8563552,10128224,8555366,8555354,6982496,10644320,8547160,8547176,6450016,11144032,
    10619750,10619738,10095448,10095464,8522582,8522602,6949720,6949736,6425446,6425434,5901152,
    10595168,8498008,8498024,6400864,10062688,8489830,8489818,6916960,8481632,9091872,8567582,8567586,
    8043296,9874208,9612061,9612067,9349916,9349924,8563493,8563483,7777052,7777060,7514909,7514915,
    7252768,10128165,10128155,9866022,9866010,7244582,7244570,6982437,6982427,10644261,10644251,
    9857816,9857832,7236376,7236392,6449957,6449947,11164448,10640166,10640154,10115864,10115880,
    8542998,8543018,6970136,6970152,6445862,6445850,5921568,11160349,11160355,9325334,9325354,7752470,
    7752490,5917469,5917475,11156252,11156260,9583382,9583402,7486230,7486250,5913372,5913380,11414304,
    8530709,8530731,5647136,11406110,11406114,11143973,11143963,9833238,9833258,9046805,9046827,
    7998229,7998251,7211798,7211818,5901093,5901083,5638942,5638946,11397920,8514325,8514347,5630752,
    11131676,11131684,9558806,9558826,7461654,7461674,5888796,5888804,11127581,11127587,9292566,
    9292586,7719702,7719722,5884701,5884707,11123488,10599206,10599194,10074904,10074920,8502038,
    8502058,6929176,6929192,6404902,6404890,5880608,10595109,10595099,9808664,9808680,7187224,7187240,
    6400805,6400795,10062629,10062619,9800486,9800474,7179046,7179034,6916901,6916891,9792288,9530141,
    9530147,9267996,9268004,8481573,8481563,7695132,7695140,7432989,7432995,7170848,9001760,8477470,
    8477474,7953184]

private def rules269 : List Rule :=
  [straight 0x252 0x4378200010000,straight 0x4046e 0x4648600010000,
    branch 0x40c81 (s 2 (d 0xc088500090008) (d 0x6680e00090008) (d 0x680b000300090008)),
    straight 0x41085 0x904000500040000,straight 0x41a26 0x40f0300010000,
    branch 0x41e7c (s 3 (d 0xd408300090008) (d 0x7750e00090008) (d 0x2750e000c0008)),
    straight 0x42265 0x4008300010000,straight 0x42627 0x4288500010000,
    straight 0x42a4a 0x4586458300010000,straight 0x42c2c 0x7705770000040000,
    straight 0x44044 0x3207320200010000,
    branch 0x44228 (s 2 (d 0xd060300090008) (d 0x66e8e00090008) (d 0xc060500090008)),
    straight 0x44445 0x2584000500040000,straight 0x44635 0x2182218300010000,
    straight 0x44a80 0x4786478300010000,
    branch 0x44c0d (s 2 (d 0xc138500090008) (s 0 (d 0xc96538600110010) (s 3 (d 0x16000100190018) (d 0x1c6a8000190018) (s 2 (s 3 (d 0x2d508700290028) (d 0xcaf000100290028) (d 0x26000400290028)) (d 0x246d0600210020) (d 0xca7000500210020))) (d 0x14000000110010)) (d 0xc8f0003000d0008)),
    branch 0x44e13 (s 2 (d 0x470600090008) (d 0x61a0c00090008) (d 0x4703000300090008)),
    branch 0x45021 (s 3 (s 2 (s 3 (s 2 (d 0x11821182001c5c26) (d 0x6168800210020) (d 0x30003001c5c26)) (d 0x1683000700190018) (d 0x25c1f00190018)) (d 0x140f8500110010) (d 0x5c100f8300110010)) (d 0xd730400090008) (d 0x5c0e0002000d0008)),
    straight 0x45467 0x3286328200010000,straight 0x45816 0x8505850000040000,
    straight 0x45e5b 0x43c0500010000,
    branch 0x46462 (s 2 (d 0xc530200090008) (d 0x6868800090008) (d 0x5306000d000c0008)),
    straight 0x46a23 0x2c032c0400010000,straight 0x46e86 0x8280000500040000,
    branch 0x47a73 (s 3 (d 0x5989760400090008) (s 1 (d 0x5991000500110010) (s 2 (d 0x1d168600190018) (d 0x17168100190018) (s 3 (d 0xf870f8776180020) (d 0x1f0f8000210020) (d 0x4000476180020))) (d 0x14118000110010)) (d 0x598f000200090008)),
    branch 0x47c41 (s 2 (s 3 (d 0x4083101400110010) (d 0x7101600140010) (d 0x1014000200140010)) (d 0xc750400090008) (d 0x7502100e000c0008)),
    straight 0x47e7b 0x41c8200010000,
    branch 0x4806a (s 3 (s 2 (d 0x91c0300110010) (d 0x1c06000600110010) (d 0x4296000300110010)) (d 0x428e7f0400090008) (d 0xc7f0000090008)),
    branch 0x4823e (s 3 (s 2 (d 0x118211820f940014) (d 0x1688000600110010) (d 0x300030f940014)) (d 0x7168300090008) (d 0xc168400090008)),
    straight 0x48820 0x4358300010000,straight 0x4967d 0x54f0200010000,straight 0x49e83 0x4710400010000,
    branch 0x4a400 (s 2 (s 3 (d 0x14768400110010) (d 0x15768000110010) (d 0x3f8e000200140010)) (s 0 (d 0x3f12000400110010) (d 0xe760200110010) (d 0x14000000110010)) (d 0xc3f8300090008)),
    straight 0x4ae55 0x4238200010000,straight 0x4b068 0x4518300010000,
    straight 0x4b25f 0x802080500010000,straight 0x4b878 0x50d0300010000,
    straight 0x4c27e 0x45b0300010000,straight 0x4c432 0x4668200010000,
    branch 0x4c66b (s 3 (d 0xd2e0500090008) (d 0x74a0800090008) (d 0x4a0f000200090008)),
    straight 0x4ce2a 0x3b013b0400050000,
    branch 0x4d058 (s 2 (s 3 (d 0x4c97068200110010) (d 0x4c97000700110010) (d 0x15068400110010)) (d 0x4c89700500090008) (d 0x4c8f000300090008)),
    straight 0x4dc02 0x4748300010000,straight 0x4de42 0x1b071b0500010000,
    straight 0x4e63d 0x4386438300010000,
    branch 0x4f05c (s 3 (d 0xc778500090008) (d 0xe8f778100090008) (d 0xe8f000200090008)),
    branch 0x4f80f (s 2 (d 0xc568200090008) (d 0x67a0900090008) (s 1 (d 0x14000100110010) (d 0x686001500140010) (d 0x15000500110010))),
    branch 0x50206 (s 2 (s 3 (d 0x7104001500140010) (s 1 (d 0x1c000500190018) (d 0x1d078000190018) (d 0x1c000100190018)) (d 0x4c09000200110010)) (d 0x6640900090008) (d 0x4c05640900090008)),
    straight 0x50c37 0x4658400010000,straight 0x51008 0x4068200010000,
    branch 0x5144f (s 2 (d 0x46886e0500090008) (d 0xc6e0100090008) (d 0x34688000c0008)),
    straight 0x51a25 0x4778500010000,
    branch 0x51e61 (s 2 (d 0x6f0f4302000c0008) (d 0x66f0f00090008) (d 0x6f0f0003000d0008)),
    straight 0x5204b 0x4807480200010000,straight 0x5243f 0x4208300010000,
    straight 0x5382d 0x8585858000010000,
    branch 0x54463 (s 2 (s 3 (s 2 (d 0x1385138550990019) (d 0x6000650990019) (d 0x3509c00190018)) (d 0x140c8300110010) (d 0xc84000200110010)) (d 0x5089158400090008) (d 0xd158200090008)),
    straight 0x54640 0x46e0500010000,straight 0x55011 0x5088500010000,straight 0x55c59 0x4018200010000,
    straight 0x5642f 0x3902390500010000,straight 0x57057 0x4290200010000,
    branch 0x57a12 (s 2 (d 0x49092d8400090008) (d 0x6490c00090008) (d 0x32d8149090008)),
    straight 0x58615 0x45a0300010000,
    branch 0x59022 (s 2 (s 3 (s 2 (d 0x1d2a8400190018) (d 0x68311001c0018) (d 0x3191c00190018)) (d 0x14488700110010) (d 0x15488300110010)) (d 0x6190c00090008) (s 1 (d 0x14000100110010) (d 0x1915580500140010) (d 0x15000500110010))),
    straight 0x5966f 0x42b0500010000,straight 0x5c071 0x4678500010000,
    straight 0x5f650 0x7604760100010000]

private def lenses271 := library 271
  [9333727,9333729,8809437,8809443,8285149,8285155,7760863,7760865,10107871,10107873,8797158,8797146,
    8272870,8272858,6962143,6962145,10099677,10099683,9313254,9313242,7740390,7740378,6953949,6953955,
    10091485,10091491,9305062,9305050,7732198,7732186,6945757,6945763,10083295,10083297,8772582,
    8772570,8248294,8248282,6937567,6937569,9284575,9284577,8760285,8760291,8235997,8236003,7711711,
    7711713,9862047,9862049,8813477,8813467,8289189,8289179,7240607,7240609,10378143,10378145,9853861,
    9853851,8805287,8805273,8280999,8280985,7232421,7232411,6708127,6708129,10361765,10361755,9837479,
    9837465,7216039,7216025,6691749,6691739,10353573,10353563,9829287,9829273,7207847,7207833,6683557,
    6683547,10337183,10337185,9812901,9812891,8764327,8764313,8240039,8240025,7191461,7191451,6667167,
    6667169,9804703,9804705,8756133,8756123,8231845,8231835,7183263,7183265,8825695,8825697,8301407,
    8301409,10386270,10386274,9075559,9075545,8026983,8026969,6716254,6716258,10365799,10365785,
    6695783,6695769,11148127,11148129,8788822,8788842,8264534,8264554,5905247,5905249,11139935,
    11139937,8780630,8780650,8256342,8256362,5897055,5897057,10349415,10349401,6679399,6679385,
    10328926,10328930,9018215,9018201,7969639,7969625,6658910,6658914,8743775,8743777,8219487,8219489,
    9878238,9878242,9091813,9091803,8043237,8043227,7256798,7256802,10398431,10398433,9874149,9874139,
    8825575,8825561,8301287,8301273,7252709,7252699,6728415,6728417,11172575,11172577,8813270,8813290,
    8288982,8289002,5929695,5929697,11426526,11426530,11164389,11164379,9853654,9853674,9067221,
    9067243,8018645,8018667,7232214,7232234,5921509,5921499,5659358,5659362,11414235,9841387,7219925,
    5647077,11148007,11147993,10361558,10361578,6691542,6691562,5905127,5905113,11139815,11139801,
    10353366,10353386,6683350,6683370,5896935,5896921,11397851,9825003,7203541,5630693,11123429,
    11123419,9812694,9812714,7191254,7191274,5880549,5880539,11115231,11115233,8755926,8755946,8231638,
    8231658,5872351,5872353,10316511,10316513,9792229,9792219,8743655,8743641,8219367,8219353,7170789,
    7170779,6646495,6646497,10918557,10918563,9345687,9345705,7772823,7772841,6199965,6199971,10893975,
    10893993,6175383,6175401,10869399,10869417,6150807,6150825,10844829,10844835,9271959,9271977,
    7699095,7699113,6126237,6126243]

private def rules271 : List Rule :=
  [branch 0x40a28 (s 3 (s 2 (d 0x29924b8500110010) (d 0x2992000600110010) (d 0x2990000300110010)) (d 0x298a3c0200090008) (d 0xd3c0400090008)),
    straight 0x41036 0x2007200200010000,straight 0x41415 0x45c0300010000,
    branch 0x4186f (s 2 (d 0x6d090000000c0008) (d 0x66d0900090008) (d 0x75856d0900090008)),
    straight 0x41c85 0x4648700010000,straight 0x41e63 0x4760400010000,
    branch 0x42025 (s 2 (d 0xd558600090008) (d 0x6040c00090008) (s 1 (d 0x14000100110010) (d 0x7f05041400110010) (d 0x15000500110010))),
    straight 0x42473 0x4740300010000,straight 0x42649 0x3903390600010000,
    straight 0x42823 0x4148400010000,
    branch 0x42a0a (s 2 (d 0x3104518e51890008) (s 0 (d 0x5196000400110010) (d 0x5196030100110010) (d 0x14000000110010)) (d 0x518e000300090008)),
    straight 0x42c51 0x5068300010000,straight 0x4321b 0x5c825c8700040000,
    branch 0x43430 (s 2 (d 0x4b853c0800090008) (d 0x63c0800090008) (d 0x4b81000300090008)),
    straight 0x43619 0x45d0300010000,straight 0x4381d 0x2e822e8500010000,
    straight 0x43a1c 0x2f002f0000040001,straight 0x43e4e 0x4120200010000,
    straight 0x44234 0x46c0000010000,straight 0x45005 0x4330400010000,straight 0x45e3b 0x5348300010000,
    straight 0x4601a 0x4478500010000,straight 0x46278 0x3103310400010000,
    branch 0x46821 (s 3 (d 0xc878000090008) (d 0x7878400090008) (d 0x798b0002000d0008)),
    straight 0x46c08 0x4278300010000,straight 0x47260 0x3687368200010000,
    straight 0x4747e 0x6704670300010000,
    branch 0x4762f (s 2 (d 0x3d0f388200090008) (d 0x6388600090008) (d 0x3d0f000300090008)),
    branch 0x47c52 (s 2 (d 0xd760400090008) (s 0 (d 0x8210000400110010) (d 0x15138300110010) (d 0x14000000110010)) (d 0x8208000300090008)),
    straight 0x48281 0x45b8700010000,straight 0x4847a 0x4090300010000,
    straight 0x48c5d 0x1f861f8300010000,straight 0x49869 0x5850100010000,
    straight 0x49a71 0x54e0300010000,straight 0x49c1f 0x50a8300010000,
    straight 0x4a076 0x7d877d8600010000,straight 0x4a216 0x40e0200010000,
    straight 0x4a43e 0x8580000500040000,straight 0x4a658 0x5620200010000,
    straight 0x4b662 0x43c8300010000,straight 0x4ba46 0x4280200010000,
    branch 0x4bc66 (s 3 (d 0xd1e8300090008) (d 0x71e8700090008) (d 0x320b000200090008)),
    straight 0x4c45b 0x3507350200010000,straight 0x4c60f 0x47b8000010000,
    straight 0x4d24c 0x47f8600010000,
    branch 0x4d872 (s 2 (d 0xc860100090008) (d 0x768d860500090008) (d 0x768d000300090008)),
    straight 0x4de0c 0x45e8600010000,straight 0x4e46c 0x45a0400010000,straight 0x4ec50 0x4810700010000,
    straight 0x4f031 0x4218200010000,straight 0x4f886 0x3d833d8400010000,
    straight 0x50241 0x5520300010000,straight 0x50c7c 0x3e023e0700010000,
    straight 0x5140e 0x7881000500040000,straight 0x5223a 0x5580700010000,
    branch 0x52a42 (s 2 (s 3 (d 0x8878000110010) (d 0x14878400110010) (d 0x1613000200110010)) (d 0xc798100090008) (d 0x7987000300090008)),
    straight 0x53812 0x6b046b0300010000,straight 0x53c4d 0x6c846c8300040000,
    straight 0x5525e 0x2a062a0400010000,straight 0x55e39 0x4684000500040000,
    straight 0x56e53 0x44d0700010000,straight 0x57011 0x40f8200010000,
    straight 0x58c13 0x3b033b0400010000,
    branch 0x5a422 (s 3 (d 0xc1d0300090008) (d 0x7340900090008) (s 0 (d 0x14000000110010) (d 0x6083000a00150010) (d 0x14000400110010))),
    straight 0x5d410 0x505000500040000,straight 0x5d814 0x4138400010000,
    straight 0x5da3d 0x51c8500010000,straight 0x5fc57 0x5020300010000]

private def lenses277 := library 277
  [9063455,9063457,8801310,8801314,8277022,8277026,8014879,8014881,9579551,9579553,8793116,8793124,
    8268828,8268836,7482399,7482401,9575454,9575458,9051164,9051172,8002588,8002596,7478302,7478306,
    9567262,9567266,9042972,9042980,7994396,7994404,7470110,7470114,9563167,9563169,8776732,8776740,
    8252444,8252452,7466015,7466017,9030687,9030689,8768542,8768546,8244254,8244258,7982111,7982113,
    9595872,8547292,8547300,7498720,10111968,8539110,8539098,6966240,10095580,10095588,9571302,9571290,
    7474150,7474138,6949852,6949860,10079200,8506342,8506330,6933472,9546720,8498140,8498148,7449568,
    8559520,9603999,9604001,8817564,8817572,8293276,8293284,7506847,7506849,9599900,9599908,7502748,
    7502756,10120093,10120099,9333670,9333658,7760806,7760794,6974365,6974371,10636191,10636193,
    10374044,10374052,9587623,9587609,8801176,8801192,8276888,8276904,7490471,7490457,6704028,6704036,
    6441887,6441889,10107814,10107802,6962086,6962074,10623900,10623908,9575320,9575336,7478168,
    7478184,6429596,6429604,10881952,8522647,8522665,6163360,10615708,10615716,9567128,9567144,7469976,
    7469992,6421404,6421412,10083238,10083226,6937510,6937498,10603423,10603425,10341276,10341284,
    9554855,9554841,8768408,8768424,8244120,8244136,7457703,7457689,6671260,6671268,6409119,6409121,
    10070941,10070947,9284518,9284506,7711654,7711642,6925213,6925219,9542556,9542564,7445404,7445412,
    9538463,9538465,8752028,8752036,8227740,8227748,7441311,7441313,8485792,9087838,9087842,8039262,
    8039266,10120038,10120026,6974310,6974298,11152222,11152226,9055062,9055082,8006486,8006506,
    5909342,5909346,11135838,11135842,9038678,9038698,7990102,7990122,5892958,5892962,10070886,
    10070874,6925158,6925146,9005918,9005922,7957342,7957346,10132252,10132260,9607974,9607962,7510822,
    7510810,6986524,6986532,10906396,10906404,9595671,9595689,7498519,7498537,6187804,6187812,10898214,
    10898202,10111767,10111785,6966039,6966057,6179622,6179610,10865446,10865434,10078999,10079017,
    6933271,6933289,6146854,6146842,10857244,10857252,9546519,9546537,7449367,7449385,6138652,6138660,
    10058524,10058532,9534246,9534234,7437094,7437082,6912796,6912804,10652327,10652313,10390168,
    10390184,6720152,6720168,6458023,6458009,10648216,10648232,6453912,6453928,10590872,10590888,
    6396568,6396584,10586791,10586777,10324632,10324648,6654616,6654632,6392487,6392473]

private def rules277 : List Rule :=
  [branch 0x23c (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x5a864c9b3e2f0028) (d 0x600065f880009) (d 0x3e2e5a8200290028)) (d 0x73e2100210020) (d 0x255f8500210020)) (d 0x1c808300190018) (d 0x33e1900190018)) (s 1 (d 0x1c000500190018) (s 2 (d 0x2b19000000210020) (d 0x5170100210020) (d 0x17063e2100210020)) (d 0x1c000100190018)) (d 0x84c8400110010)) (d 0x63e0900090008) (s 1 (d 0x14000100110010) (d 0x14318600110010) (d 0x15000500110010))),
    straight 0x4064e 0x42a0600010000,straight 0x41666 0x2786278300010000,
    branch 0x42283 (s 2 (d 0xc548500090008) (d 0x62d8e00090008) (d 0x54812d8e00090008)),
    branch 0x42465 (s 2 (d 0x51817d8b00090008) (d 0x67d8f00090008) (s 1 (d 0x14000100110010) (d 0x147b8600110010) (d 0x15000500110010))),
    straight 0x42644 0x4104000500040000,straight 0x42a4d 0x6c016c0500050000,
    straight 0x42c1e 0x4788200010000,
    branch 0x43072 (s 2 (s 3 (s 2 (d 0x1d018200190018) (d 0x186000600190018) (d 0x34d1800190018)) (d 0x14120300110010) (d 0x14120500110010)) (d 0xd368200090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x6286001d001c0018) (s 0 (d 0x24598200210020) (d 0x7001b00250020) (d 0x5987598762880009))) (d 0x15000500110010))),
    straight 0x4345c 0x4460500010000,straight 0x43c16 0x4720200010000,straight 0x43e36 0x5150500010000,
    straight 0x44486 0x40f8200010000,straight 0x44830 0x5906590300010000,
    straight 0x45638 0x4560400010000,straight 0x45a51 0x4018200010000,
    branch 0x46024 (s 2 (s 3 (s 2 (d 0x1c0d0300190018) (d 0x5f9f000600190018) (d 0x3608b00190018)) (d 0x75f9200150010) (d 0x14608400110010)) (d 0x600065f880009) (d 0x5f8f5a8200090008)),
    branch 0x4623f (s 3 (d 0x2902680d00090008) (d 0x7680d00090008) (s 0 (d 0x14000000110010) (d 0x146a0500110010) (d 0x14000400110010))),
    straight 0x46a79 0x4878500010000,
    branch 0x46c1f (s 2 (d 0xc148500090008) (d 0x6078d00090008) (d 0x1481000300090008)),
    branch 0x46e81 (s 2 (s 3 (d 0x2413298700110010) (d 0x2412000700110010) (d 0x2413000200110010)) (d 0x6678600090008) (d 0xc678300090008)),
    branch 0x4702b (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x200d0300290028) (d 0x2d0d0500290028) (d 0x4cab0003002c0028)) (d 0x74ca34ca10020) (d 0x5f90608400210020)) (d 0x600065f880009) (d 0x1c5a8200190018)) (d 0x75f8300150010) (d 0x145f8500110010)) (d 0xd808300090008) (d 0x80850003000d0008)),
    branch 0x47276 (s 2 (d 0x710300090008) (d 0xc710700090008) (d 0x30f0c000c0008)),
    branch 0x47800 (s 2 (d 0x4301000500090008) (d 0xc430500090008) (d 0x3248e000c0008)),
    straight 0x47a6a 0x1183118400010000,straight 0x48273 0x8385838200050000,
    branch 0x48813 (s 3 (s 2 (d 0x9148500110010) (d 0x4997000600140010) (d 0x3148100140010)) (d 0xc078200090008) (d 0x784498f00090008)),
    branch 0x48c4b (s 3 (d 0xc0f8200090008) (d 0xc0f8400090008) (d 0x620a000200090008)),
    straight 0x49289 0x4218200010000,
    branch 0x4947f (s 2 (s 3 (d 0x141d8300110010) (d 0x141d8500110010) (d 0x2439143900010)) (d 0xd3c8200090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x4b03001300190018) (d 0x4b06001d001c0018)) (d 0x15000500110010))),
    straight 0x49646 0x6184000500040000,
    branch 0x4983a (s 3 (s 2 (s 3 (s 2 (d 0x25340300210020) (d 0x6392400210020) (d 0x3921000300250020)) (d 0x1c830200190018) (d 0x1d830600190018)) (d 0x143a0200110010) (d 0x3391400150010)) (d 0x7390c00090008) (s 0 (d 0x14000000110010) (s 2 (d 0x4306391c00190018) (d 0x4302391c00190018) (d 0x12000039190018)) (d 0x14000400110010))),
    straight 0x49c03 0x4683468100010000,straight 0x4a06d 0x107010200010000,
    straight 0x4a22d 0x4090300010000,
    branch 0x4ae62 (s 2 (d 0x890b4b8400090008) (s 0 (d 0x8913000400110010) (d 0x89137a8300110010) (d 0x14000000110010)) (d 0x890b000300090008)),
    straight 0x4b664 0x6003600400010000,
    branch 0x4b81a (s 2 (d 0x2a8b2a8c0008) (d 0x62a8b00090008) (d 0x6a830003000d0008)),
    straight 0x4ba88 0x1d05000500040000,straight 0x4c042 0x5718200010000,
    straight 0x4c457 0x5848200010000,straight 0x4c85b 0x5887588200010000,
    branch 0x4cc0b (s 2 (s 3 (s 2 (d 0x3f1f1d0500190018) (d 0x381600063f1f0018) (d 0x1c1d0300190018)) (d 0x73f1200150010) (d 0x40043f1000110010)) (d 0x63f0a00090008) (d 0xd380200090008)),
    branch 0x4d43d (s 3 (d 0xb0a5e8200090008) (d 0xc5e8400090008) (d 0xb0a000200090008)),
    branch 0x4e418 (s 2 (s 3 (s 2 (s 3 (d 0x5a07451a2ea60020) (d 0x7000763090008) (d 0x255a0300210020)) (d 0x2e9e000600190018) (d 0x1c630400190018)) (d 0x2e90000700110010) (d 0x2e96000200110010)) (s 0 (d 0x14060100110010) (s 3 (d 0x2e9e000100190018) (d 0x1d158000190018) (d 0x16158700190018)) (d 0x14000000110010)) (d 0xd450500090008)),
    branch 0x4e875 (s 2 (s 3 (s 2 (s 3 (d 0x4e805c9d64a10020) (d 0x244e8400210020) (d 0x338e000200210020)) (d 0x10338300190018) (d 0x3649900190018)) (d 0x6490000700110010) (d 0x15880400110010)) (d 0xc5c8200090008) (s 1 (d 0x14000100110010) (d 0xb81000b00110010) (d 0x15000500110010))),
    straight 0x4ea74 0x6500650000040001,straight 0x4f082 0x46f8300010000,
    straight 0x50237 0x4220400010000,straight 0x50478 0x5690300010000,
    straight 0x50611 0x4301000500040000,straight 0x50c22 0x5170500010000,
    straight 0x51249 0x51e8300010000,straight 0x51a5d 0x5238500010000,
    branch 0x52c4a (s 2 (d 0x4b024f8e000c0008) (d 0x64f8800090008) (d 0x4b05000300090008)),
    straight 0x52e6e 0x5258300010000,
    branch 0x53835 (s 2 (s 3 (s 2 (s 3 (d 0x8aa20a0500210020) (d 0x78aa700210020) (d 0x180a0300210020)) (d 0x1c5f0200190018) (d 0x38a9f00190018)) (d 0x15640400110010) (d 0x200025e0e000d)) (d 0xc5e0300090008) (d 0x35e05000c0008)),
    straight 0x53e39 0x702070500010000,straight 0x54441 0x8880888200040000,
    straight 0x5485e 0x3a85000500040000,straight 0x54e7e 0x4c024c0500010000,
    branch 0x55050 (s 2 (d 0x40200090008) (d 0x6040600090008) (d 0x405000300090008)),
    straight 0x55c20 0x4478200010000,straight 0x56012 0x4728200010000,
    straight 0x56e71 0x4903490400010000,straight 0x59015 0x47c0500010000,
    straight 0x5a660 0x46c8300010000,straight 0x5ac31 0x4780500010000,
    straight 0x5b64c 0x5405540000050000,straight 0x5ea67 0x4703470100010000]

private def lenses281 := library 281
  [8543264,9325600,8539165,8539171,7752736,9583648,8535068,8535076,7486496,9833504,9571357,9571363,
    9309212,9309220,8522789,8522779,7736348,7736356,7474205,7474211,7212064,9559072,8510492,8510500,
    7461920,9292832,8506397,8506403,7719968,8502304,9595870,9595874,9071580,9071588,8023004,8023012,
    7498718,7498722,10111966,10111970,9063398,9063386,8014822,8014810,6966238,6966242,10103772,
    10103780,9579494,9579482,7482342,7482330,6958044,6958052,10087388,10087396,9563110,9563098,7465958,
    7465946,6941660,6941668,10079198,10079202,9030630,9030618,7982054,7982042,6933470,6933474,9546718,
    9546722,9022428,9022436,7973852,7973860,7449566,7449570,9083808,8559518,8559522,8035232,10124192,
    8551334,8551322,6978464,10382240,8547239,8547225,6712224,10890144,8530839,8530857,6171552,10881950,
    10881954,10357670,10357658,10095527,10095513,9046935,9046953,7998359,7998377,6949799,6949785,
    6687654,6687642,6163358,6163362,10873760,8514455,8514473,6155168,10333088,8498087,8498073,6663072,
    10066848,8493990,8493978,6921120,9010080,8485790,8485794,7961504,9616160,8567580,8567588,7519008,
    10136351,10136353,8825638,8825626,8301350,8301338,6990623,6990625,10652445,10652451,9341720,
    9341736,7768856,7768872,6458141,6458147,11168543,11168545,8809238,8809258,8284950,8284970,5925663,
    5925665,11422496,8538901,8538923,5655328,10631960,10631976,6437656,6437672,11148070,11148058,
    10099478,10099498,6953750,6953770,5905190,5905178,11406108,11406116,9571093,9571115,7473941,
    7473963,5638940,5638948,11139878,11139866,10091286,10091306,6945558,6945578,5896998,5896986,
    10607384,10607400,6413080,6413096,11389728,8506133,8506155,5622560,11119391,11119393,8760086,
    8760106,8235798,8235818,5876511,5876513,10586909,10586915,9276184,9276200,7703320,7703336,6392605,
    6392611,10054431,10054433,8743718,8743706,8219430,8219418,6908703,6908705,9526048,8477468,8477476,
    7428896,10922656,8563351,8563369,6204064,11180704,10656422,10656410,10132120,10132136,8559254,
    8559274,6986392,6986408,6462118,6462106,5937824,10914470,10914458,10128023,10128041,6982295,
    6982313,6195878,6195866,10906264,10906280,10644119,10644137,6449815,6449833,6187672,6187688,
    11143831,10881706,6163094,5900969,10857112,10857128,10594967,10594985,6400663,6400681,6138520,
    6138536,10848934,10848922,10062487,10062505,6916759,6916777,6130342,6130330,10582694,10582682,
    10058392,10058408,6912664,6912680,6388390,6388378]

private def rules281 : List Rule :=
  [straight 0x235 0x785078500050004,
    branch 0x4021d (s 2 (s 3 (d 0x142d0200110010) (s 1 (d 0x1c000500190018) (d 0x6f996003001c0018) (d 0x1c000100190018)) (d 0x6f91000200110010)) (d 0x66f8d00090008) (d 0x6f890003000d0008)),
    straight 0x40429 0x53c0500010000,straight 0x40649 0x4608300010000,
    branch 0x40847 (s 3 (d 0xe0a2d0200090008) (s 1 (d 0xe12600700110010) (d 0xe13600300110010) (d 0x15000100110010)) (d 0x2d04000200090008)),
    straight 0x40e88 0x4380200010000,
    branch 0x41470 (s 3 (s 2 (d 0x14578600110010) (d 0x4417000600110010) (d 0x4417000300110010)) (d 0x440f6d0500090008) (d 0x440f000200090008)),
    branch 0x41861 (s 2 (s 3 (s 2 (s 3 (d 0xd540300210020) (d 0x7181a00210020) (d 0x1126000200210020)) (d 0x6111e001c0018) (d 0x3181200190018)) (d 0x1116548400110010) (d 0x14548200110010)) (d 0xc180500090008) (d 0x110e000300090008)),
    straight 0x41a77 0x4620500010000,
    branch 0x4227a (s 3 (s 2 (s 3 (d 0x1d588000190018) (d 0x7461e001c0018) (d 0x1c588400190018)) (d 0x4611000600140010) (d 0x4303001500140010)) (d 0xc6c8400090008) (d 0x6c80460900090008)),
    straight 0x42655 0x45a0500010000,straight 0x42e22 0x2282228000010000,
    straight 0x4328a 0x4630300010000,straight 0x4382d 0x4418700010000,
    straight 0x43a01 0x7185000500040000,straight 0x43c89 0x48b0500010000,
    straight 0x43e40 0x4370400010000,straight 0x4425c 0x4806480300010000,
    straight 0x44417 0x4270400010000,straight 0x44a3f 0x8605860000010000,
    loopAt 0x45065 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x378b7d0300090008) (s 0 (d 0x15850200110010) (s 3 (d 0x379b000100190018) (d 0x379b2e0100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x378b000300090008)),
    straight 0x45202 0x4360200010000,
    branch 0x4547c (s 3 (s 2 (s 3 (d 0x1c540300190018) (d 0x181f0007001d0018) (s 0 (d 0x1827000000210020) (s 2 (d 0x12000500290028) (d 0x182f000300290028) (d 0x182f100600290028)) (d 0x24188700210020))) (d 0x1817000600110010) (d 0x1812000300110010)) (d 0xc548400090008) (d 0x180f548200090008)),
    straight 0x4644d 0x4003400600040000,straight 0x46a00 0x4008200010000,
    straight 0x47466 0x48c0500010000,straight 0x47a67 0x4890000010000,
    straight 0x4801f 0x3e023e0500010000,
    branch 0x48c58 (s 2 (s 3 (s 2 (s 3 (d 0x24588000210020) (d 0x7461e00210020) (d 0xd23000200210020)) (d 0xd1b000600190018) (d 0x1c430300190018)) (d 0xd12000700110010) (d 0xd13000200110010)) (s 0 (d 0xd12648200110010) (d 0xd13648700110010) (d 0x14000000110010)) (d 0xc460300090008)),
    straight 0x48e04 0x984000500040000,straight 0x49203 0x4578600010000,
    straight 0x49871 0x4787478200010000,straight 0x4a081 0x8303830100010000,
    straight 0x4a874 0x1a041a0600040000,
    branch 0x4aa13 (s 2 (d 0xc560100090008) (d 0x6438d00090008) (d 0xc560500090008)),
    straight 0x4b046 0x4048400010000,
    loopAt 0x4b821 ⟨⟨1610,1063,-1030⟩,⟨-1145,-70,-1862⟩,⟨-938,1910,505⟩⟩ 2187 ⟨-41,1,24⟩ ⟨0,1,0⟩ (s 2 (s 3 (s 2 (s 3 (s 2 (d 0x11161e8200290028) (d 0x1e8554a500290028) (s 1 (d 0x34000100310030) (s 3 (d 0x454b500390038) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩) (d 0x304f8700390038)) (d 0x28000500310030))) (d 0x75da000210020) (d 0x24258400210020)) (d 0x1102549500190018) (d 0x35d9800190018)) (d 0x14180500110010) (d 0x8180300110010)) (d 0x65d8800090008) (d 0xd548200090008)),
    straight 0x4c030 0x3a023a0500010000,straight 0x4c20c 0x4178300010000,
    straight 0x4cc3a 0x5848400010000,straight 0x4ce3d 0x58c8500010000,
    branch 0x4d84a (s 2 (d 0x62886105000c0008) (d 0x6628800090008) (d 0x6102628e000d0008)),
    branch 0x4da75 (s 3 (d 0xc760200090008) (d 0x71f8800090008) (d 0x76041f8800090008)),
    straight 0x4e00a 0x5987598500010000,straight 0x4e24c 0x45e0500010000,
    branch 0x4e854 (s 2 (d 0xc4b0300090008) (d 0x6208900090008) (d 0x4b07208900090008)),
    straight 0x4ea6d 0x4130200010000,straight 0x4ec5e 0x43f8700010000,
    straight 0x4ee0d 0x4482000500040000,straight 0x4f08c 0x3b023b0500010000,
    branch 0x4f411 (s 3 (s 2 (d 0x15600200110010) (d 0x4591000600110010) (d 0x6508000300110010)) (s 1 (d 0x4591000500110010) (d 0xf518200110010) (d 0x15000100110010)) (d 0xc650400090008)),
    straight 0x51878 0x43d0400010000,
    branch 0x51e19 (s 2 (s 3 (d 0x5c125c8400110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x5c22000000210020) (d 0x5c22258100210020) (d 0x5c22000600210020)) (d 0x1c000100190018)) (d 0x5c12000200110010)) (d 0x65c0f00090008) (d 0x5c0a000300090008)),
    straight 0x5201e 0x8502850500010000,straight 0x52207 0x3384000500040000,
    straight 0x52426 0x8283828400010000,straight 0x53050 0x4880500010000,
    straight 0x5367e 0x7407740200010000,
    branch 0x53a2a (s 3 (d 0xc1c0300090008) (d 0x7250900090008) (s 0 (d 0x14000000110010) (s 2 (d 0x5001200190018) (s 3 (d 0x25215a8000240020) (d 0x24000100210020) (d 0x5a87001a00210020)) (d 0x5106001d001c0018)) (d 0x14000400110010))),
    straight 0x55657 0x2185000500040000,straight 0x56828 0x43f0400010000,
    straight 0x56c5f 0x4038200010000,straight 0x57463 0x903090400040000,
    straight 0x57676 0x5f815f8400050000,
    branch 0x5846e (s 3 (d 0xc7e8600090008) (d 0x190f7e8200090008) (d 0x2190f000c0008)),
    straight 0x59832 0x4558500010000,straight 0x59e6c 0x45b8600010000,straight 0x5b425 0x48d0000010000,
    straight 0x5d260 0x3482348500010000,
    branch 0x5d81c (s 3 (d 0x618f608300090008) (d 0x7618800090008) (d 0x61890002000d0008)),
    straight 0x5e687 0x4870500010000,
    loopAt 0x6301d ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6708300090008) (d 0x70860003000d0008))]

private def lenses283 := library 283
  [8805407,8805409,8281119,8281121,9321501,9321507,7748637,7748643,9837599,9837601,8789029,8789019,
    8264741,8264731,7216159,7216161,9829407,9829409,8780837,8780827,8256549,8256539,7207967,7207969,
    9296925,9296931,7724061,7724067,8764447,8764449,8240159,8240161,9337824,8551389,8551395,7764960,
    10370016,8535015,8535001,6700000,10357725,10357731,9309159,9309145,7736295,7736281,6687709,6687715,
    10345440,8510439,8510425,6675424,9280480,8494045,8494051,7707616,10390367,10390369,9866085,9866075,
    8817511,8817497,8293223,8293209,7244645,7244635,6720351,6720353,10648415,10648417,10386268,
    10386276,9599847,9599833,8813400,8813416,8289112,8289128,7502695,7502681,6716252,6716260,6454111,
    6454113,10640229,10640219,9853784,9853800,7232344,7232360,6445925,6445915,10373991,10373977,
    6703975,6703961,10623847,10623833,10361688,10361704,6691672,6691688,6429543,6429529,10615655,
    10615641,10353496,10353512,6683480,6683496,6421351,6421337,10341223,10341209,6671207,6671193,
    10599269,10599259,9812824,9812840,7191384,7191400,6404965,6404955,10591071,10591073,10328924,
    10328932,9542503,9542489,8756056,8756072,8231768,8231784,7445351,7445337,6658908,6658916,6396767,
    6396769,10324831,10324833,9800549,9800539,8751975,8751961,8227687,8227673,7179109,7179099,6654815,
    6654817,9354013,9354019,7781149,7781155,10394397,10394403,9345831,9345817,7772967,7772953,6724381,
    6724387,10910493,10910499,9337623,9337641,7764759,7764777,6191901,6191907,11418397,11418403,
    10894119,10894105,10369815,10369833,9321237,9321259,7748373,7748395,6699799,6699817,6175527,
    6175513,5651229,5651235,11393821,11393827,10869543,10869529,10345239,10345257,9296661,9296683,
    7723797,7723819,6675223,6675241,6150951,6150937,5626653,5626659,10853149,10853155,9280279,9280297,
    7707415,7707433,6134557,6134563,10320669,10320675,9272103,9272089,7699239,7699225,6650653,6650659,
    9263901,9263907,7691037,7691043,9878236,9878244,9616101,9616091,7518949,7518939,7256796,7256804,
    10918624,8559319,8559337,6200032,10390247,10390233,6720231,6720217,10648295,10648281,10386136,
    10386152,6716120,6716136,6453991,6453977,11426524,11426532,9591509,9591531,7494357,7494379,5659356,
    5659364,11422427,9849579,7228117,5655269,10881751,10881769,6163159,6163177,11389659,9816811,
    7195349,5622501,10590951,10590937,10328792,10328808,6658776,6658792,6396647,6396633,10324711,
    10324697,6654695,6654681,10844896,8485591,8485609,6126304]

private def rules283 : List Rule :=
  [straight 0x4027f 0x4838600010000,straight 0x4046d 0x42d8400010000,
    straight 0x40829 0x2687268200010000,straight 0x40a5c 0x1984000500040000,
    straight 0x40c17 0x4568300010000,straight 0x40e45 0x41f8200010000,
    branch 0x4101c (s 3 (s 2 (s 3 (d 0x1c100500190018) (d 0x50980007001d0018) (d 0x24710509d0018)) (d 0x14218200110010) (d 0x15218600110010)) (d 0x7508d00090008) (d 0xc470500090008)),
    straight 0x41216 0x7387738200010000,
    branch 0x41684 (s 2 (s 3 (d 0x14100500110010) (d 0x7471200150010) (d 0x4710000247170010)) (d 0xc218200090008) (d 0x2186000d000c0008)),
    branch 0x41867 (s 2 (d 0x310b000500090008) (d 0xc360500090008) (d 0x310b000300090008)),
    straight 0x41a87 0x3d843d8300010000,
    branch 0x41c36 (s 3 (d 0xc220200090008) (d 0x70f0800090008) (d 0x20f0a000c0008)),
    straight 0x41e76 0x2706270300010000,straight 0x4263c 0x4238300010000,
    branch 0x4283e (s 3 (d 0xd160400090008) (d 0x77a8c00090008) (d 0xc160200090008)),
    straight 0x42c09 0x5820200010000,straight 0x42e06 0x4d03000500040000,
    straight 0x43808 0x6005600000010000,straight 0x43a3f 0x47d0300010000,
    straight 0x4423d 0x4278200010000,
    branch 0x44c80 (s 3 (d 0xc1f8200090008) (s 1 (d 0x6b13000500110010) (s 2 (d 0x17000000190018) (d 0x1d010000190018) (d 0x17010500190018)) (d 0x14490600110010)) (d 0x6b0b000200090008)),
    straight 0x44e5a 0x7d837d8600010000,straight 0x45053 0x1802180300010000,
    straight 0x45204 0x4360300010000,straight 0x45466 0x4550200010000,
    branch 0x4582d (s 2 (d 0xc0a8500090008) (d 0x60a8200090008) (d 0x30a81000c0008)),
    branch 0x45a2c (s 3 (s 2 (d 0x141c8300110010) (d 0x317000600110010) (d 0x30f8b00150010)) (s 1 (d 0xf000500110010) (d 0x1f07000f03110010) (d 0x15000100110010)) (d 0xc0f8400090008)),
    branch 0x45e33 (s 2 (d 0x79855a88000d0008) (d 0x65a8800090008) (s 1 (d 0x14000100110010) (d 0x1986001500140010) (d 0x15000500110010))),
    straight 0x4662f 0x4620500010000,straight 0x46c0e 0x4078400010000,straight 0x47813 0x4240700010000,
    straight 0x47a21 0x3903390400010000,straight 0x47c14 0x4880500010000,
    straight 0x48656 0x46c8500010000,straight 0x48a07 0x3505350000010000,
    straight 0x49671 0x41c0400010000,straight 0x49a65 0x40b8400010000,straight 0x49c4e 0x4748700010000,
    straight 0x4a628 0x41b0400010000,straight 0x4ac43 0x4650000010000,
    straight 0x4ae8d 0x3c033c0100010000,straight 0x4b063 0x8b058b0000010000,
    branch 0x4b427 (s 3 (d 0xc4d8200090008) (d 0xc4d8600090008) (d 0x810e0002000d0008)),
    branch 0x4c658 (s 2 (s 3 (s 2 (d 0x7b984d0300190018) (d 0x1c4d0700190018) (d 0x37b9d00190018)) (d 0x14818200110010) (d 0x8184000200110010)) (d 0xd660400090008) (d 0x7b88000300090008)),
    straight 0x4ca4d 0x5100500010000,straight 0x4cc2a 0x6082000500040000,
    straight 0x4d48a 0x4518600010000,
    branch 0x4da02 (s 2 (d 0x7707480a000c0008) (s 0 (d 0x144d0500110010) (d 0xe4d0000110010) (d 0x14000000110010)) (d 0xd770300090008)),
    branch 0x4e24b (s 2 (s 3 (d 0x1a125e8300110010) (d 0x1a12000700110010) (d 0x1a12000200110010)) (d 0xd790300090008) (d 0x1a0a000300090008)),
    straight 0x4f25b 0x5403000500040000,straight 0x4f66f 0x54c8300010000,
    straight 0x50026 0x5558200010000,straight 0x50688 0x4060200010000,
    straight 0x5080b 0x2986298400010000,straight 0x50c74 0x5248700010000,
    straight 0x50e0d 0x44b0000010000,straight 0x51a57 0x42c8600010000,straight 0x5226a 0x4528300010000,
    straight 0x52683 0xa04000500040000,straight 0x53801 0x7507750600010000,
    straight 0x54869 0x48a8500010000,straight 0x54a0f 0x4320300010000,
    straight 0x54e86 0x3881000500040000,
    branch 0x5587b (s 2 (s 3 (d 0x154d8200110010) (d 0x5e93000700110010) (d 0x810e000200110010)) (d 0x5e8b810300090008) (d 0x5e8b000300090008)),
    branch 0x56477 (s 2 (d 0x5f07870a000d0008) (d 0x6870800090008) (d 0xc5f0100090008)),
    straight 0x5680c 0x4490400010000,straight 0x57e05 0x1704000500040000,
    straight 0x58079 0x5610700010000,
    loopAt 0x59447 ⟨⟨-22,7,-14⟩,⟨7,26,2⟩,⟨14,-2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 3 (d 0x1005000d000c0008) (s 1 (d 0x15200000110010) (s 2 (d 0x17000000190018) (d 0x5488221980018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x15000100110010)) (d 0x218f000221880008)),
    straight 0x5a851 0x52a0200010000,straight 0x5b81d 0x5720300010000,
    loopAt 0x6347f ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6828500090008) (d 0x38282000c0008))]

private def lenses293 := library 293
  [8531040,9047136,8522846,8522850,7998560,8514656,8809504,8547359,8547361,8285216,10099744,8526886,
    8526874,6954016,10095647,10095649,8784934,8784922,8260646,8260634,6949919,6949921,10091552,8518694,
    8518682,6945824,8760352,8498207,8498209,8236064,9079776,8555486,8555490,8031200,9595868,9595876,
    7498716,7498724,10111964,10111972,9587686,9587674,7490534,7490522,6966236,6966244,10628064,8530904,
    8530920,6433760,10619870,10619874,9047000,9047016,7998424,7998440,6425566,6425570,10611680,8514520,
    8514536,6417376,10079196,10079204,9554918,9554906,7457766,7457754,6933468,6933476,9546716,9546724,
    7449564,7449572,9014240,8489950,8489954,7965664,9608096,8559516,8559524,7510944,10120101,10120091,
    9857958,9857946,7236518,7236506,6974373,6974363,10116006,10115994,6970278,6970266,10898336,8539031,
    8539049,6179744,10881948,10881956,9571223,9571241,7474071,7474089,6163356,6163364,10865568,8506263,
    8506281,6146976,10075046,10075034,6929318,6929306,10070949,10070939,9808806,9808794,7187366,
    7187354,6925221,6925211,9534368,8485788,8485796,7437216,9095967,9095969,8833822,8833826,8309534,
    8309538,8047391,8047393,10398496,8563495,8563481,6728480,10656542,10656546,9083672,9083688,8035096,
    8035112,6462238,6462242,10914590,10914594,10390310,10390298,10128167,10128153,9079575,9079593,
    8030999,8031017,6982439,6982425,6720294,6720282,6195998,6196002,11172640,10648358,10648346,
    10124056,10124072,8551190,8551210,6978328,6978344,6454054,6454042,5929760,10644263,10644249,
    10382104,10382120,6712088,6712104,6449959,6449945,11676447,11676449,10890008,10890024,10627863,
    10627881,8792852,8792876,8268564,8268588,6433559,6433577,6171416,6171432,5384991,5384993,11672350,
    9050924,8002324,5380898,11143975,11143961,10357526,10357546,6687510,6687530,5901095,5901081,
    11664158,9042732,7994132,5372706,10873624,10873640,10611479,10611497,6417175,6417193,6155032,
    6155048,10595111,10595097,10332952,10332968,6662936,6662952,6400807,6400793,11115296,10591014,
    10591002,10066712,10066728,8493846,8493866,6920984,6921000,6396710,6396698,5872416,10849054,
    10849058,10324774,10324762,10062631,10062617,9014039,9014057,7965463,7965481,6916903,6916889,
    6654758,6654746,6130462,6130466,10582814,10582818,9009944,9009960,7961368,7961384,6388510,6388514,
    10316576,8481575,8481561,6646560,10136294,10136282,6990566,6990554,11168486,11168474,10119894,
    10119914,6974166,6974186,5925606,5925594,11119334,11119322,10070742,10070762,6925014,6925034,
    5876454,5876442,10054374,10054362,6908646,6908634]

private def rules293 : List Rule :=
  [straight 0x28a 0x5020300010000,straight 0x40618 0x4428600010000,straight 0x4088b 0x41b0300010000,
    straight 0x40a2d 0x7702770000010000,straight 0x40c10 0xa030a0400010000,
    branch 0x41062 (s 2 (d 0x6b0e4e8200090008) (d 0x66b0b6b090008) (d 0x6b0e000300090008)),
    straight 0x41275 0x4800000010000,straight 0x41815 0x48a0300010000,straight 0x41a41 0x4730000010000,
    straight 0x41c7d 0x4930000010000,straight 0x41e34 0x4820500010000,straight 0x42006 0x50c0300010000,
    straight 0x4264e 0x4270400010000,
    branch 0x42e27 (s 2 (d 0xd838400090008) (d 0xc838000090008) (s 1 (d 0x14000100110010) (d 0x6213548500140010) (d 0x15000500110010))),
    straight 0x43003 0x5650200010000,
    branch 0x43230 (s 3 (d 0x3035708000c0008) (s 1 (d 0xf000500110010) (s 2 (d 0x17000000190018) (d 0x5718000500190018) (d 0x17840257180018)) (d 0x15000100110010)) (d 0x305000d000c0008)),
    branch 0x4344a (s 3 (d 0x3d0a7c0000090008) (d 0x3d0a7c0500090008) (d 0x3d0a000200090008)),
    straight 0x43666 0x7c857c8000050000,straight 0x43843 0x7783778100050000,
    straight 0x43a88 0x7f85000500040000,straight 0x43c74 0x4658300010000,
    straight 0x43e21 0x5280300010000,straight 0x4421f 0x3207320500010000,
    branch 0x4446f (s 3 (d 0x158f3783000c0008) (d 0x7158d00090008) (d 0xc378500090008)),
    straight 0x44665 0x45b0600010000,straight 0x44a37 0x4038200010000,
    branch 0x44e17 (s 3 (d 0xd548300090008) (d 0x7828800090008) (s 0 (d 0x14000000110010) (d 0x300829000150010) (d 0x14000400110010))),
    straight 0x45a05 0x7202720500010000,straight 0x46019 0x8585858000010000,
    straight 0x4680f 0x5082000500040000,straight 0x47a6e 0x5640700010000,
    branch 0x47e63 (s 3 (d 0xc770000090008) (d 0x7380a00090008) (d 0x380b000200090008)),
    straight 0x4820d 0x7e837e8100050000,
    branch 0x48464 (s 3 (s 2 (d 0x7e81139200110010) (d 0x7e84000600140010) (d 0x7e87000300110010)) (d 0xc398500090008) (d 0x138f000200090008)),
    straight 0x48e8f 0x3283328400010000,
    branch 0x4926c (s 2 (s 3 (d 0x1997378300110010) (d 0x7158d00140010) (d 0x1991000200110010)) (s 0 (d 0x142b0500110010) (s 3 (d 0x16000100190018) (d 0x1596000400160018) (d 0x164a8400190018)) (d 0x14000000110010)) (d 0x1582000d000c0008)),
    straight 0x4941a 0x3c843c8300010000,straight 0x4967a 0x48f0500010000,
    straight 0x49c13 0x41f0400010000,straight 0x4a47f 0x5407540200010000,
    straight 0x4a868 0x4310200010000,
    branch 0x4ba7c (s 2 (d 0x378b778100090008) (d 0x378b778400090008) (d 0x378b000300090008)),
    straight 0x4be31 0x4040200010000,straight 0x4c842 0x5120300010000,
    straight 0x4ca23 0x7b837b8100010000,
    branch 0x4cc1b (s 2 (s 3 (s 2 (d 0x1d460300190018) (s 0 (d 0x24000400210020) (d 0x79026e1400210020) (d 0x25000000210020)) (d 0x1c460700190018)) (d 0x7611500150010) (d 0x6e03611500110010)) (d 0x6610d00090008) (d 0xd660500090008)),
    straight 0x4e07e 0x4168200010000,straight 0x4ea09 0x7805000500040000,
    straight 0x4f44b 0x48b8600010000,straight 0x4fa0e 0x9085000500040000,
    straight 0x50287 0x4830500010000,
    branch 0x50c4c (s 2 (s 3 (d 0x8190030300140010) (d 0x7819000150010) (d 0x305819000110010)) (d 0xd570600090008) (d 0xc570200090008)),
    straight 0x50e81 0x5618200010000,straight 0x5101d 0x4788000010000,
    branch 0x51400 (s 2 (d 0x8d008c0008) (d 0xc760400090008) (d 0x7602000d000c0008)),
    straight 0x51e47 0x3082308300010000,
    branch 0x53404 (s 3 (d 0xc070400090008) (d 0xc070200090008) (d 0x21e8a000c0008)),
    branch 0x54c52 (s 2 (s 3 (d 0x6691338200110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x6f1a000000240020) (d 0x24680100210020) (d 0x680566a600250020)) (d 0x1c000100190018)) (d 0x14338400110010)) (d 0xc6f0500090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (d 0x1c548000190018) (d 0x1d548400190018)) (d 0x15000500110010))),
    branch 0x54e70 (s 2 (s 3 (d 0x15070400110010) (d 0x1197070200110010) (d 0x1e8a000200140010)) (d 0xc1e8500090008) (d 0x118f000300090008)),
    straight 0x5525d 0x3b843b8300010000,
    branch 0x5621e (s 3 (d 0x382860f00090008) (d 0x7860f00090008) (d 0x384000200090008)),
    branch 0x56c22 (s 2 (s 3 (d 0x15770000110010) (d 0x7380a00150010) (d 0x1491000200140010)) (d 0x6148900090008) (d 0xc380400090008)),
    branch 0x56e3d (s 2 (s 3 (s 2 (d 0x3026a9800190018) (d 0x68511001c0018) (d 0x1d030400190018)) (d 0x5187000800140010) (d 0x15518300110010)) (d 0x66a8800090008) (d 0x85056a8800090008)),
    branch 0x57249 (s 2 (d 0xc278300090008) (d 0x6260900090008) (d 0x2785000300090008)),
    straight 0x57a54 0x5278300010000,straight 0x5843f 0x43c0400010000,straight 0x58608 0x4420200010000,
    branch 0x5b286 (s 3 (s 2 (d 0x140e8400110010) (d 0xe82000600140010) (d 0x8096000300110010)) (d 0xc438700090008) (d 0xd438300090008)),
    straight 0x5c41c 0x45a0200010000,
    branch 0x5ce33 (s 3 (s 2 (s 3 (d 0x1c0e0500190018) (d 0xe03000700190018) (d 0x24e1d00190018)) (d 0x4506001500140010) (d 0x14450200110010)) (d 0xc7a0500090008) (s 0 (d 0x14000000110010) (d 0xa64044e170010) (d 0x14000400110010))),
    branch 0x5dc25 (s 2 (d 0xb8b000500090008) (s 0 (d 0xb93000400110010) (d 0xb93778200110010) (d 0x14000000110010)) (d 0xb8b000300090008)),
    straight 0x5e43e 0x6080608700040000,straight 0x5e85f 0x5078500010000,
    straight 0x6200c 0x4920400010000]

private def lenses307 := library 307
  [8801375,8801377,8277087,8277089,9321568,8535133,8535139,7748704,9575519,9575521,8789084,8789092,
    8264796,8264804,7478367,7478369,9309277,9309283,7736413,7736419,9567327,9567329,8780892,8780900,
    8256604,8256612,7470175,7470177,9296992,8510557,8510563,7724128,8768607,8768609,8244319,8244321,
    8813599,8813601,8289311,8289313,9853983,9853985,8805413,8805403,8281125,8281115,7232543,7232545,
    10361887,10361889,9837605,9837595,8789031,8789017,8264743,8264729,7216165,7216155,6691871,6691873,
    10353695,10353697,9829413,9829403,8780839,8780825,8256551,8256537,7207973,7207963,6683679,6683681,
    9813023,9813025,8764453,8764443,8240165,8240155,7191583,7191585,8756255,8756257,8231967,8231969,
    8821728,8559583,8559585,8297440,9341917,9341923,7769053,7769059,10632157,10632163,9321432,9321448,
    7748568,7748584,6437853,6437859,10886112,8526807,8526825,6167520,10882015,10882017,8784855,8784873,
    8260567,8260585,6163423,6163425,10877920,8518615,8518633,6159328,10607581,10607587,9296856,9296872,
    7723992,7724008,6413277,6413283,9276381,9276387,7703517,7703523,8748000,8485855,8485857,8223712,
    9616223,9616225,8829788,8829796,8305500,8305508,7519071,7519073,10390373,10390363,9866087,9866073,
    7244647,7244633,6720357,6720347,10648421,10648411,9861976,9861992,7240536,7240552,6454117,6454107,
    10640231,10640217,10378072,10378088,6708056,6708072,6445927,6445913,11422559,11422561,8801109,
    8801131,8276821,8276843,5655391,5655393,11410268,11410276,9575253,9575275,7478101,7478123,5643100,
    5643108,11402076,11402084,9567061,9567083,7469909,7469931,5634908,5634916,11389791,11389793,
    8768341,8768363,8244053,8244075,5622623,5622625,10599271,10599257,10337112,10337128,6667096,
    6667112,6404967,6404953,10591077,10591067,9804632,9804648,7183192,7183208,6396773,6396763,10324837,
    10324827,9800551,9800537,7179111,7179097,6654821,6654811,9526111,9526113,8739676,8739684,8215388,
    8215396,7428959,7428961,10918687,10918689,8821527,8821545,8297239,8297257,6200095,6200097,10885911,
    10885929,6167319,6167337,10877719,10877737,6159127,6159145,10844959,10844961,8747799,8747817,
    8223511,8223529,6126367,6126369,10664671,10664673,10402524,10402532,9616103,9616089,8829656,
    8829672,8305368,8305384,7518951,7518937,6732508,6732516,6470367,6470369,11438815,11438817,8817365,
    8817387,8293077,8293099,5671647,5671649,11434716,11434724,9599701,9599723,7502549,7502571,5667548,
    5667556,11422425,10373867,6703829,5655271,11410136,10623723,6429397,5642984,11401944,10615531,
    6421205,5634792,11389657,10341099,6671061,5622503,10918488,10918504,10656343,10656361,6462039,
    6462057,6199896,6199912]

private def rules307 : List Rule :=
  [branch 0x4026c (s 2 (s 3 (d 0x996758400110010) (d 0x996000700110010) (d 0x14758200110010)) (s 0 (d 0xe000400110010) (d 0x14740100110010) (d 0x14000000110010)) (d 0x1185098800090008)),
    branch 0x40454 (s 2 (s 3 (d 0x140a8500110010) (d 0x7961100150010) (d 0x140a8300110010)) (d 0xc8e0200090008) (d 0x8e069609000d0008)),
    branch 0x40e4a (s 2 (d 0xc578200090008) (d 0x57860006658f0008) (d 0x658a0003000d0008)),
    straight 0x4120f 0x4368200010000,straight 0x41c49 0x5020300010000,straight 0x41e09 0x5398300010000,
    straight 0x42212 0x9980998000040000,straight 0x42411 0x9783978300040001,
    branch 0x42631 (s 3 (d 0x45026f0800090008) (d 0x76f0800090008) (s 0 (d 0x14000000110010) (d 0x14418700110010) (d 0x14000400110010))),
    straight 0x4303d 0x54e0200010000,straight 0x43246 0x5740700010000,straight 0x43643 0x43f0500010000,
    branch 0x43a98 (s 3 (d 0x148f730100090008) (d 0xc730700090008) (d 0x148f000200090008)),
    straight 0x44468 0x4380400010000,straight 0x44a7f 0x1f85000500040000,
    straight 0x44c6b 0x5707570500010000,
    branch 0x45499 (s 2 (s 3 (s 2 (d 0x1c070300190018) (d 0x8c9b000600190018) (d 0x38c9c00190018)) (d 0x8f018c9400110010) (d 0x148f0700110010)) (d 0xc8d0300090008) (d 0x8c8b0003000d0008)),
    branch 0x4565b (s 2 (d 0x500053b0b0009) (d 0x970697063b0b0009) (d 0xc970300090008)),
    straight 0x45e59 0x5920200010000,straight 0x46213 0x5586558400010000,
    straight 0x46842 0x4618400010000,straight 0x46a50 0x4140200010000,
    branch 0x46c36 (s 2 (d 0xc8200090008) (d 0x6100900090008) (d 0xc85000300090008)),
    straight 0x46e32 0x3c05000500040000,straight 0x4705e 0x4588200010000,
    straight 0x4726e 0x5778200010000,straight 0x47897 0x4628500010000,
    branch 0x47a18 (s 3 (d 0xc2e8300090008) (d 0x6a8b2e8500090008) (d 0x6a8b000200090008)),
    straight 0x47c29 0x42a8200010000,straight 0x48434 0x5720500010000,
    branch 0x4888b (s 3 (s 2 (d 0x1f117c0700140010) (d 0x7c04000600110010) (d 0x147c0100110010)) (d 0x71f0c00090008) (d 0x2684000200090008)),
    straight 0x48a86 0x47e8700010000,straight 0x48c19 0x7683768200010000,
    straight 0x48e16 0x4080400010000,straight 0x4920e 0x50a8500010000,straight 0x49407 0x46d0400010000,
    straight 0x4a035 0x1e831e8400010000,straight 0x4a802 0x4850600010000,
    branch 0x4be6a (s 2 (d 0x8a890e0400090008) (s 0 (d 0x8a91000400110010) (d 0x14768000110010) (d 0x14000000110010)) (d 0x8a89000300090008)),
    branch 0x4ce53 (s 2 (d 0xd6d0400090008) (d 0x6160c00090008) (s 1 (d 0x14000100110010) (d 0x5400161400150010) (d 0x15000500110010))),
    straight 0x4d27c 0x5782000500040000,
    branch 0x4d801 (s 3 (d 0xb03000d000c0008) (d 0x70f8900090008) (d 0xb04000200090008)),
    branch 0x4dc39 (s 2 (d 0x26817c0f00090008) (d 0x67c0f00090008) (d 0x7c0b000300090008)),
    branch 0x4e089 (s 2 (s 3 (d 0x82e8300110010) (d 0x142e8500110010) (d 0x6d91000200140010)) (d 0xc6a8100090008) (d 0x6a876d89000d0008)),
    straight 0x4f056 0x7e047e0100010000,straight 0x4f22c 0x6785678200010000,
    straight 0x4fc62 0x8902890700010000,straight 0x4fe25 0x4170200010000,
    straight 0x50c45 0x4870300010000,straight 0x51270 0x46a0400010000,straight 0x51644 0x5138300010000,
    straight 0x5268f 0x607060500050000,straight 0x52861 0x4568300010000,
    straight 0x5301d 0x1505150200040000,straight 0x5322a 0x4950500010000,
    branch 0x5383c (s 2 (d 0xc538200090008) (d 0x66c8f00090008) (s 1 (d 0x14000100110010) (d 0x5c00000b00110010) (d 0x15000500110010))),
    straight 0x53c8e 0x2103210400010000,straight 0x54893 0x40c0300010000,
    branch 0x54a95 (s 3 (s 2 (d 0x14468300110010) (d 0x2091000600140010) (d 0x3209400140010)) (d 0x7208900090008) (d 0x2484208900090008)),
    straight 0x56e69 0x55f8400010000,
    branch 0x59026 (s 3 (s 2 (d 0x156f8400110010) (d 0x7017000600140010) (d 0x3701000150010)) (d 0x7700800090008) (d 0x2b82700f00090008)),
    straight 0x5925f 0x8407840200010000,
    branch 0x59622 (s 2 (d 0x6f8400090008) (d 0x62b8d00090008) (s 1 (d 0x14000100110010) (d 0x4d002b9400150010) (d 0x15000500110010))),
    branch 0x5a27e (s 2 (d 0x910900090008) (d 0x6910900090008) (d 0x91095684000c0008)),
    straight 0x5a494 0x46f8400010000,straight 0x5aa38 0x5387538200010000,
    straight 0x5b02b 0x4400400010000,straight 0x5b42f 0x5820700010000,
    straight 0x5b840 0x6503650100050000,
    branch 0x5ba78 (s 2 (d 0x1783760c00090008) (d 0x6760c00090008) (d 0x37608000c0008)),
    straight 0x5c067 0x2005200200040000,
    branch 0x5e01b (s 2 (d 0x968596853e0b0009) (d 0x600063e0b0009) (d 0xc968300090008)),
    straight 0x5e657 0x4b874b8200010000,straight 0x60237 0x3d05000500040000,
    loopAt 0x60e79 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x648a1c8400090008) (s 0 (d 0x6492000400110010) (s 3 (d 0x649a000100190018) (d 0x4e820004649a0018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0xd1c8200090008)),
    straight 0x6143e 0x5388500010000,
    branch 0x63a47 (s 3 (d 0x10f7c03000d0008) (d 0xc7c0500090008) (d 0x10f0002000d0008)),
    loopAt 0x6646c ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (s 0 (d 0xa16000400110010) (d 0x14108100110010) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0x15008600110010) (d 0x14008000110010)))]

private def lenses311 := library 311
  [9321566,9321570,9059421,9059427,8010845,8010851,7748702,7748706,9317469,9317475,7744605,7744611,
    9301085,9301091,7728221,7728227,9296990,9296994,9034845,9034851,7986269,7986275,7724126,7724130,
    9083871,9083873,8821726,8821730,8297438,8297442,8035295,8035297,10124255,10124257,8813542,8813530,
    8289254,8289242,6978527,6978529,10382303,10382305,9858021,9858011,8809447,8809433,8285159,8285145,
    7236581,7236571,6712287,6712289,10116069,10116059,9853926,9853914,7232486,7232474,6970341,6970331,
    10890207,10890209,8793047,8793065,8268759,8268777,6171615,6171617,10886110,10886114,10361830,
    10361818,10099687,10099673,9051095,9051113,8002519,8002537,6953959,6953945,6691814,6691802,6167518,
    6167522,10877918,10877922,10353638,10353626,10091495,10091481,9042903,9042921,7994327,7994345,
    6945767,6945753,6683622,6683610,6159326,6159330,10873823,10873825,8776663,8776681,8252375,8252393,
    6155231,6155233,10075109,10075099,9812966,9812954,7191526,7191514,6929381,6929371,10333151,
    10333153,9808869,9808859,8760295,8760281,8236007,8235993,7187429,7187419,6663135,6663137,10066911,
    10066913,8756198,8756186,8231910,8231898,6921183,6921185,9010143,9010145,8747998,8748002,8223710,
    8223714,7961567,7961569,9870237,9870243,9345957,9345947,7773093,7773083,7248797,7248803,10902429,
    10902435,9329559,9329577,7756695,7756713,6183837,6183843,10894245,10894235,9845655,9845673,7224215,
    7224233,6175653,6175643,10869669,10869659,9821079,9821097,7199639,7199657,6151077,6151067,10861469,
    10861475,9288599,9288617,7715735,7715753,6142877,6142883,9796509,9796515,9272229,9272219,7699365,
    7699355,7175069,7175075,10132325,10132315,9870182,9870170,7248742,7248730,6986597,6986587,10906469,
    10906459,9857879,9857897,7236439,7236457,6187877,6187867,10902374,10902362,10115927,10115945,
    6970199,6970217,6183782,6183770,10861414,10861402,10074967,10074985,6929239,6929257,6142822,
    6142810,10857317,10857307,9808727,9808745,7187287,7187305,6138725,6138715,10058597,10058587,
    9796454,9796442,7175014,7175002,6912869,6912859,10922717,10922723,9349847,9349865,7776983,7777001,
    6204125,6204131,11180765,11180771,9345750,9345770,7772886,7772906,5937885,5937891,11156183,
    11156201,10894038,10894058,6175446,6175466,5913303,5913321,11131607,11131625,10869462,10869482,
    6150870,6150890,5888727,5888745,11107037,11107043,9272022,9272042,7699158,7699178,5864157,5864163,
    10840797,10840803,9267927,9267945,7695063,7695081,6122205,6122211,10918567,10918553,10394263,
    10394281,6724247,6724265,6199975,6199961,10910359,10910377,6191767,6191785,10853015,10853033,
    6134423,6134441,10844839,10844825,10320535,10320553,6650519,6650537,6126247,6126233]

private def rules311 : List Rule :=
  [branch 0x4082b (s 3 (d 0xc748500090008) (d 0x7128d00090008) (d 0x128f0002000d0008)),
    branch 0x40c62 (s 2 (s 3 (d 0x14738500110010) (d 0x9314000700110010) (d 0x9313000200140010)) (d 0x6930b00090008) (d 0x3930c000c0008)),
    straight 0x41286 0x4818300010000,straight 0x41490 0x4198200010000,straight 0x4164a 0x4828600010000,
    straight 0x41877 0x45a0300010000,straight 0x41a66 0x4458400010000,straight 0x4201a 0x45d0500010000,
    straight 0x4224f 0x4708500010000,
    branch 0x4268e (s 2 (d 0x298e808300090008) (s 0 (d 0x2996000400110010) (d 0x29966c8600110010) (d 0x14000000110010)) (d 0xd808500090008)),
    straight 0x42a50 0x8884000500040000,straight 0x42c7c 0x584000500040000,
    branch 0x43a20 (s 2 (s 3 (s 2 (s 3 (d 0x18668200210020) (d 0x71ca500210020) (d 0x25c0a00240020)) (s 0 (d 0x24000400210020) (s 3 (d 0x11cad00290028) (d 0x99000020002c0028) (d 0x2c990600290028)) (d 0x25000000210020)) (d 0x1c5c0400190018)) (d 0x8988500110010) (d 0x14988100110010)) (d 0xc2a8500090008) (d 0x2a810003000d0008)),
    straight 0x43c2f 0x5568400010000,
    branch 0x43e6e (s 3 (s 2 (d 0x158b8000110010) (s 0 (d 0x1d000400190018) (s 3 (d 0x1172600240020) (d 0x244f0100210020) (d 0x244f0700210020)) (d 0x1c000000190018)) (d 0x17178b8400110010)) (d 0xc218400090008) (d 0x170f000200090008)),
    branch 0x4401d (s 2 (d 0xd2a0200090008) (d 0x6380800090008) (d 0x380d0003000d0008)),
    straight 0x44671 0x48d8400010000,
    branch 0x45018 (s 3 (d 0x1f0f890100090008) (s 1 (d 0x1f17000500110010) (s 2 (d 0x1f1f000000190018) (d 0x1f1f4d8000190018) (d 0x1c4d8600190018)) (d 0x15000100110010)) (d 0xc890500090008)),
    straight 0x45604 0x52c0500010000,
    branch 0x45876 (s 2 (s 3 (d 0x1896960400110010) (d 0x14960200110010) (d 0x1897000200140010)) (d 0xc328500090008) (d 0x188e000300090008)),
    branch 0x45c3b (s 3 (s 2 (s 3 (d 0xf98308400190018) (d 0xf9e000700190018) (d 0xf9f308300190018)) (d 0xf97000600110010) (d 0xf96000300110010)) (d 0xd300400090008) (d 0x3000000200090008)),
    straight 0x45e1e 0x55b0300010000,straight 0x46660 0x46c8500010000,
    straight 0x46a3d 0x7203720100010000,
    branch 0x46c52 (s 3 (d 0x130f778500090008) (d 0x7778300090008) (d 0x130f000200090008)),
    straight 0x46e99 0x903090400010000,straight 0x47483 0x2084208600040000,
    straight 0x47e8a 0x7702770000010000,straight 0x4825e 0x1803180200010000,
    branch 0x4886a (s 2 (s 3 (s 2 (s 3 (d 0x308436a000210020) (d 0x70f9e00210020) (d 0x3083001836a70020)) (d 0x369f240500190018) (d 0x2403369800190018)) (d 0x14300400110010) (d 0x3697000200110010)) (d 0x60f8200090008) (d 0x30f85000c0008)),
    straight 0x48a54 0x5838200010000,straight 0x48e72 0x4a864a8300010000,
    straight 0x4927f 0x9604960500010000,straight 0x4940b 0x48a0500010000,
    straight 0x4a258 0x4780400010000,straight 0x4a436 0x2b85000500040000,
    straight 0x4a845 0x48e0500010000,
    branch 0x4ac5c (s 2 (d 0xd658300090008) (s 0 (d 0x5b92000400110010) (s 3 (d 0x1c350100190018) (d 0x1c350700190018) (d 0x765965b9a0018)) (d 0x14000000110010)) (d 0x5b8a000300090008)),
    straight 0x4b051 0x7382738500010000,
    branch 0x4bc41 (s 3 (s 2 (d 0x92c0500110010) (d 0x2c97000600140010) (d 0x2c02000300110010)) (s 1 (d 0xf000500110010) (d 0xf470600110010) (d 0x14470000110010)) (d 0xc288200090008)),
    straight 0x4cc0d 0x42a0200010000,straight 0x4d444 0x1902000500040000,
    straight 0x4e223 0x4840200010000,straight 0x4e447 0x4550500010000,
    branch 0x4e688 (s 2 (d 0x580a040400090008) (d 0x580a040200090008) (d 0x580a000300090008)),
    straight 0x4f034 0x9386938300010000,straight 0x4f689 0x7c817c8300010000,
    straight 0x4f816 0xa020a0500010000,straight 0x4fa46 0x2684268600040000,
    straight 0x50097 0x7183718400010000,straight 0x50c09 0x57e0700010000,
    branch 0x51073 (s 2 (d 0x5d845e8c5e8b0008) (s 0 (d 0x5e94000400110010) (d 0x5e94920600110010) (d 0x14000000110010)) (d 0x5d81000300090008)),
    straight 0x5143f 0x6f846f8100010000,straight 0x52663 0xb030b0400040000,
    straight 0x53c37 0x40c0400010000,straight 0x54080 0x56e8400010000,
    straight 0x54e0a 0x1087108200010000,straight 0x55213 0x40d8200010000,
    straight 0x55c7b 0x48c8400010000,
    branch 0x5683a (s 3 (s 2 (s 3 (d 0x1d708500190018) (d 0x4f0d000700190018) (d 0x2259800190018)) (d 0x144f0300110010) (s 1 (d 0x1c000100190018) (s 3 (d 0x13000400240020) (d 0x24918100210020) (d 0x25918700210020)) (d 0x259f000500190018))) (d 0xc928600090008) (d 0xd928200090008)),
    branch 0x57049 (s 3 (s 2 (d 0x9740400110010) (d 0x4d8c000600140010) (d 0x9212000300110010)) (d 0xc4d8200090008) (s 0 (d 0x14000000110010) (s 2 (d 0x5001200190018) (d 0x1d930000190018) (s 1 (d 0x2922500210020) (d 0x242d8500210020) (d 0x930e2d8100240020))) (d 0x14000400110010))),
    straight 0x5800c 0x5570300010000,straight 0x5822c 0x41a8300010000,
    branch 0x5921f (s 3 (d 0x2d0b278300090008) (s 1 (d 0x2d13000500110010) (d 0x2d13480600110010) (d 0x14480000110010)) (d 0x2d0b000200090008)),
    straight 0x5a893 0x605060400040000,straight 0x5aa06 0x9501000500040000,
    straight 0x5ae33 0x5768500010000,
    branch 0x5b656 (s 3 (d 0xd6d8400090008) (d 0x74b8c00090008) (s 0 (d 0x14000000110010) (s 2 (d 0x1c170100190018) (d 0x4b9b1705001c0018) (d 0x4b9b4b9c0018)) (d 0x14000400110010))),
    straight 0x5ce15 0x48f8000010000,straight 0x5d011 0x5778500010000,straight 0x5d243 0x4138200010000,
    branch 0x5e27d (s 3 (d 0xd980300090008) (d 0x71f8800090008) (d 0xc980500090008)),
    branch 0x5e84e (s 3 (d 0x1a08208400090008) (s 1 (d 0x1a16000500110010) (s 2 (d 0x1a1e000000190018) (s 0 (d 0x1a26000700210020) (d 0x1a26000300210020) (d 0x24500500210020)) (d 0x1a1e720000190018)) (d 0x147f0400110010)) (d 0x1a0e000200090008)),
    straight 0x5f435 0x6f046f0500010000,straight 0x5f82e 0x41e8300010000,
    straight 0x60678 0x9083000500040000,
    branch 0x63a10 (s 3 (d 0xd668200090008) (s 1 (d 0x147e0200110010) (s 2 (d 0x5c1a000000190018) (d 0x17340600190018) (d 0x5c1b00065c1a0018)) (d 0x15000100110010)) (d 0x5c0a000200090008)),
    branch 0x63e28 (s 3 (d 0xc248300090008) (d 0x7450800090008) (s 0 (d 0x14000000110010) (s 2 (d 0x5451800190018) (d 0x1d288600190018) (d 0x45190000001c0018)) (d 0x14000400110010)))]

private def lenses313 := library 313
  [9063518,9063522,8014942,8014946,9579614,9579618,9055324,9055332,8006748,8006756,7482462,7482466,
    9563230,9563234,9038940,9038948,7990364,7990372,7466078,7466082,9030750,9030754,7982174,7982178,
    9075742,9075746,8027166,8027170,9591836,9591844,7494684,7494692,9849884,9849892,9587749,9587739,
    7490597,7490587,7228444,7228452,10365982,10365986,9055271,9055257,8006695,8006681,6695966,6695970,
    10349598,10349602,9038887,9038873,7990311,7990297,6679582,6679586,9817116,9817124,9554981,9554971,
    7457829,7457819,7195676,7195684,9550876,9550884,7453724,7453732,9018398,9018402,7969822,7969826,
    10120156,10120164,9595878,9595866,7498726,7498714,6974428,6974436,10111974,10111962,6966246,
    6966234,10079206,10079194,6933478,6933466,10071004,10071012,9546726,9546714,7449574,7449562,
    6925276,6925284,9612191,9612193,8825756,8825764,8301468,8301476,7515039,7515041,10132384,8559526,
    8559514,6986656,10390430,10390434,9079719,9079705,8031143,8031129,6720414,6720418,10648478,
    10648482,9075608,9075624,8027032,8027048,6454174,6454178,10906528,8547223,8547241,6187936,11160479,
    11160481,8801174,8801194,8276886,8276906,5917599,5917601,10628007,10627993,10365848,10365864,
    6695832,6695848,6433703,6433689,11148188,11148196,9575318,9575338,7478166,7478186,5905308,5905316,
    10881958,10881946,10095511,10095529,6949783,6949801,6163366,6163354,11139996,11140004,9567126,
    9567146,7469974,7469994,5897116,5897124,10611623,10611609,10349464,10349480,6679448,6679464,
    6417319,6417305,11127711,11127713,8768406,8768426,8244118,8244138,5884831,5884833,10857376,8498071,
    8498089,6138784,10591134,10591138,9018264,9018280,7969688,7969704,6396830,6396834,10324894,
    10324898,9014183,9014169,7965607,7965593,6654878,6654882,10058656,8485798,8485786,6912928,9530271,
    9530273,8743836,8743844,8219548,8219556,7433119,7433121,8571744,10652508,10652516,9603928,9603944,
    7506776,7506792,6458204,6458212,10636120,10636136,6441816,6441832,11668320,8522580,8522604,5376864,
    10603352,10603368,6409048,6409064,10586972,10586980,9538392,9538408,7441240,7441256,6392668,
    6392676,8473440,9882400,9620253,9620259,9358108,9358116,8571685,8571675,7785244,7785252,7523101,
    7523107,7260960,11688736,8542996,8543020,5397280,11684637,11684643,9325332,9325356,7752468,7752492,
    5393181,5393187,11680540,9583404,7486228,5389092,11668251,9833260,7211796,5376805,11655964,9558828,
    7461652,5364516,10652376,10652392,6458072,6458088,10586840,10586856,6392536,6392552,10660519,
    10660505,10398360,10398376,6728344,6728360,6466215,6466201,11176615,11176601,10390166,10390186,
    6720150,6720170,5933735,5933721,11172504,10648234,6453910,5929640,11115160,10590890,6396566,
    5872296]

private def rules313 : List Rule :=
  [branch 0x219 (s 2 (d 0x6d05740900090008) (d 0x6740900090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4741f00190018) (d 0x35040002001c0018) (d 0x1c350000190018)) (d 0x15000500110010))),
    straight 0x40282 0x4810600010000,straight 0x40a42 0x4386438400010000,
    straight 0x40e18 0x4800600010000,straight 0x41a5b 0x4888600010000,straight 0x41c29 0x5230500010000,
    straight 0x41e14 0x4950600010000,
    branch 0x42451 (s 2 (d 0xc468400090008) (d 0x6550c00090008) (d 0xd468200090008)),
    branch 0x4268a (s 2 (s 3 (s 2 (d 0x1d0d8200190018) (d 0xd86701c00190018) (d 0x3701c00190018)) (d 0x280d000700110010) (d 0x14210500110010)) (d 0x6700c00090008) (d 0x2803700c00090008)),
    branch 0x4280f (s 3 (d 0x9b0e4207000d0008) (d 0x79b0b00090008) (d 0x9b0e0002000d0008)),
    branch 0x42e59 (s 3 (d 0xd4a8400090008) (d 0x360e4a8300090008) (d 0x360e000200090008)),
    straight 0x43007 0x4890400010000,
    branch 0x43200 (s 2 (d 0x6c8e758500090008) (s 0 (d 0x6c96000400110010) (d 0x6c97288000110010) (d 0x14000000110010)) (d 0xc758100090008)),
    straight 0x43684 0x4300400010000,
    branch 0x43a33 (s 2 (s 3 (d 0x5595458300110010) (s 1 (d 0x1c000500190018) (s 2 (d 0x55a5000000210020) (d 0x55a5278500210020) (d 0x55a5000600250020)) (d 0x1c000100190018)) (d 0x5595000200110010)) (d 0x6558800090008) (d 0x558d000300090008)),
    straight 0x43c3b 0x305000500040000,straight 0x44655 0x43a8300010000,
    straight 0x45096 0x4528200010000,straight 0x4520e 0x4178200010000,
    straight 0x45430 0x3107310500010000,straight 0x4602a 0x5408500010000,
    straight 0x46453 0x2a832a8400010000,straight 0x4661d 0x43d0200010000,
    straight 0x46e8f 0x2083208400010000,straight 0x4761e 0x4008300010000,
    straight 0x4784a 0x1105110200040000,straight 0x47e36 0x3786378300010000,
    straight 0x48241 0x48a8200010000,
    branch 0x48405 (s 3 (d 0x69094e07000d0008) (d 0x7690900090008) (d 0xc4e0300090008)),
    straight 0x48646 0x5228500010000,
    branch 0x48869 (s 3 (d 0xd4b8400090008) (d 0x7358e00090008) (d 0x4b80358e00090008)),
    branch 0x48c43 (s 2 (d 0xc1c8500090008) (d 0x6180d00090008) (d 0x1c810003000d0008)),
    straight 0x4924b 0x4038200010000,straight 0x49649 0x5040300010000,
    straight 0x49854 0x1703170400050000,straight 0x49e2f 0x4980200010000,
    straight 0x4a212 0x3886388300010000,straight 0x4a632 0x2707270200010000,
    straight 0x4aa23 0x3707370200010000,straight 0x4ac86 0x5868200010000,
    branch 0x4b217 (s 2 (d 0x5c8f3a0200090008) (d 0x65c8800090008) (d 0x5c890003000d0008)),
    straight 0x4ba6f 0x6f02000500040000,straight 0x4c463 0x9102910500010000,
    straight 0x4c662 0x9080908000040001,straight 0x4ce92 0x4990000010000,
    straight 0x4d244 0x54c8100010000,straight 0x4da93 0x4538000010000,straight 0x4de5d 0x4758500010000,
    straight 0x4e878 0x4130200010000,
    branch 0x4f460 (s 2 (s 3 (d 0x143e0200110010) (d 0x153e0400110010) (d 0x195000200140010)) (d 0x6018d00090008) (d 0xc0b0500090008)),
    straight 0x4fa70 0x4182000500040000,straight 0x50401 0x48b0400010000,
    straight 0x50a52 0x4540400010000,
    loopAt 0x50c56 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x6c0400090008) (s 0 (d 0x146b8700110010) (s 3 (d 0x16000100190018) (d 0x1d7f0400190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (s 1 (d 0x14000100110010) (d 0xb4f057d110010) (d 0x15000500110010))),
    branch 0x50e9a (s 3 (s 2 (d 0x3b16528200110010) (d 0x14528600110010) (d 0x6808000300110010)) (d 0xc680400090008) (d 0x3b090002000d0008)),
    straight 0x51e37 0x4140200010000,straight 0x52467 0x9287928200010000,
    branch 0x5266d (s 3 (s 2 (d 0x4286000c6b140010) (d 0x6b13000600110010) (d 0x6b14000300110010)) (d 0xc998300090008) (d 0x26b0c000c0008)),
    branch 0x53057 (s 3 (d 0xc678000090008) (d 0xc678400090008) (d 0x3c0e000200090008)),
    straight 0x53487 0x5368300010000,
    branch 0x53666 (s 2 (d 0xc578500090008) (d 0x64d8800090008) (s 1 (d 0x14000100110010) (s 3 (d 0x4001300190018) (s 2 (d 0xe80000a00210020) (d 0x24000000210020) (s 0 (d 0x2c000700290028) (d 0x3002300290028) (d 0x2404002300290028))) (d 0x2f034d9800190018)) (d 0x15000500110010))),
    straight 0x54628 0x4284428600040000,straight 0x5523a 0x2b052b0200010000,
    straight 0x55821 0x7684768300010000,straight 0x55e13 0x6d076d0500010000,
    branch 0x56a1b (s 3 (s 2 (d 0x140d8200110010) (d 0xd86281400140010) (d 0x3281400140010)) (d 0x7280c00090008) (d 0x2105000d000c0008)),
    straight 0x58274 0x4120200010000,straight 0x5927d 0x4518200010000,
    branch 0x5a69b (s 2 (d 0x5b825d08000d0008) (d 0x65d0800090008) (d 0x5b85000300090008)),
    straight 0x5b27a 0x4028300010000,straight 0x5bc0d 0x8483848200010000,
    straight 0x5c498 0x5605000500040000,
    branch 0x5ca4c (s 2 (d 0xc1e8500090008) (d 0x61e8200090008) (d 0x31e81000c0008)),
    straight 0x5ce85 0x3303000500040000,
    branch 0x5de3c (s 2 (d 0xd8200090008) (d 0x60d8600090008) (d 0xd85000300090008)),
    branch 0x5fe90 (s 3 (d 0xc100200090008) (s 1 (d 0x2d93000500110010) (d 0x15228600110010) (d 0x15000100110010)) (d 0x2d8b000200090008)),
    straight 0x6063f 0x5548100010000,straight 0x6144f 0x59a0700010000,
    branch 0x6308d (s 2 (s 3 (d 0x14348700110010) (d 0x7618900140010) (d 0x14348300110010)) (d 0x66e0c00090008) (d 0xd618400090008)),
    loopAt 0x67082 ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x67e8600090008) (d 0x7e83000300090008))]

private def lenses317 := library 317
  [9858080,9595933,9595939,9333788,9333796,8547365,8547355,7760924,7760932,7498781,7498787,7236640,
    10116128,8543270,8543258,6970400,10112029,10112035,9325606,9325594,7752742,7752730,6966301,6966307,
    10107932,10107940,9583654,9583642,7486502,7486490,6962204,6962212,10095653,10095643,9833510,
    9833498,7212070,7212058,6949925,6949915,10083356,10083364,9559078,9559066,7461926,7461914,6937628,
    6937636,10079261,10079267,9292838,9292826,7719974,7719962,6933533,6933539,10075168,8502310,8502298,
    6929440,9808928,9546781,9546787,9284636,9284644,8498213,8498203,7711772,7711780,7449629,7449635,
    7187488,8567712,10132382,10132386,9083814,9083802,8035238,8035226,6986654,6986658,10124198,
    10124186,6978470,6978458,10906526,10906530,10382246,10382234,10120103,10120089,9071511,9071529,
    8022935,8022953,6974375,6974361,6712230,6712218,6187934,6187938,10890150,10890138,10103703,
    10103721,6957975,6957993,6171558,6171546,11406240,8522645,8522667,5639072,10873766,10873754,
    10087319,10087337,6941591,6941609,6155174,6155162,10857374,10857378,10333094,10333082,10070951,
    10070937,9022359,9022377,7973783,7973801,6925223,6925209,6663078,6663066,6138782,6138786,10066854,
    10066842,6921126,6921114,10058654,10058658,9010086,9010074,7961510,7961498,6912926,6912930,8477600,
    9096032,8571742,8571746,8047456,11676512,8530772,8530796,5385056,11668318,11668322,9046868,9046892,
    7998292,7998316,5376862,5376866,11660128,8514388,8514412,5368672,8997728,8473438,8473442,7949152,
    9882398,9882402,9095973,9095963,8047397,8047387,7260958,7260962,10140444,10140452,9616166,9616154,
    7519014,7519002,6994716,6994724,10660637,10660643,9349912,9349928,7777048,7777064,6466333,6466339,
    11176733,11176739,9341718,9341738,7768854,7768874,5933853,5933859,11430684,11430692,9595669,
    9595691,7498517,7498539,5663516,5663524,11688734,11688738,9067284,9067308,8018708,8018732,5397278,
    5397282,11422502,11422490,10111765,10111787,6966037,6966059,5655334,5655322,11156248,11156264,
    10631958,10631978,6437654,6437674,5913368,5913384,11676443,9841452,7219988,5384997,11660059,
    9825068,7203604,5368613,11131672,11131688,10607382,10607402,6413078,6413098,5888792,5888808,
    11389734,11389722,10078997,10079019,6933269,6933291,5622566,5622554,11381532,11381540,9546517,
    9546539,7449365,7449387,5614364,5614372,11111197,11111203,9276182,9276202,7703318,7703338,5868317,
    5868323,10578717,10578723,9267992,9268008,7695128,7695144,6384413,6384419,10050332,10050340,
    9526054,9526042,7428902,7428890,6904604,6904612,10922662,10922650,10136215,10136233,6990487,
    6990505,6204070,6204058,11180710,11180698,10132118,10132138,6986390,6986410,5937830,5937818,
    11168407,10906282,6187670,5925545,11119255,10857130,6138518,5876393]

private def rules317 : List Rule :=
  [straight 0x272 0x5380300010000,straight 0x4062f 0x5290700010000,
    branch 0x40a63 (s 2 (s 3 (d 0x9390310200110010) (s 1 (d 0x1c000500190018) (d 0x93998183001c0018) (d 0x1c000100190018)) (d 0x190f000200110010)) (d 0x6938900090008) (d 0x93890003000d0008)),
    straight 0x40c98 0x4510300010000,
    branch 0x4106c (s 2 (d 0x790e5f0200090008) (d 0x6790b00090008) (d 0xd5f0600090008)),
    branch 0x41242 (s 2 (d 0x440a080200090008) (d 0x6440d00090008) (d 0x440a000300090008)),
    straight 0x41461 0x4708300010000,straight 0x41837 0x8b05000500040000,
    straight 0x42050 0x9906990300010000,
    branch 0x42c5f (s 2 (d 0x5d0f000500090008) (d 0x5d0f7a8000090008) (d 0x5d0f000300090008)),
    straight 0x42e41 0x2283228400040000,straight 0x43065 0x4480500010000,
    straight 0x43423 0x51f0500010000,straight 0x43651 0x4202420500010000,
    straight 0x43e84 0x4758600010000,straight 0x4461a 0xc050c0400040000,
    straight 0x44e36 0x1683168400040000,straight 0x4508b 0x5008300010000,
    straight 0x45a8e 0x2f83000500040000,straight 0x46655 0x4858600010000,
    straight 0x46867 0x1103110400010000,straight 0x46c27 0x41b0200010000,
    straight 0x46e0c 0x48e8000010000,straight 0x4808a 0x55c8700010000,
    straight 0x48217 0x1782178500010000,
    branch 0x48409 (s 2 (d 0xc900100090008) (d 0x4a8c900400090008) (d 0x4a8c000300090008)),
    straight 0x48a96 0x4600700010000,straight 0x49086 0x45e8600010000,straight 0x49279 0x4550400010000,
    straight 0x4a010 0x9a069a0300010000,straight 0x4a21b 0x5428400010000,
    straight 0x4a83d 0x40d0300010000,straight 0x4aa33 0x5820300010000,
    straight 0x4ae68 0x8385838200010000,straight 0x4b46a 0x4302430500010000,
    straight 0x4b65e 0x45b0600010000,straight 0x4b862 0x4738300010000,
    branch 0x4bc5b (s 3 (s 2 (d 0x14588300110010) (d 0x7b12000600110010) (d 0x7b10000300110010)) (d 0x7b08788400090008) (d 0x7b08788200090008)),
    straight 0x4be16 0x46f8700010000,straight 0x4c076 0x5338500010000,straight 0x4c20a 0x5690700010000,
    straight 0x4c605 0x5980500010000,straight 0x4ca18 0x3684000500040000,
    straight 0x4ce34 0x4030200010000,straight 0x4d057 0x45f0200010000,straight 0x4e078 0x5650700010000,
    branch 0x4e400 (s 2 (d 0x560400090008) (d 0x6560200090008) (d 0x5601000300090008)),
    branch 0x4ec60 (s 2 (d 0xc418300090008) (d 0x6260d00090008) (d 0xc418500090008)),
    straight 0x4f070 0x4748300010000,straight 0x4f249 0x5705570000040000,
    straight 0x4f887 0x4230400010000,straight 0x50082 0x4130200010000,
    straight 0x50480 0x1d05000500040000,straight 0x5081f 0x8903890100010000,
    branch 0x50e7c (s 3 (d 0x1c0a318200090008) (s 1 (d 0x1c12000500110010) (d 0x1c12808300110010) (d 0x15000100110010)) (d 0x1c0a000200090008)),
    straight 0x5129b 0x2886288300010000,straight 0x51893 0x4740700010000,
    straight 0x52277 0x47a0500010000,straight 0x5268c 0x5608300010000,straight 0x52c45 0x5638500010000,
    straight 0x54489 0x42b8300010000,
    branch 0x54675 (s 3 (d 0xd420500090008) (d 0x70b0800090008) (s 0 (d 0x14000000110010) (d 0x6f840b1400110010) (d 0x14000400110010))),
    straight 0x54a06 0x4548500010000,
    branch 0x55e2d (s 2 (d 0x348d0000000c0008) (d 0x6348900090008) (d 0xc398400090008)),
    straight 0x56071 0x5418300010000,straight 0x56428 0x51c8500010000,straight 0x56640 0x57f8100010000,
    straight 0x56e48 0x4678300010000,straight 0x57435 0x4568500010000,
    branch 0x57c6b (s 2 (s 3 (d 0x151d8400110010) (d 0x96101d8200110010) (d 0x2f0b000200110010)) (d 0x96082f0600090008) (d 0x9608000300090008)),
    branch 0x58c91 (s 2 (d 0xc588300090008) (d 0x6788800090008) (d 0x5887788800090008)),
    straight 0x5909a 0x50e8300010000,
    branch 0x5988d (s 2 (d 0xd3c8200090008) (d 0x6340c00090008) (d 0xc3c8400090008)),
    straight 0x5a208 0x5883588200040000,
    branch 0x5a47f (s 3 (d 0xe02978d00090008) (d 0x7978d00090008) (d 0xe040002000d0008)),
    straight 0x5a65a 0x42a0200010000,straight 0x5b65c 0x8c808c8200040000,
    straight 0x60054 0x2083208400010000,straight 0x61083 0x4f834f8400010000,
    straight 0x61c03 0x53e0100010000]

private def lenses331 := library 331
  [9591903,9591905,8805468,8805476,8281180,8281188,7494751,7494753,9849951,9849953,8801381,8801371,
    8277093,8277083,7228511,7228513,9837660,9837668,9575525,9575515,7478373,7478363,7216220,7216228,
    9829468,9829476,9567333,9567323,7470181,7470171,7208028,7208036,9817183,9817185,8768613,8768603,
    8244325,8244315,7195743,7195745,9550943,9550945,8764508,8764516,8240220,8240228,7453791,7453793,
    9862175,9862177,8813605,8813595,8289317,8289307,7240735,7240737,10378271,10378273,9853989,9853979,
    8805415,8805401,8281127,8281113,7232549,7232539,6708255,6708257,10361893,10361883,9837607,9837593,
    7216167,7216153,6691877,6691867,10353701,10353691,9829415,9829401,7207975,7207961,6683685,6683675,
    10337311,10337313,9813029,9813019,8764455,8764441,8240167,8240153,7191589,7191579,6667295,6667297,
    9804831,9804833,8756261,8756251,8231973,8231963,7183391,7183393,9870304,9608157,9608163,9346012,
    9346020,8559589,8559579,7773148,7773156,7511005,7511011,7248864,10902496,8543191,8543209,6183904,
    10898397,10898403,9325527,9325545,7752663,7752681,6179805,6179811,10894300,10894308,9583575,
    9583593,7486423,7486441,6175708,6175716,10882021,10882011,9833431,9833449,7211991,7212009,6163429,
    6163419,10869724,10869732,9558999,9559017,7461847,7461865,6151132,6151140,10865629,10865635,
    9292759,9292777,7719895,7719913,6147037,6147043,10861536,8502231,8502249,6142944,9796576,9534429,
    9534435,9272284,9272292,8485861,8485851,7699420,7699428,7437277,7437283,7175136,9358173,9358179,
    7785309,7785315,9878364,9878372,9616229,9616219,7519077,7519067,7256924,7256932,10918752,8559447,
    8559465,6200160,10390375,10390361,6720359,6720345,10648423,10648409,10386264,10386280,6716248,
    6716264,6454119,6454105,11426652,11426660,9591637,9591659,7494485,7494507,5659484,5659492,11422565,
    11422555,9849685,9849707,7228245,7228267,5655397,5655387,11680605,11680611,9321300,9321324,7748436,
    7748460,5389149,5389155,10881879,10881897,6163287,6163305,11656029,11656035,9296724,9296748,
    7723860,7723884,5364573,5364579,11389797,11389787,9816917,9816939,7195477,7195499,5622629,5622619,
    11385692,11385700,9550677,9550699,7453525,7453547,5618524,5618532,10591079,10591065,10328920,
    10328936,6658904,6658920,6396775,6396761,10324839,10324825,6654823,6654809,10845024,8485719,
    8485737,6126432,9788252,9788260,9526117,9526107,7428965,7428955,7166812,7166820,9259869,9259875,
    7687005,7687011,10918693,10918683,9870103,9870121,7248663,7248681,6200101,6200091,10902295,
    10902313,6183703,6183721,10861335,10861353,6142743,6142761,10844965,10844955,9796375,9796393,
    7174935,7174953,6126373,6126363,10664677,10664667,9878232,9878248,7256792,7256808,6470373,6470363,
    11438821,11438811,9865941,9865963,7244501,7244523,5671653,5671643,11426520,10640107,6445781,
    5659368,11385560,10599147,6404821,5618408]

private def rules331 : List Rule :=
  [straight 0x4024b 0x4738600010000,straight 0x40644 0x5518300010000,
    branch 0x40c19 (s 3 (d 0x6e89838400090008) (d 0x6e8f838300090008) (d 0x6e8f000200090008)),
    straight 0x40e2c 0x4228300010000,straight 0x41046 0x4798200010000,
    straight 0x4145e 0x4302430300010000,
    branch 0x41843 (s 2 (d 0xd628700090008) (d 0x6288900090008) (d 0x288e628300090008)),
    branch 0x41a35 (s 3 (d 0xc630300090008) (d 0x7780900090008) (d 0x27808000c0008)),
    straight 0x41e54 0x4310500010000,
    branch 0x4206f (s 2 (d 0x598600090008) (d 0x6848800090008) (d 0xc598200090008)),
    branch 0x4245b (s 2 (d 0x8e891104000d0008) (d 0x68e8900090008) (d 0x8e890003000d0008)),
    straight 0x42c8a 0x4320400010000,straight 0x42e92 0x3f023f0300010000,
    straight 0x430a4 0x8184000500040000,straight 0x43206 0x5590700010000,
    straight 0x43473 0x1382138500010000,straight 0x43e20 0x1e021e0200040000,
    straight 0x4401f 0x1d871d8500050000,straight 0x4427b 0x4384000500040000,
    straight 0x44478 0x4490500010000,straight 0x4503a 0x5900700010000,
    straight 0x4528e 0x2d822d8500010000,straight 0x45807 0x1a071a0200010000,
    straight 0x45a88 0x5a30700010000,straight 0x46855 0x6984000500040000,
    straight 0x46e33 0x5700700010000,straight 0x4709c 0x5688200010000,straight 0x47428 0x4928300010000,
    straight 0x47c45 0x8503850400010000,straight 0x48279 0x46a0400010000,
    branch 0x4860c (s 3 (d 0xd1a8300090008) (d 0x71a8700090008) (d 0x1a84000200090008)),
    straight 0x48803 0x4468200010000,
    branch 0x48c08 (s 3 (d 0xc7d0500090008) (d 0x7690d00090008) (s 0 (d 0x14000000110010) (d 0x76847d0b00140010) (d 0x14000400110010))),
    straight 0x49270 0x4478400010000,straight 0x4947c 0x5d02000500040000,
    branch 0x49601 (s 2 (d 0x87890008) (d 0x6878900090008) (d 0xc5f0200090008)),
    branch 0x4a048 (s 3 (d 0xd8a0000090008) (s 1 (d 0x5712000500110010) (d 0xf7b8700110010) (d 0x147b8000110010)) (d 0x2570a000c0008)),
    straight 0x4a294 0x4400200010000,straight 0x4ac74 0x4028200010000,straight 0x4ae5d 0x46e0000010000,
    branch 0x4b276 (s 2 (d 0xc958400090008) (d 0x6100900090008) (d 0xc958000090008)),
    branch 0x4b612 (s 2 (d 0x14018f0d00090008) (d 0x68f0d00090008) (d 0x8f09140400090008)),
    branch 0x4ba57 (s 3 (d 0x898b6b0500090008) (s 1 (d 0x8993000500110010) (d 0xf3c0100110010) (d 0x15000100110010)) (d 0xc6b0300090008)),
    straight 0x4c25c 0x5938200010000,straight 0x4d467 0x49c8600010000,straight 0x4dc85 0x4508500010000,
    straight 0x4de10 0x4660600010000,straight 0x4e049 0x4558400010000,
    branch 0x4e29e (s 3 (d 0x1188300090008) (d 0x72f8900090008) (d 0x188400022f8e0008)),
    straight 0x4e61a 0x4180400010000,straight 0x4e856 0x40d0300010000,straight 0x4ec59 0x4168400010000,
    straight 0x4ee8c 0xf04000500040000,
    branch 0x4f241 (s 3 (d 0x7007000d000c0008) (d 0x7888e00090008) (d 0xc700300090008)),
    straight 0x4f621 0x4548500010000,straight 0x4f84a 0x4788500010000,
    straight 0x4fea3 0x406040300010000,straight 0x50299 0xa605000500040000,
    branch 0x50875 (s 3 (d 0x60f9903000d0008) (d 0xc990500090008) (d 0x60f000200090008)),
    branch 0x51877 (s 2 (s 3 (d 0x9903000d00110010) (d 0x1292000700110010) (d 0x1297000200140010)) (d 0x128a060200090008) (d 0x128a000300090008)),
    straight 0x52417 0x4498200010000,
    branch 0x52851 (s 3 (s 2 (d 0x156d8400110010) (d 0x8b0d000600140010) (d 0x53136d8200110010)) (d 0xc8b0000090008) (d 0x530b000200090008)),
    straight 0x53281 0x9d82000500040000,straight 0x54818 0x6506650300050000,
    straight 0x5507f 0x4050300010000,straight 0x55a71 0x1b861b8300010000,
    straight 0x55e38 0x6b82000500040000,
    loopAt 0x57a29 ⟨⟨-22,7,14⟩,⟨7,26,-2⟩,⟨-14,2,-23⟩⟩ 27 ⟨-1,-7,0⟩ ⟨-1,0,-1⟩ (s 2 (d 0x248a230200090008) (s 0 (d 0x2492000400110010) (s 3 (d 0x1c298700190018) (d 0x249a298100190018) (j 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩)) (d 0x14000000110010)) (d 0x248a000300090008)),
    straight 0x58216 0x42a0200010000,straight 0x5862d 0xa580000500040000,
    branch 0x58c6e (s 2 (s 3 (d 0x5812778000110010) (d 0x14778400110010) (d 0x5813000200110010)) (d 0xc5c0300090008) (d 0x580a000300090008)),
    branch 0x59680 (s 2 (d 0x60066006868e000d) (d 0x6868800090008) (d 0xc600200090008)),
    straight 0x5a622 0x5568500010000,
    branch 0x5ac84 (s 3 (s 2 (d 0x14930300110010) (d 0xe13000600110010) (d 0xe13000300110010)) (d 0xe0b0a8300090008) (d 0xe0b000200090008)),
    straight 0x5c86a 0x4a28300010000,straight 0x5da0a 0x3e023e0300010000,
    straight 0x5de61 0x48f8300010000,straight 0x5ec34 0x5a875a8500010000,
    straight 0x5ee0f 0x3002300500010000,straight 0x60650 0x43f8200010000,
    straight 0x60c3e 0x5840400010000,
    branch 0x62c0d (s 2 (d 0x5a0e000500090008) (s 0 (d 0x5a10000400110010) (d 0x5a163d0000110010) (d 0x14000000110010)) (d 0xc788100090008)),
    straight 0x63037 0x5760700010000,
    loopAt 0x6944b ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩ 3 ⟨-1,-1,0⟩ ⟨-1,0,-1⟩ (s 2 (j 0 ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩) (d 0x6728500090008) (d 0x37282000c0008))]

/- The same obstruction for every prime from 5 to 331. -/

private def auxiliaryPrimes : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,
   113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,
   233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 950000000 in
theorem sieved {q : ℕ} (h : q ∈ auxiliaryPrimes) : Solves q := by
  simp only [auxiliaryPrimes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl
  · exact solves (p:=5) (book:=lenses5) (L:=rules5) (u:=3) (v:=0)
      (T:=0xc010000201407)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=7) (book:=lenses7) (L:=rules7) (u:=2) (v:=3)
      (T:=0x1007000030140201801)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=11) (book:=lenses11) (L:=rules11) (u:=4) (v:=4)
      (T:=0x180f0380a00c050080402c0902007)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=13) (book:=lenses13) (L:=rules13) (u:=5) (v:=0)
      (T:=0x804020060040b0280001c090140303c0d)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=17) (book:=lenses17) (L:=rules17) (u:=13) (v:=0)
      (T:=0xc060380104c100301605c0d044120000f01c020240b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=19) (book:=lenses19) (L:=rules19) (u:=7) (v:=8)
      (T:=0x40050580303c0204c0c02c0901c08010170440a0180e0480d)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=23) (book:=lenses23) (L:=rules23) (u:=8) (v:=21)
      (T:=0x3c140580e05c1004c1202002028030140b0240d0001501c040300104406)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=29) (book:=lenses29) (L:=rules29) (u:=12) (v:=0)
      (T:=0x80e0581506c0d01c1e0280402401070180641d000080140b07c060301a0501703c0304c11)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=31) (book:=lenses31) (L:=rules31) (u:=4) (v:=18)
      (T:=0x601c0541104c19018070280e07c040500100c100340b03c1705808068050081d0240c06c1207800)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=37) (book:=lenses37) (L:=rules37) (u:=31) (v:=0)
      (T:=0xc170542501401074090480b0841a040230780709819060270181f0881106c20028130201c0000409014058020340f)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=41) (book:=lenses41) (L:=rules41) (u:=14) (v:=7)
      (T:=0x480f0bc11034020b8260042b0641e08028054090202a02c250881b07c0a0402301c1c0741703000068030182109c13060290900e)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=43) (book:=lenses43) (L:=rules43) (u:=19) (v:=5)
      (T:=0x201b0081803c030bc200340a0a4140702e04c0b044100480c090160101f078270142b024210382605c150a8060a01901c230742206825)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=47) (book:=lenses47) (L:=rules47) (u:=31) (v:=42)
      (T:=0xa80201420024150682e0a0290780d0900a060260000f0041106c2d074140480b04c2b0840e0bc0600c1605c250701008c190101f09c0c0880801c2c)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=53) (book:=lenses53) (L:=rules53) (u:=23) (v:=0)
      (T:=0x8310482f03c0d014280dc1002c160601b0cc260a8250b01e0d409004150740601c1c050000203407c2d0902b09c320681905c0a044360a4040300e0b8130c00308c21)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=59) (book:=lenses59) (L:=rules59) (u:=51) (v:=17)
      (T:=0x38330983a0ac2f0e42a0201200c1f0ec360943f010140083703420018170c02e06418014350f80a01c1c0e01b0a428044160c40b0540908c2d0841a0741e088320902c04c0c03c3404027)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=61) (book:=lenses61) (L:=rules61) (u:=13) (v:=14)
      (T:=0x502001c35024040e82604c330043b05c100a8290f83c0dc310a02e0840a074080542b0d81a0bc270e43803c250d02c0fc2d0c8020701f00c060783d08c000880b06c0d064180c0050901205811)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=67) (book:=lenses67) (L:=rules67) (u:=29) (v:=30)
      (T:=0xc01300c210480c0fc1d0441b0880d0940207c1405806040280ac470d00a02c390a41e0cc2c0e8260f4200dc361041708c3c0602f1182409c43054050a80e0643e0700402438108080c43b01c1a1003503c2e0c82d)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=71) (book:=lenses71) (L:=rules71) (u:=34) (v:=11)
      (T:=0x30150cc2c0e43d03818074410043801c17010270442303c3507c2505020018360d0280c81c0c40d04c470e82d0ec220783c02c450140811019090090284610c1206c2f008400843e00c100fc2e0dc000582a0a42b068420c026)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=73) (book:=lenses73) (L:=rules73) (u:=46) (v:=0)
      (T:=0xc211182606c100bc0e11006128170f429074140b0400e4190c44f0880d0903e0042b1203207c130200a10c3b0e84202c090481e0cc490a8000fc250302313830060381042d0541c0a03c0584b01c4503c2e0441a09c47080020d437)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=79) (book:=lenses79) (L:=rules79) (u:=75) (v:=46)
      (T:=0x114070a844060090b44608c30058340e80d0e03b0c81f068470281706c4d1242502c2e030410c420090360700307839050260f83d010190cc3f0dc4a10c0f000350744c0384008406048020144213c150b0270ac480444e0bc3c0a408040220a0130044b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=83) (book:=lenses83) (L:=rules83) (u:=37) (v:=37)
      (T:=0x38040141501845070570784213820044220401a14c440604a1301f0cc161584d0e0370743400c3e0e4300bc0811c190240a0e82801c350b8480ac171240b13c0d148210ec510500c0f0251181b0983d08c2a0483f0c82d12c2c0083110c270905004c290d8411000f)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=89) (book:=lenses89) (L:=rules89) (u:=20) (v:=20)
      (T:=0x80300c41b0b828050391084905c5608c3802022064440582d120400480312c371545a140270541d148011040f0a43b01c530f0591144f0402f0705e1503d090091280d0002b038251380b0682c008580d43a16c430a8331441f17c57134061184c0601e0c81311c0a030110983e0fc21)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=97) (book:=lenses97) (L:=rules97) (u:=22) (v:=0)
      (T:=0x8370980d15c130b45f064140d01c08c3e154390b81f10c480280118c1a0904c1704a1384716c58198320ec10184090803c05c4003c530c0440185114007114311480e104160f421020600443a0cc671645a1184f12c5d1342506c620000b124420782f0e0540fc2207435054181782c04856030270d8030ac29)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=101) (book:=lenses101) (L:=rules101) (u:=91) (v:=0)
      (T:=0xc66158141903201c4b17401090290104316c2a0241e0e40f0f84f070481482e0d04d114131183116011184201503d08c510283a1884109c5f0b0170d80c034370582d17826100630ec0b140220f05508460040590c04704844130350bc531241d1383f0383807c080ac5a108050a0250005c128060cc650545719c020641b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=103) (book:=lenses103) (L:=rules103) (u:=46) (v:=47)
      (T:=0x120311746203824054600703914c010bc0f06804028170300319c6406c501043416c0007c0211c290dc2b098510a033084541940b0f0570e84b1102d034090d81101c20154590f822184520f43f0605f198421703805023130060785e0ec25040301344e074430a8350b8271001613c13168051242c06412020580c85618c4612845)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=107) (book:=lenses107) (L:=rules107) (u:=60) (v:=12)
      (T:=0x68171a812120460d00f160390ac2c0443d190570bc350941c0741f1482d0b84112c091940411c1605055040050181e17851174670c8600a8261000818c271341b0e05313c5602c2302822168330ec3e16407060240c003064691404e17c54184660d84c1bc421704a038131b8450c415008290343a0dc20084621ac2816c440f043030680fc49)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=109) (book:=lenses109) (L:=rules109) (u:=33) (v:=0)
      (T:=0x8571942b12c3c1684f1781919814098091406a07c3b0a43802c450dc530446c0d42d10817090680041c18c1a124551bc5d0845801c2e130220300e0f84104c6111c0401446180121003f03c0d08c4d0bc06164201706e1504806c62074001a425058430b0341b410148361100a0e4280e81e1ac5102027054670605f1385b0f44a0a864158030cc31)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=113) (book:=lenses113) (L:=rules113) (u:=102) (v:=68)
      (T:=0x2c711001109012070700f0630345e06c2b004360f41f19c2113c080642c1b854154330dc430e0761b46918456050390a4320985d024720381a114101684414c49058571442a1904b1b00617c6b05c6004c350944d0d02f108770c01d1883b138471046a1202d194731180f0083a0f83f060681bc310a0230300016003078070b850198271640a1705216c4c0544a)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=127) (book:=lenses127) (L:=rules127) (u:=97) (v:=49)
      (T:=0x1542e05c15114400fc6c178610d8771a430128510700d174320480f0a40b13c181c4430a85f004601a0540d03e1f0570787f0e019140261080609c6d0e41f080730ac280c4631b8411686b038221601b1947503010120041340a0244c0f07a1244b0445204c3b05802094670dc78190080747b1d8070686f1f4440b4211c03d1f8590904e000661e4050e86a0cc460d42f00c5c08c471d05315872050620b05b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=131) (book:=lenses131) (L:=rules131) (u:=36) (v:=12)
      (T:=0x780d11012160861e8590647d06c2004c490e034134311b46c0ec721d87019062050460fc5a0a4321bc351087506873014271045d1d0331a03d1b86118c870885414c5500c091701502c2b208071940a0d880098171dc571ec06070250dc6010c1d0b86a16c471983e19c401287820c0e0c0181442d1ac231587c13c5e0b02a1f80f14021020520082f1e4240e4161384c044100f03a1fc711200c0a05f0106907c8112c45)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=137) (book:=lenses137) (L:=rules137) (u:=100) (v:=0)
      (T:=0xc2a08864050820684a0208f0d06c1fc5e15c110c08b03817090331148519c6b218132007b1d45c1643718c880040c1541f01c601d8511f4680f42c1e0290e4460e86f0b84816820100531083f1c8180281d098701c4270700b064730f843148410845b1242f1b83b11c380a0790b43c1a47c14077184060785403400224620d858174741e881048871a866210440c8250580f228310405617c7e1b4352380912c1b20c15194230ac021344f)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=139) (book:=lenses139) (L:=rules139) (u:=120) (v:=65)
      (T:=0x1a4321cc2601836154081f04f150641c4310d03514c3a1dc410b47f1648f0a45b1f8430e04c1c00a0c04405c0c16880220250445e12462238090f8520847a058721e06c080500683c22c3d21c6d1ec5f0ec8308c60074851004a1e44b0a048174842281e1a81c1706e1385703807144610e4470dc42064651ac130ac330bc2c040810081806c0f1d4031348619c221bc140542a0b80d0103f1a0560148918c2707c0b1f4461d8451d0580486609082)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=149) (book:=lenses149) (L:=rules149) (u:=25) (v:=87)
      (T:=0x681307c611c075078912303f05c3d0c097040310e48608084204481f08d14c580d0091543310c351086822c2c0b80d064021945f220011987a1b85708c5c07438224051a8221685e1f48203c0b1dc502002f148040704705069094942486c0f06b1807b1283211479130372387202864144830380613c540ec931347f098781c43a0008a090031587e1387619c491d08f0446f12c620a8630545b0842b240360a007060730f808058271042d258401b487214291641b0305d25412)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=151) (book:=lenses151) (L:=rules151) (u:=123) (v:=140)
      (T:=0x1d85d0bc8e0cc292300003c0b1185216c5c190971b0260b867200500d84c20842180161109120c3900c7c1148f210630f42d0806d09c6f1585402072120341dc7a088892544d08455038940fc6e0f03a048040640a10c471387504c111ac051a40607457218610244a0c4620607114c151d001034851c0411a8872205e0ac230e0590b0661a0172344012c280907e0a81f0dc141ec8b03073078781443017c5a008251943b13c582487f0f81a228071247d0d47924c1b07081258100c890)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=157) (book:=lenses157) (L:=rules157) (u:=118) (v:=131)
      (T:=0x3c360a42c1e84715c371146d0608c0e862098221f055090642446a1f88a09c940180127c9b1d44f1c8731505f2105e20c5a1a0210341b1848e22c93074301e06327890160281d839008251989c0f40c1e45d0483410c0907c460fc520ac49040981300a0689d0d41e1b0532681612060104111a459050810b4992346e064561f4501702e01088054230ec651c0200204d2008f04c4e214972089621c320cc5b0003e0147425407128711ec440bc921bc861dc3112c890706700c2a1ac0e0e0171fc3c1440b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=163) (book:=lenses163) (L:=rules163) (u:=25) (v:=134)
      (T:=0x2786417c3116053184420f48d030471985d0e8412205a238871a8901447d0d4700e09a1e8811b05425c070dc2a0ac6319c730281506c6d10c8003c032642e26c4409c4c0787e01471228100800916c2d0f804098480e4111d89528c461a45006460060750d8451545e0ec912149812879274a22088b034080cc0b2486b0701f05c1a250682987f230891ec221b8121c8250d0240f04b218161e0620a4592584f1584d0085c24c210a01d14857210830fc4e1bc30050a70b0061947c27c9c0bc321d08f1dca1280130384908c40)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=167) (book:=lenses167) (L:=rules167) (u:=43) (v:=133)
      (T:=0x17c3d07c160883a1f82b194080a4031dc331ec9e09c04260a2190820082504009074241d47a044181c85119c2316c6927c121700c0a04f03c7f1082d0fc9b1f470054730001c10c8a1c43014c581183b2248f154a6138a3134170d40621896004901b48b24c9925c661d85004c9118038238940986a0b0a11a0201e47c0f8920783615c2f2906c114372940b0a89c220141780d280562049a028951109d20c611307811c19230051744a0d0540c463214840841b12c8d038800b852124071d0320e43c100621686f1b81a21ca7164411ac48)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=173) (book:=lenses173) (L:=rules173) (u:=80) (v:=0)
      (T:=0x8581b0a72ac4a0ec0c20c0f0fc6807472288a81789e1c0a404c510f0160d02a21423240981b8571109c2185c130392485b0cc260a47e040610b4041f4461a8951040b268061088f194660547b2842425c3623081024ad1241b2bc3114c88080180b80118c4e22c551e01e07c791508a13c620002f06421224520c0ae068482b0082008d0dc96094a01e81419c642384301c9b028402506b11c7c0142c180111fc2809c32168930e04d17487274451586f26491088840ac3505c3d140122947127c5f2a4a31cc1c1a43e038820343a12caa2986d164031dc75)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=179) (book:=lenses179) (L:=rules179) (u:=14) (v:=124)
      (T:=0x680a0749f28833114a32082312403278800c49129c1e16c2a0800d140020a45a03c412802211c24238852b8280bc102c0622741701c8913438050061209a158192c4590105c0ec1804c881487e23c4b21c320b4342048a18c3526439100360b80e13c11024b61dc86250a126c962a4641748c144421103a1306d1bc4a1808b084af1e8a61ac66054ad1e0581c43c1d8721c01624861254b207c831a40c154a810c572605e150051b0272ac371e4971a0aa0b0460f45f1ec671f0080acb30c09c0fc6e2b06a1d47d2948d048b7210741fc4e240251cc0b290260f85306c6524c1c)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=181) (book:=lenses181) (L:=rules181) (u:=132) (v:=133)
      (T:=0x16c802a0412a8b619c7117c911449e1e04e1d4422547b0047d084b10987f2249c0a455034200a00e23cac0580c2d427048300e89a2d022028371b89b1107a228092209611c45128972900f1e46f218461344905c4f044352507e0101a178902843c2bc68018982cc5a1884b10c85248530c88c1742404c9f06c5c0a81c08c99274482c8a70bca01c8691f0b721c381d0310541d2380728c841dc3d00c39180ad0783e06058158631cc142888b0086a184662346c07c40020830fc0b0d06b2c0ae130ab064700b43320400294a90ec8224c64140050d85219476298250ac6d0405416457)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=191) (book:=lenses191) (L:=rules191) (u:=93) (v:=30)
      (T:=0xd03e0484815c0f0002d200100c4850b80c0e85c18c182f871198141e077284a60a8511a8b10082928ca52fc1502c9c0cc611d0430f089004442587b154991086e2b8872a01d0a06f114112681702421014201f8af1584a0e0410582228897290b70f4901404709c530901e00c130d4b8238ad1a49b1a03707c041f45916cbc178652188f168952e8b0018261609e0fc912502f22867124a72a8b5118522f4401502c2d8190283b0c0932ac32034b40ac6d2c8a01c075134761f04e1ac9f234b9274392204b1301c2cc7908c1a2b06422c0706c810208c1b0bb1cc981880e0d84f2087a180a91fc83094921745f21072)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=193) (book:=lenses193) (L:=rules193) (u:=113) (v:=57)
      (T:=0x1c482244180ec7923817304621345c18463144771d426008bd0780a2c4200b0471185b2bc5906c9e0ac5f2b8161380e150921281d25c8b1085224c962286c1e8432acbf22494234291c02723c412309a0d03501813198731f8c62b09f124a92e09930c240049802495068bb274230f8830a8391ac7203c501a0080309008855040b52c0a00501f2909b13c000e06928cc204440120c70dc7b2a03d0540d1f46a0b4a60b8031e0210f087174451949c1b4281781c0e87c2942521433048ba2b4362880715c641bcb30c87612c2f2f074160b6180a70c08113088168441fcb22d067284b72a8190fc6e300312e4be02c5620053)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=197) (book:=lenses197) (L:=rules197) (u:=183) (v:=0)
      (T:=0xc352203313c400dc831106a2e8b512c011d83d2f424184620107b28cbf2146e1f08d0b43b02cc419cb7244a51f869248960847109c1d15c6c2bc2b304ac204a10e40d2e0c227c232741022cc607c0901c7314c420549b1e0130f85d2c84c29ca92640e2ac2f05c651784716450250281d44916c860c0542c48e23cb01543121c5a120740a495144581185f190160b8aa03c982a0a6134b31703f048792681410c521c8060201e31c8a0449c0889e30cb903038280802b4c00a8ae1b456070261c02025c931a07f290902d8663140a0e82c2307d1bc842f8a21e80518c60094bc0f0770004a2d0bb1ac45208361044e0c8890d0020641b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=199) (book:=lenses199) (L:=rules199) (u:=92) (v:=93)
      (T:=0x25003034481ac192fc472e442264b21b0630748b0484f030b40ac021cc7c140c3200c0128682b8521784105c221d43708c6423c0629c4e1243116c3d1887a024243081a2cc87214320041b00039174550d0c62b40f26c5c280bc15caa0b44b1445a3142e07c051f43f1c444164662d438180972407f1944d2a4532e02a1a474208980209f210791dca50d4863049a094282f48e298460b0be0a44c2246f22093310ab2346e080a1078162e8071e0720ec112b03c038612d80a0f8b71ec131a86709870290561b4211d8830c0a2114a8274101001410cbb2048c0101c160c7150b017c3a270a32547e0cc180d88a2bc9e0bc270540b2c49225891)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=211) (book:=lenses211) (L:=rules211) (u:=163) (v:=4)
      (T:=0x249d15c442bcb70f0b81d8862c06132cac1dc7e1684e338aa2f4391f46b048850c04f358462c423294160c4ca29c60314040907535c1f1340f1c0b90ac961e8980403325c280d08210c6f1fc0c114842d41420456244482b85d2fc9a1b8053009e19c022806c25040290c42ec272f8a623422330801a40e194730644201c1b2847426c4111cd3130b30b0931b47205c21054d1028cd124cf228502d8c2248ba0201e2ac5f1609c0e0891783a0d83d2309f0d43e254250b40623c640742f1701a1a05400c3f28c2e22c6a04cad264630a4b42887830ca81f01c23855148a90dc71034201440b044830604a198880a8d0318792c8872f03232059188533045b12c900ec7b348c7098c9)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=223) (book:=lenses223) (L:=rules223) (u:=23) (v:=94)
      (T:=0x2308910c6b2e0a604c55020762b4710149f2f02b1f010128941181f17c832ec180e820054061a0383708e00cc100481000a714cc52901624011324a12803207875270da26c0f1e061244961d0192f86d034363300c09caf2c81c17464278ac13c1b3187205c583408634c141300e0a8331e84d1686f164ab1383e22caa1e4c80e412088070a0cb23c2c02c990c0c337437188c2198772342f2b8b62d0d40b84524c561506728c4b36c8818cd814402208951487b11c491083f12069274a92c009338040c4d50ecc72fcb11fcb70f03d260d733ca2310a52cc41094840907d194232280a1b0ca11070268a80d05c2f47e0981d1ccd6300b517850180213646e25cd10b4402e4de3341a16c35348df15c85200871a8922e829)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=227) (book:=lenses227) (L:=rules227) (u:=106) (v:=106)
      (T:=0x889c27489308dc1c85c264391b4be300e7214b2294a32843c0e87b0d4a60f4ba1081326c0d0c40e144d30f8432a82930406058713582803c0b0242c09063114623109531c41330980b460250cb0d04a09884068971f0df398502b0cd124a81ccd52180800cb62b4da1587f0bc6b0a8931386c3245e030811e04615407228a01dc04240bc0c06a2384438c4f2b86e30cd407cd22d07a16ccf258252fc92060610cc2b174c50b89e328481901e1d85416880290121c021268a2050272bc8d220c8384200703629c3b2f440344872acd917c8222c671a4e006cd720c792e0b52e49119815374521d4c636c3f0c8101d04b130173881d14cce27cb715c4d0e059378d823c7d160190087e2ccd00dc11014652ec6811c8c0286f2a4b12c023)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=229) (book:=lenses229) (L:=rules229) (u:=107) (v:=0)
      (T:=0x8b51285d22c632b8430a82f2c4060e03e270852e47a2f052218373503d280da0e805140a4374243781725cc7038080a06b0cc402081502c8c15cad26073150901d8cb08c6029c2d030ce2dc5a060921fce2314352883106844084653581123ce71b87011c953485e198cc340bb300bf074132c8c21e44f1f458380683641f1b02626c74004c8204e4134492209f278891204c39480324001d49a09c6d078d81a4e11647c1387830cb30481c2f8c12e8d13346717cd3250461c46f3988e040d7190201141b0c0a30d0c438c7e24c1916cb633c0d0b0a61842232877244551c8992b0562340a05083104321a8290240f31896058df094dc294510103b36ca10f0d50d88714cbd1ecb82109d0fc3901cb00b82b108af1888a1704b2d0032aca9)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=233) (book:=lenses233) (L:=rules233) (u:=171) (v:=171)
      (T:=0x2b82a0ac4e12829044e826c15208160343229c870f4df1d03b16c7e134c238c7a1d4d5068651606021013344ad0cca82f00c2b0eb20066024b12ec283284106cab050081f4c51ecb01ac760608b278902a8c90d02232cc0168c31500f2447326468040702c83f170023908d35c92004c402889260310b8d434036398cc298192146729088130071746e2548128035108d83384b1c42f094a53b8551bcb92a4b62d4a10b4c62f81c2cc3a388621244320c442d0003800b00cc823c8a24cb82e8cd3649d13c451dc2608c94348dc1f052038243587809c86394bf1c89a25839384c1178a21e41e2f4531403e25c5f0b0ef378da158400182036c633a4c7164610f01f120460e03734cb705cdd39c473a86427c1d084571fc3028c6a0489c144cf1a46c1b4af)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=239) (book:=lenses239) (L:=rules239) (u:=217) (v:=145)
      (T:=0x30455350952848b28cad1646f2287f3bc4c20c6b34c69354b815c09014b518cb137c372e8b33b40a128580d4db214131c439280cb0acc50347a1f8bb2f8e526cd828881088e21985e1889f2404d310000940712cc02a47d138260b4482d8ee30cb21a80c110d117cc61c0452683b0b08d2d0aa2b8020844921c19248eb0d84f264103a4280f4c72901235cec24c4100c060f8ab2dcd9270c223ce7218dc2f0cd1d8c91e41a38046078340a8d0258bd010332306c3689e0200e0a4e125c151805209c84390170e830378e629c5d10065260cc1cc243a094184ca08cb90801606c8933c433747c02ce33a8541e0a816c881b8bf19c1f0fcce05032294112985a03c741c8af2083c0e0d2070472c02f1905024418200c82b09d108311dc5c158011b451358751a0530b88e0747b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=241) (book:=lenses241) (L:=rules241) (u:=177) (v:=0)
      (T:=0xc7d248d53c05e340072100b18c201b4df1e4d7284ea2082713c810b0bd1544d2644a394f71187f0e49d0cc5619c60374511d46f360ed0902a26c1b03ce90a4961aca6310ca2b4cd2447a3c81c054012c43e1a05a278c8078112bc3c08c3439cd20600d388ce2fcb4308582e0b205c08170aa0e88c2a0e029453114871242f28cc736cba23c13190953bc311c4b70d87630042100731c84110cc11dc372d8700c0ee250650488e2ecda318a20b84821844148a4384a92343b2ac5d024162ccb9164c32d4be33ce30301934ce60d4220f4ae0401f3249f16c690fcb000014074f31ec90330ac32cc529c6a25c283a00e0689a0ac253b0d91b874140dc1846615c32270381f8473d8e412c98130542f02d2004e098833aca0358783786c0846202885018d117cf1350931f0022248b)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=251) (book:=lenses251) (L:=rules251) (u:=84) (v:=67)
      (T:=0x8873040ec01c1d3f8b220c2e22c0f13c5e33856144ff358da1940a32cf12f48d0ac7a0a86207084308fa2f83a244641647e294c00b01b204f0020f7140d92dc4715c9f09ca3154e437c12168a6124330c88c278ef224ab1387813086148881b898310722646c100d22d0e53743d1044211848228752e46f3d4293d8ae0f8970ec741a83734ccf3b89c320b50c07d04ce3238ca084450e05b2fc23334263acb8060ba15036354443403f20805170dc3a87f07879258b02407b26c430b4241d8f9064aa3c869388cc024c6288851c0d43cce03a4e632461068390349a3e0603ec142ccbc054712a4a72900e23c341aca8094172b44b128e814c5d2c4b6030bb0a0d10586639cde0bca131caf008c10f09d20087080d72547c1a0041b40b3d0ed17c930c4922b0c500c1f30c9436c58044a019c7718c35134e136006)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=257) (book:=lenses257) (L:=rules257) (u:=241) (v:=0)
      (T:=0xcf80a80703497304fa0c4c4384e64085c124012c4862a09e4008b198be0b01424c35330a52386926055284ce02c7230cd81c0b83a06507c88240f311cb536c78318c92680910c841ec560f0b734d0718875060a63bc263b4fe358372b0520ec6f114dc090aa2503f2f4f13905820cd10a0e2044f7288ea0e4801348c1d89d3784f32c0f1805117c7e06c7d104fd3d4331681704cb212cbb3542e1b01d2b86a1acaf0706d0bcd42e84a2cc120585b0c8f43f0401f01a1fc5e14061038ca138df270772344c204383aca33d81038c2934082164e53c0bc0f8952ac25374441b83a14cad0d8d73fcec09cee29c191d063418d22d83d15c7a214420209b320c71e4da2d0463c8912241e190e92e471364c21cc0a33ca0150991a08f290cd0d0920542d2fc672290127ca921cb0000481750339ce0314303ecc02580c0182b3e40208423)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=263) (book:=lenses263) (L:=rules263) (u:=225) (v:=213)
      (T:=0x2f83b2a8e1088433dcfa180e42e002158b222500034390e88b3e4ed168f30f8772440f010593f829328141d8ec0b0eb23ca026c2a3d4d80dc673c86638cc41ec6427426090bc2906c1fc870ac9f3b8ef0d8111f45b06c690943f35c9a1840c214a73d06d02d07354f83fcab05c500750622075024cc2fc4512c35151031a8db2085f264c82c04f2b48634501368f009ce71d0481b884170a5234341c0a1378192387835007394a3260e22ecd0348d614c2e398b5144f615cbd1bc230a0524086b3ec791e80e18815014ba1c8e81f0ac1a04600032230e9040922507e288122a4ce3c4fc318162bc210700a2dc97258b9078b429893018c931cd30e0d912803124800f4812d8652541f33c181c4c12ccc3370cd16083004cb02044134dd3f43c080c20cc400c09c04c2f1cc2d2c4c52785d2a055138421790411c3118c8a24105068c03a8ae3804c104df)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=269) (book:=lenses269) (L:=rules269) (u:=17) (v:=101)
      (T:=0x3c762e8a91ac8a2bc771c43132cdf3807a01cca0f083314d2058151584a118f602009094a5070371d0f2438b80480b0e0d11e4d83f4bf238ff3410a150e42b83f220e826428188683f8952f48b1bd0d27c13098d91481d318f53dc202d445170020bc970c0010a4b1408481d4c23bc50305092406617ca4268c806803398ab1fc7212492430573ad0f08455420512d0d608cd3090d51f0cc38c332f840338ed2c863178dc410f03ec183d07311cd4214ad394ec06c140ac7814c91250dd0304d1102e2303516c9d07c043cca6400c9044f1174982784333c9312c87210363345a05c342ec8f2d8100003e1950313c6935c421f8222341e1b4fa0183a388a02f0db39d013f0a309c7d164962b0642a8a8028b03e0b3270e11845830c2a1b8a10c8601a8893683d014ea2dc670ec86035074186c4149b29c413004c1c0812e42c31cde42c7b0b44e3100e3e4a20e4e93b819)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=271) (book:=lenses271) (L:=rules271) (u:=16) (v:=234)
      (T:=0x400de2b4ba30c0f000e82b80e3a421268b93f0af2c04f0e002320f00c0750a8d1394760c45d25cfb410d638cca0306e074bc1045500ce7390a52fce00041b1acce16871388e10289b2145916c2e180d43344c42057280f60d8b43e870114b732cfe0cc682b0d51e43b0406943ceb1345f20c22024632386a200d80a008364580a491048773cc7c3c4be229070105601c62035011cc9034cf92ccf22e0320d10a1bc3c330162ac9409414108c714ca7234541b0203b426068431844a3743f07c78138471d06602d030b064140c92208904d0c0e9022487f110b112c962c8a621c3d414061b45e3dcbd3d42d05c191ecc41c8a1070392889f2d8ef09c48264ff3042335caa054da0ad0d2ec9d270ea0f895314db33c8c04506208d022c513e0c0290a9210860148128d0919c49318522a0930d4651f87a398ee0dcd20905c23cdf260dc42cc23d07d2d4fd278403b0460782f43818)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=277) (book:=lenses277) (L:=rules277) (u:=246) (v:=54)
      (T:=0x1348407cba2f0991d4123446e1e8b13ccec05c10128923343d37025038da25036358cb3c82736cbf2c8c429c3344c9a41ce0140163a0512a8d20d4f5450f03403f37cd53a8b611c7d3b4010b83b1d88017ceb444c22d4220446a2946118cbe37408328153606b24430130e43dc2a1d08e3650d118ae438ef2b05d1bc582782f154833ec2335cad0c89d255081ece9324e32310316d151585a26ca3384fe350440dc263d8c62cc210c4b73143e31d17120e51c4073e4884305720820100f12050919c600644e1487330009258282982b1c0cc1fc6624c65414de2347c0507e304863f4342e0243d0182ec78399001a4bd2810f23c6d25d044086c1049f2bd011e510428873fc6402c721a116288590008b12cce224b9150774180f1081e3f01b44805284ee030032d03a2c0a92ac1d0b4a8290c342c4f10c020a40d14c9832049228e20280421438240fa34c9c0701a3e0130e4060f062114e70b0cf)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=281) (book:=lenses281) (L:=rules281) (u:=53) (v:=0)
      (T:=0x88d048de3a1132690913c20058260fc9338448064cc090b1149042a0e70c0db10ca61fcc11d0a50d8d30a88115d1135885388783e40f45c6e150692f4b9140d9004403c04b3703435406400bf06c903147d3bc5d2789d2a8bb254461ac1031c0a0891533c383f0fe4685f4186647c873c86440c702d48803076434832c82e22c3d1b4f4054a1340b60210a43c8f1ecae1101f134c3074723acad460c828c991682d390cb0e8973b0fb0cc29160f63dc590a0323e8ed2583b328e50b05b260a2325192b0ea1cc1c3084c078452bc7a2390e42c092dcd1280143d46c0f08a0bcb32090c1dc0d224b41c502194f32191e19d071791b3fcfd0e4ce4502302cc60446a11c942e8ab2709f170ee1f0c42441a2f90101cd40d4dd128f110400360512e0bc1a0551bd16038f81e4e3210d7440562002b34837290753007e29c4236831398a9414532c02533418124e02483e09c170844e4209b448e937c132300318c61)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=283) (book:=lenses283) (L:=rules283) (u:=269) (v:=54)
      (T:=0x1d4be4201f0b8a70a48f090541b50a028021cc8734011388eb024c6184e91ac1c01c6a3804e270cc03cd83d10f3e49d018f33504c314101b8163c4703c0333b89a140531110c0e913210c03fd06468d61b0792d8810c8393103c2dc132b8980d03e198604088b0e031010a04546932ce511c4a2fc5a2444609821240a14782b13c2524899320bb0dc6f35cfe2c104460173d90e1f858219003384147cfa2f47a40c7f214fc0a805364b21f4482b4ea374c22943f1440e36d093d4c7458c930c8826ca93050b134220505600c67164b41c4622a8ac3689425c5b2385d2582027812170ca390cd46c95124f2288af290652e87b3e0b52284b3791210ca3440e737c2d060154507208d193703d17cd11d00b2f0f73a1112089320ca815cb9108b1298301d88d0d48933c7c3ec68230ab1541a1dc0d06cef19101078fd34cb84351741c3614905064e118c273b0d50bc081009f1147838c1d3b4801783b39828030d20b0b3)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=293) (book:=lenses293) (L:=rules293) (u:=138) (v:=0)
      (T:=0x87e3b49b420c31146b041153dc4c440543207129ce4330964086d3008841918090732fc3a42856478e319c611787b338233590e340c518cee1bcac0704907881218383cc69448092082616c1b0284748c922a42a1f5210d42d380b41752627c3e22c8525091490de1d4f943477164e612c16234f52e08e3e8433480e034b1370050c8202b8ca2d8284149904c523a4eb01d1b400fd100b23182e2e8bc1e0a347065458d53f836138f10f401274510c0aa28018050a429415064a12ac311409c0003c3c04f0dcff351171911d288792f4bb0bcc72cc413f101468063a8e814c12261040a4b732caf08433010dd2c00c03cd3108fb23cb93d08c05c4a39c581d90c3e07437d25240952108a0fc9e49c5c2d4e10b0344807c0aca824d221180b0685a09c83021131a0f20e4872001f1201d2b46e3bc62310d143cd7088cf1e85f180663891f15d0b0ecbe1c82546507224c11b10325ccd394a61c0c915511134f6450111a84430909268ec1fc0336cd9)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=307) (book:=lenses307) (L:=rules307) (u:=14) (v:=234)
      (T:=0x3992441530450b24a865244fc1b02340c0b2684d46838390630201b1212f15c900f51b36cba3a527330ea2f4700806e434fe2f84e2051927cd1124243344c2a5224dc0638c951aca43ac64168ce02915474d42e0a62a1114cc18035012009d2dc7a0309907ca22ec1917d12259091290b2344b21c2d4107d35cc624d362304f2a88e371163e4d90d46d3b42222032208073c421388de144e14b4bc494ca015201bc5907002304553bc363b80e00d130112c3c0f825c3c044f62842f148b0118613e8a51d0581d4344b8fb39c3710c5011d1c0c4452c4da4849b0fc6614c784010c09c680942a151260b8dd45d2b354c321472314a7420bf43c9e0791e2107147cd6280603fc8a4187b2183b320a316cb33c8833248b0a502050c705cab32c132b81a2d8772d40f340fd0f8791cce50547f2b4ec3d06a0b0623ccc21f05e0cc4219d0a110b42b0d802507380413dd28174c03d4cf3a11848cd31007e37caf440690ac944a47623c9c04931438300742809839158922e43a260163105c348894c810)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=311) (book:=lenses311) (L:=rules311) (u:=256) (v:=153)
      (T:=0x2f91323c3e0f004284af4ac034b0f51e9004308743905418db110d62ac3209495045291c01a464b7050c4100f745d3127ceb0186d3e8983989a1fd0309c054a016134ae364b82e82b34cc82d077098230b06e2f4f01a036388a41d91e3cc51109010e424228b93381f0790d490a60a4174b526170302c4fe3e114288ff28c4f384134445e26c900cc9d0bc8401d340883f304e9040e43a04a20c6c294752a47d3d09c0ec9647d042cc281cd1b155271f09e26510460662fc4c0b4cc16cdc42c311043818d16114003c48b0091c3b4a70d45a174b52f001494cd15021070d24688037cc702c521e4d5224cf34082048c548809028aa280503b92a3287213888379373f0fb19c7b1ac650f521424810810a18437250c23245f4c8b64807e12c8c448ec1d01838d0f0646f3a8592448e381024ccda4d40f0e86a47485374464bc4710cbb4b8f232cd44201512460344c61c4ad2b0341592341cef06d15188b030c92234e52c82a02053301361600c24c7825c1d1a4f915ce73d8fd120864c00d0b8a8038d8190d7)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=313) (book:=lenses313) (L:=rules313) (u:=59) (v:=30)
      (T:=0xf0c542cb11c45e114da4b07b035171c8181e4b209c1f2a85a1a43333ce4004853386e240f441c38024201740c06cb3160b416cdd4503a0453b0951c0fc16439280b0b82bc841545046898494071fd302f01d38c6d27c1915c4614c0e180e21588f1490537c7c03c4230527295334853930d341c0124587832511289220d0eb3d4650213f0b8fc3f8592d4d235c36280910404f29c240849d46013398f94643118cff21c663c8d32e50400cae0dc8c20cbe26d2b1502b478c43bced4b52a0bc8932c624a48a264c83dd0d0788149073128971d4b60d4f31202239c8d3e8de28c7e354473a44e4d4ba2fc17418cd2b50124d3a050063c4802eca12f43d384444bd3e0687d218b712c953451f070f8319310a0a90544c258402c11d3709c361093091b08cf01bcfd3a82a2a1031240b1050c498ec3944342892380764d8ab1b0d60ecd4268943b8c0171121a8d94c80a190d022ce8220a648cdb44c510e4ac2392e2910f278f61e8004204d0983e4dcca40877009201ac670a4fb0b538401101a0743311517c8231c61)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=317) (book:=lenses317) (L:=rules317) (u:=40) (v:=139)
      (T:=0x34932140821910f220b5201111d1182ad2508895234bf4c5261c81118813038f04543f2f0604b49f2d9383acc044d390089c32512118e31f09b030ed2e45b3e8af138984dca409c55050d0074180ccb200d193e024280830c91a14497370e02584d4252c298aa310fb058de1c0dd2dc201f4071600d318913cc6839c893c52b3fc5d0d4d61ac101d8363d0a23b8014f8262a523354094bc6f1cc414d130228442f4e931c123680a068e12a063351162404f1512a4ec39438661310d3206537ca33308f0545911d3f4d51f1a49a33cf93607a294fe30856410430ed0a2506a404081ed00124613280407cf70842e2190732d2848510398ef45c710ac750004a15c8c2ecfd47806339033c8310d0b421c7f0c1142147e364be42d1b22c6c304cd0f0404886736c793a09e16908249331082f264d13949d23877170051212417c4b314ac480ec49cea05ca129c521793d3d80b2c45324d020b06d4d92e4f1060e10c3d43d4a4813901903d3a35c372cc2806c2a0f8b0388234742d1b8250a4d34703a078c3210783f01c2b5052b845)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact solves (p:=331) (book:=lenses331) (L:=rules331) (u:=127) (v:=168)
      (T:=0x4001820027240bd3251513c0c52d4622cd312c2d4a0584bc3f0d81402cc1178133d8cc0781d0987143cdb4680e29cd43148e4813d445173352b0b084360a5290504c86146d453a4d20201541c22504f20ed220c43e00ca62ec433b42f0253902825370242a820058cf448a30ad0e07074475361350a4fd01284694dc6221c2a50cbc2312a10830388634f0f724c6b424103849f528be3ccc22c0e725cf93452d494c61fcf10dce61e8ba11c04148dd4cc7b320ff478f43c0fa009180d0b7170b942cb81cca94c547144d01a03244cde3e04e08c921283a390ac4c0b22d4911dd02130ec0f03d03d050192c49c83104b10e549328780ccd91d8563d4fd1991f2712630cee254ae1c8ad218df2687c35807500b34ec2e4208848c5a470c7510673ac440152e2049e3546c418852a06e048fe234214f8702609d4640d1bc1b4e8960641a194a012457440c4459032fd34520ab0e07d251423a05b0a52905d353ecaf300a24303535c64450b41f85f165211748f4346a1808232c403686d1182853c4538c8a53855224ce07c993f0532d9241d4ef15138410e512079044ea26ce0)
      (by decide) (by decide +kernel) (by decide +kernel)

end Ordinary

open Ordinary

theorem main : H1 → H2 → OMA.R_OeisA240088_conjecture_R3.H1 := by
  intro light heavy m hm hs h
  rcases h with hp | ⟨p,q,hp,hq,h₁,h₂,he⟩
  · exact primeCase hm hp
  obtain ⟨p,q,hp,hq,h₁,h₂,he,hlt⟩ :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%6=5 ∧ q%6=5 ∧ m=p*q ∧ p<q := by
    rcases lt_trichotomy p q with e|e|e
    · exact ⟨p,q,hp,hq,h₁,h₂,he,e⟩
    · subst q
      exact (hp.ne_one (Nat.isUnit_iff.mp (hs _ (dvd_of_eq he.symm)))).elim
    exact ⟨q,p,hq,hp,h₂,h₁,he.trans (mul_comm _ _),e⟩
  let n := m/6
  have en : 6*n+1=m := by unfold n;omega
  have sn : Squarefree (6*n+1) := en.symm ▸ hs
  rw [← en]
  push_cast
  by_contra g
  change Gap n at g
  have hn : 1000000000<n := by
    by_contra! h
    exact small h g
  have late (l : ℕ) (hl : l ∈ auxiliaryPrimes) :
      ∀ r : ZMod l, r^2≠-2*((p*q : ℕ) : ZMod l) := by
    rw [←he,←en]
    push_cast
    exact sieved hl n hn sn g
  have large : 331<p := by
    by_contra! h
    have init : ∀ a : Fin 332, a.val.Prime → a.val%6=5 → a.val ∈ auxiliaryPrimes :=
      by decide +kernel
    have ht := late p (init ⟨p,by omega⟩ hp h₁) 0
    simp at ht
  obtain ⟨x,y,z,hx,hy⟩ := seed g (by omega) sn
  obtain ⟨hx₁,hx₂⟩ := lower g hx
  have arg : 6000000001<p*q := by omega
  have eq : x^2+9*y^2+18*z^2=p*q := by omega
  apply g
  rw [show 6*(n:ℤ)+1=((p*q:ℕ):ℤ) by omega]
  rcases narrow g hx hy with ⟨a,b,c⟩|⟨a,b,c,d,e⟩
  · exact light p q x y z hp hq large hlt h₁ h₂ arg late eq hx₁ hx₂ a b c
  exact heavy p q x y z hp hq large hlt h₁ h₂ arg late eq hx₁ hx₂ a b c d e

end OMA.R_OeisA240088_conjecture_R3_H1_R1
