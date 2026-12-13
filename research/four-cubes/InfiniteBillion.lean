import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinitely many representations through one billion in the exceptional classes

For every |n| ≤ 10⁹ with n ≡ ±4 modulo 9, the four bases may have pairwise
distinct absolute values, each larger than any prescribed bound. Moreover,
one may fix the pair sums and prescribe congruences to a single initial
quadruple modulo an arbitrary positive integer. See theorems rich and infinite.

We use the classical Pell method for a mixed pairing, as in Mordell,
Note on the Four Integer Cube Problem (1936), and Schinzel and Sierpiński,
Sur les sommes de quatre cubes (1958), https://doi.org/10.4064/aa-4-1-20-30.
Scaling the discriminant enforces the congruences. Strict inequalities
between the two displacements give distinct absolute values and growth
in all four coordinates. The two initial differences must not both vanish.

The second part proves existence of the required seeds by bit sets.
The first two entries have negative cube sum. Erasing one bit excludes
repeating the same base in that pair. The final two have positive sum
because the full target is nonnegative. After a possible change of sign
we obtain the initial quadruple for the Pell argument.
All finite computations use kernel reduction. Run sequentially with
Lean 4.33.1 and Mathlib, allowing about 20 GiB of available memory.
-/

namespace MixedPairs

private theorem nonsquareScaled {D m : ℤ} (hd : ¬ IsSquare D) (hm : 0<m) :
    ¬ IsSquare (D*m^2) := by
  rintro ⟨z,hz⟩
  have dz : m^2 ∣ z^2 := ⟨D,by rw [pow_two z,← hz,mul_comm]⟩
  obtain ⟨w,rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp dz
  apply hd
  refine ⟨w,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
  linear_combination hz

-- A positive Pell unit for D multiplied by a prescribed square gives
-- large steps in the original orbit, with displacements divisible by m.
private theorem scaledPell {D m : ℤ} (hd : 0<D) (ns : ¬IsSquare D) (hm : 0<m) :
    ∃ p q : ℤ, 0<p ∧ 1<q ∧ (m*p)^2+m*p=D*(m*q)^2 := by
  have h : 0<D*m^2 := by positivity
  obtain ⟨e,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare h (nonsquareScaled ns hm)
  refine ⟨D*m*e.y^2,e.x*e.y,by positivity,?_,?_⟩
  · have hxy := mul_le_mul_of_nonneg_left (show 1≤e.y by omega) (show 0≤e.x by omega)
    omega
  · have e1 := e.prop
    linear_combination -(D*m^2*e.y^2)*e1

-- For u<v the scaled Pell displacement lies strictly between u and v.
private theorem between {u v m p q : ℤ} (hu : 0<u) (huv : u<v) (hm : 0<m)
    (hp : 0<p) (hq : 1<q) (unit : (m*p)^2+m*p=u*v*(m*q)^2) :
    u*q < p ∧ p < v*q := by
  have hv : 0<v := by omega
  let z := m*q
  let t := m*p
  have ht : 0<t := mul_pos hm hp
  have hz : 1<z := by
    have := mul_le_mul_of_nonneg_right (show 1≤m by omega) (show 0≤q by omega)
    unfold z
    omega
  have eq : t*(t+1) = (u*z)*(v*z) := by
    dsimp only [t,z]
    linear_combination unit
  have sep : u*z+1 < v*z := by
    have h := mul_le_mul_of_nonneg_right (show u+1≤v by omega) (show 0≤z by omega)
    linarith
  have uz : 0 < u*z := mul_pos hu (by omega)
  have vz : 0 < v*z := mul_pos hv (by omega)
  constructor
  · by_contra! bad
    have ht' : t ≤ u*z := by
      dsimp only [t,z]
      simpa only [mul_left_comm m u] using mul_le_mul_of_nonneg_left bad hm.le
    have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht' (show t+1 < v*z by omega)
      (by omega) uz
    exact h.ne eq
  · by_contra! bad
    have ht' : v*z ≤ t := by
      dsimp only [t,z]
      simpa only [mul_left_comm m v] using mul_le_mul_of_nonneg_left bad hm.le
    have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (show u*z≤t by omega)
      (show v*z<t+1 by omega) vz.le ht
    exact h.ne eq.symm


private theorem displacement {u v m p q A B : ℤ} (hu : 0<u) (hv : 0<v)
    (ns : ¬ IsSquare (u*v)) (ha : 0≤A) (hb : 0≤B) (hne : 0<A+B)
    (hm : 0<m) (hp : 0<p) (hq : 1<q) (unit : (m*p)^2+m*p=u*v*(m*q)^2) :
    0 < A*p + v*B*q ∧ 0 < B*p + u*A*q ∧ A*p + v*B*q ≠ B*p + u*A*q := by
  have step (C D w : ℤ) (hc : 0≤C) (hd : 0≤D) (hn : 0<C+D) (hw : 0<w) :
      0 < C*p + w*D*q := by
    rcases show 0<C ∨ 0<D by omega with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have apart (U V C D : ℤ) (hU : 0<U) (hUV : U<V) (hC : 0≤C) (hD : 0≤D) (hcd : 0<C+D)
      (eq : (m*p)^2+m*p=U*V*(m*q)^2) : D*p+U*C*q < C*p+V*D*q := by
    obtain ⟨h₁,h₂⟩ := between hU hUV hm hp hq eq
    have h₃ := mul_le_mul_of_nonneg_left (show U*q+1≤p by omega) hC
    have h₄ := mul_le_mul_of_nonneg_left (show p+1≤V*q by omega) hD
    linarith
  refine ⟨step _ _ _ ha hb hne hv,step _ _ _ hb ha (by omega) hu,?_⟩
  rcases lt_trichotomy u v with h|h|h
  · exact (apart u v A B hu h ha hb hne unit).ne'
  · exact (ns ⟨v,by rw [h]⟩).elim
  · exact (apart v u B A hv h hb ha (by omega) (by rw [mul_comm v u]; exact unit)).ne

private theorem preserved (a b c d m p q : ℤ)
    (unit : (m*p)^2+m*p=(a+b)*(-(c+d))*(m*q)^2) :
    let l := m*((a-b)*p+(-(c+d))*(c-d)*q)
    let r := m*((c-d)*p+(a+b)*(a-b)*q)
    (a+l)^3 + (b-l)^3 + (c+r)^3 + (d-r)^3 = a^3+b^3+c^3+d^3 := by
  dsimp only
  linear_combination 3*((a+b)*(a-b)^2+(c+d)*(c-d)^2)*unit

/-- A nondegenerate mixed pairing in a nonsquare Pell fiber produces
arbitrarily large, pairwise distinct absolute bases in any prescribed
congruence class of the starting quadruple. -/
theorem large (a b c d : ℤ)
    (hu : 0<a+b) (hv : c+d<0) (hab : b≤a) (hcd : d≤c) (hne : 0<a-b+(c-d))
    (ns : ¬ IsSquare ((a+b)*(-(c+d)))) (B M : ℤ) (hM : 0<M) :
    ∃ x y z w : ℤ, x^3+y^3+z^3+w^3=a^3+b^3+c^3+d^3 ∧
      x+y=a+b ∧ z+w=c+d ∧ x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧
      z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
      B<x ∧ y< -B ∧ B<z ∧ w< -B ∧ [|x|,|y|,|z|,|w|].Nodup := by
  let u := a+b
  let v := -(c+d)
  have hv' : 0<v := neg_pos.mpr hv
  let K := |B|+|a|+|b|+|c|+|d|+1
  let m := M*K
  have hK : 0<K := by unfold K; positivity
  have hm : 0<m := mul_pos hM hK
  have lb : K≤m := by simpa only [m,one_mul] using
    (mul_le_mul_of_nonneg_right (show 1≤M by omega) hK.le)
  obtain ⟨p,q,hp,hq,eq⟩ := scaledPell (mul_pos hu hv') ns hm
  let L := (a-b)*p+v*(c-d)*q
  let R := (c-d)*p+u*(a-b)*q
  obtain ⟨hL,hR,hLR⟩ : 0<L ∧ 0<R ∧ L≠R :=
    displacement hu hv' ns (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd) hne hm hp hq eq
  let l := m*L
  let r := m*R
  have lower (x : ℤ) (hx : 0<x) : K ≤ m*x :=
    lb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤x by omega) hm.le)
  have hl : K ≤ l := lower L hL
  have hr : K ≤ r := lower R hR
  have sep : K ≤ l-r ∨ K ≤ r-l := by
    dsimp only [l,r]
    rw [← mul_sub,← mul_sub]
    rcases lt_or_gt_of_ne hLR with h|h
    · exact .inr (lower _ (by omega))
    · exact .inl (lower _ (by omega))
  have cong (x t : ℤ) : x+m*t ≡ x [ZMOD M] ∧ x-m*t ≡ x [ZMOD M] := by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    unfold m
    exact ⟨⟨-(K*t),by ring⟩,⟨K*t,by ring⟩⟩
  refine ⟨a+l,b-l,c+r,d-r,preserved a b c d m p q eq,by omega,by omega,
     (cong a L).1,(cong b L).2,(cong c R).1,(cong d R).2,?_⟩
  dsimp only [K] at hl hr sep
  have a' := abs_le.mp (le_refl |a|)
  have b' := abs_le.mp (le_refl |b|)
  have c' := abs_le.mp (le_refl |c|)
  have d' := abs_le.mp (le_refl |d|)
  have B' := abs_le.mp (le_refl |B|)
  rw [abs_of_pos (show 0<a+l by omega),abs_of_neg (show b-l<0 by omega),
    abs_of_pos (show 0<c+r by omega),abs_of_neg (show d-r<0 by omega)]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
  omega


private theorem cubic (x : ℤ) : x^3%9=0 ∨ (x%3=1 ∧ x^3%9=1) ∨ (x%3=2 ∧ x^3%9=8) := by
  have he : x^3%9=(x%9)^3%9 := by simp only [pow_succ,pow_zero,Int.mul_emod,Int.emod_emod]
  rw [he]
  rcases show x%9=0 ∨ x%9=1 ∨ x%9=2 ∨ x%9=3 ∨ x%9=4 ∨ x%9=5 ∨ x%9=6 ∨ x%9=7 ∨ x%9=8
      by omega with u|u|u|u|u|u|u|u|u <;> rw [u] <;> norm_num <;> omega

private theorem rangeCube (x : ℤ) :
    (x^3+1)%9≤2 ∧ ((x^3+1)%9=2 → x%3=1) ∧ ((x^3+1)%9=0 → x%3=2) := by
  have h := cubic x
  omega

theorem nonsquare (a b c d n : ℤ) (eq : n=a^3+b^3+c^3+d^3) (res : n%9=4 ∨ n%9=5) :
    ¬ IsSquare ((a+b)*(-(c+d))) := by
  have pair : ((a+b)%3=1 ∧ (c+d)%3=1) ∨ ((a+b)%3=2 ∧ (c+d)%3=2) := by
    obtain ⟨ha,ra,sa⟩ := rangeCube a
    obtain ⟨hb,rb,sb⟩ := rangeCube b
    obtain ⟨hc,rc,sc⟩ := rangeCube c
    obtain ⟨hd,rd,sd⟩ := rangeCube d
    rcases res with h|h
    · have e := ra (by omega)
      have f := rb (by omega)
      have g := rc (by omega)
      have k := rd (by omega)
      exact .inr ⟨by omega,by omega⟩
    · have e := sa (by omega)
      have f := sb (by omega)
      have g := sc (by omega)
      have k := sd (by omega)
      exact .inl ⟨by omega,by omega⟩
  rintro ⟨x,hx⟩
  have e := congrArg (fun z : ℤ => z%3) hx
  rw [Int.mul_emod,Int.mul_emod x] at e
  rcases pair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,show (-(c+d))%3=2 by omega] at e
    rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with hi|hi|hi <;> rw [hi] at e <;> contradiction
  · rw [h₁,show (-(c+d))%3=1 by omega] at e
    rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with hi|hi|hi <;> rw [hi] at e <;> contradiction

/-- One representation with pair sums of opposite signs. The two
differences must not both vanish. -/
def Start (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ 0<a+b ∧ c+d<0 ∧ b≤a ∧ d≤c ∧ 0<a-b+(c-d)

theorem startOf {a b c d n : ℤ} (eq : n=a^3+b^3+c^3+d^3)
    (h : 0<a+b) (k : c+d<0) (ne : a≠b ∨ c≠d) : Start n := by
  refine ⟨max a b,min a b,max c d,min c d,?_,by omega,by omega,by omega,by omega,by omega⟩
  rcases le_total a b with ha|ha <;> rcases le_total c d with hc|hc <;>
    simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,ha,hc] <;> rw [eq] <;> ring

theorem flip {n : ℤ} (start : Start n) : Start (-n) := by
  obtain ⟨a,b,c,d,h,hu,hv,ha,hc,hne⟩ := start
  exact ⟨-d,-c,-b,-a,by rw [h]; ring,by omega,by omega,by omega,by omega,by omega⟩

/-- Pair sums can be fixed once and for all before choosing the desired
bound and the modulus for all four bases. -/
theorem liftStart (n : ℤ) (res : n%9=4 ∨ n%9=5) (start : Start n) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ 0<a+b ∧ c+d<0 ∧
      ∀ B M : ℤ, 0<M → ∃ x y z w : ℤ, n=x^3+y^3+z^3+w^3 ∧
      x+y=a+b ∧ z+w=c+d ∧ x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧
      z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
      B<x ∧ y< -B ∧ B<z ∧ w< -B ∧ [|x|,|y|,|z|,|w|].Nodup := by
  obtain ⟨a,b,c,d,h,hu,hv,ha,hc,hne⟩ := start
  refine ⟨a,b,c,d,h,hu,hv,?_⟩
  intro B M hM
  obtain ⟨x,y,z,w,e,rest⟩ := large a b c d hu hv ha hc hne (nonsquare _ _ _ _ _ h res) B M hM
  exact ⟨x,y,z,w,h.trans e.symm,rest⟩

theorem infiniteOfStart (n : ℤ) (res : n%9=4 ∨ n%9=5) (start : Start n) :
    {v : Fin 4 → ℤ | (∑ i, v i^3)=n ∧ [|v 0|,|v 1|,|v 2|,|v 3|].Nodup}.Infinite := by
  let S := {v : Fin 4 → ℤ | (∑ i, v i^3)=n ∧ [|v 0|,|v 1|,|v 2|,|v 3|].Nodup}
  obtain ⟨_,_,_,_,_,_,_,grow⟩ := liftStart _ res start
  have unbounded (B : ℤ) : ∃ v ∈ S, B < v 0 := by
    obtain ⟨x,y,z,w,e,_,_,_,_,_,_,h,_,_,_,distinct⟩ := grow B 1 (by decide)
    refine ⟨![x,y,z,w],⟨?_,distinct⟩,h⟩
    rw [Fin.sum_univ_four]
    exact e.symm
  intro finite
  obtain ⟨v,h,_⟩ := unbounded 0
  obtain ⟨t,_,ht⟩ := Set.exists_max_image S (fun v => v 0) finite ⟨v,h⟩
  obtain ⟨s,hs,lt⟩ := unbounded (t 0)
  exact lt.not_ge (ht s hs)

set_option Elab.async false

/-- An unequal pair with negative sum and a pair with positive sum. -/
def Seed (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d

private theorem pairSign (x y : ℤ) (h : x^3+y^3<0) : x+y<0 := by
  by_contra! le
  have q : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have z := mul_nonneg le q
  linarith

private theorem seedOfCubes {n a b c d : ℤ} (hn : 0≤n) (h : n=a^3+b^3+c^3+d^3)
    (ab : a^3+b^3<0) (ne : a≠b) : Seed n := by
  refine ⟨a,b,c,d,h,pairSign _ _ ab,ne,?_⟩
  have := pairSign (-c) (-d) (by linarith)
  omega

private def collect {α : Type} (f : α → ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun i acc => let v := f i; if v=0 then acc else v ||| acc) 0

private theorem hasTerm {α : Type} (f : α → ℕ) (xs : List α) (i : ℕ)
    (h : (collect f xs).testBit i=true) : ∃ x ∈ xs, (f x).testBit i=true := by
  induction xs with
  | nil => simp [collect] at h
  | cons a as ih =>
    simp only [collect,List.foldr_cons] at h
    have step : (f a).testBit i=true ∨ (collect f as).testBit i=true := by
      split at h
      · exact .inr h
      · rwa [Nat.testBit_or,Bool.or_eq_true] at h
    rcases step with yes|tail
    · exact ⟨a,List.mem_cons_self ..,yes⟩
    obtain ⟨x,hx,tx⟩ := ih tail
    exact ⟨x,List.mem_cons_of_mem a hx,tx⟩

private theorem moved (m s i : ℕ) (hit : (m <<< s).testBit i=true) :
    ∃ j : ℕ, m.testBit j=true ∧ s+j=i := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨i-s,hit.2,by omega⟩

private theorem unitBit {i : ℕ} (h : (1:ℕ).testBit i=true) : i=0 := by
  rw [← Nat.pow_zero 2,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm

private def shift (m : ℕ) (e : ℤ) : ℕ :=
  if 0 ≤ e then m <<< e.toNat else m >>> (-e).toNat

private theorem shifted {m i : ℕ} {e : ℤ} (hit : (shift m e).testBit i=true) :
    ∃ j, m.testBit j=true ∧ (i:ℤ)=j+e := by
  unfold shift at hit
  split at hit
  · obtain ⟨j,hj,eq⟩ := moved _ _ _ hit
    exact ⟨j,hj,by omega⟩
  · rw [Nat.testBit_shiftRight] at hit
    exact ⟨_,hit,by omega⟩

-- At the second step, delete the bit that could give two equal bases.
private def dropAt (m : ℕ) (k : ℤ) : ℕ :=
  if 0≤k then m ^^^ (m &&& (1 <<< k.toNat)) else m

private theorem dropped {m i : ℕ} {k : ℤ} (hit : (dropAt m k).testBit i=true) :
    m.testBit i=true ∧ (i:ℤ)≠k := by
  unfold dropAt at hit
  split at hit
  · rw [Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow] at hit
    by_cases h : k.toNat=i
    · simp [h] at hit
    · exact ⟨by simpa [h] using hit,by omega⟩
  · exact ⟨hit,by omega⟩

private def step (m : ℕ) (M s r lo hi delta : ℤ) (ban : Bool) (prev : ℤ) (i : ℕ) : ℕ :=
  let x := 3*((i:ℤ)-500)-s
  let e := (x^3+s)/M
  if lo≤x ∧ x≤hi ∧ x^3+s=M*e+9*r then
    shift (if ban then dropAt m (prev-e) else m) (delta-e)
  else 0

private def stage (m : ℕ) (M s r lo hi delta : ℤ) (width : ℕ) (ban : Bool) (prev : ℤ) : ℕ :=
  collect (step m M s r lo hi delta ban prev) (List.range 1001) &&& ((1 <<< width)-1)

private theorem peel {m i width : ℕ} {M s r lo hi delta prev : ℤ} {ban : Bool}
    (hit : (stage m M s r lo hi delta width ban prev).testBit i=true) :
    ∃ (x : ℤ) (j : ℕ), m.testBit j=true ∧
      x^3+s=M*((x^3+s)/M)+9*r ∧ (i:ℤ)=j+delta-(x^3+s)/M ∧
      (ban=true → (j:ℤ)≠prev-(x^3+s)/M) := by
  rw [stage,Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨a,_,ha⟩ := hasTerm _ _ _ hit.1
  unfold step at ha
  dsimp only at ha
  split at ha
  · rename_i yes
    obtain ⟨j,hj,ej⟩ := shifted ha
    refine ⟨3*((a:ℤ)-500)-s,j,?_,yes.2.2,by omega,?_⟩
    · split at hj
      · exact (dropped hj).1
      · exact hj
    · intro hban
      rw [if_pos hban] at hj
      exact (dropped hj).2
  · simp at ha

private def dense (M s a b c d carry h₁ h₂ h₃ h₄ k₁ k₂ k₃ : ℤ)
    (w₁ w₂ w₃ W : ℕ) : ℕ :=
  let one := stage 1 M s a (-h₁) h₁ (k₁-carry) w₁ false 0
  let two := stage one M s b (-h₂) h₂ (k₂-k₁) w₂ true (k₁-carry)
  let three := stage two M s c (-h₃) h₃ (k₃-k₂) w₃ false 0
  stage three M s d 1 h₄ ((W:ℤ)-k₃) (W+1) false 0

private def Safe (M s r : ℤ) (W f : ℕ) : Prop :=
  ∀ i : ℕ, f.testBit i=true → 0≤M*((W:ℤ)-i)+9*r-4*s → Seed (M*((W:ℤ)-i)+9*r-4*s)

private theorem denseSafe (M s r a b c d carry h₁ h₂ h₃ h₄ k₁ k₂ k₃ : ℤ)
    (w₁ w₂ w₃ W : ℕ) (pos : 0<M) (cut : M*(k₂-carry)+9*(a+b)-2*s < 0)
    (res : 9*(a+b+c+d)=M*carry+9*r) :
    Safe M s r W (dense M s a b c d carry h₁ h₂ h₃ h₄ k₁ k₂ k₃ w₁ w₂ w₃ W) := by
  intro i hit hn
  unfold dense at hit
  dsimp only at hit
  obtain ⟨t,j,hj,et,ft,_⟩ := peel hit
  obtain ⟨z,k,hk,ez,fz,_⟩ := peel hj
  obtain ⟨y,l,hl,ey,fy,ny⟩ := peel hk
  obtain ⟨x,p,hp,ex,fx,_⟩ := peel hl
  have zero := unitBit hp
  have eq : (W:ℤ)-i=carry+((x^3+s)/M+(y^3+s)/M+(z^3+s)/M+(t^3+s)/M) := by omega
  apply seedOfCubes (a:=x) (b:=y) (c:=z) (d:=t) hn
  · rw [eq]
    linear_combination -ex-ey-ez-et-res
  · have u : (x^3+s)/M+(y^3+s)/M≤k₂-carry := by omega
    have v := mul_le_mul_of_nonneg_left u pos.le
    linarith only [ex,ey,v,cut]
  · intro he
    subst x
    exact ny rfl (by omega)


private def extraBase (w k : ℕ) : ℤ := (((w >>> (12*k)) % 4096:ℕ):ℤ)-2048

private def extra (M s r : ℤ) (W w : ℕ) : ℕ :=
  let a := extraBase w 0
  let b := extraBase w 1
  let c := extraBase w 2
  let d := extraBase w 3
  let n := a^3+b^3+c^3+d^3
  let i := ((W:ℤ) - (n+4*s-9*r)/M).toNat
  if M*((W:ℤ)-i)+9*r-4*s=n ∧ a+b<0 ∧ a≠b ∧ 0<c+d then 1 <<< i else 0

private theorem extraSafe (M s r : ℤ) (W w : ℕ) : Safe M s r W (extra M s r W w) := by
  intro i hit _
  unfold extra at hit
  dsimp only at hit
  split at hit
  · rename_i good
    obtain ⟨j,hj,eq⟩ := moved _ _ _ hit
    rw [unitBit hj,Nat.add_zero] at eq
    rw [← eq]
    exact ⟨extraBase w 0,extraBase w 1,extraBase w 2,extraBase w 3,good⟩
  · simp at hit

private theorem combine (M s r : ℤ) (W f g : ℕ) (hf : Safe M s r W f) (hg : Safe M s r W g) :
    Safe M s r W (f ||| g) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (hf i) (hg i)

private theorem verified (M s r : ℤ) (W f : ℕ) (hf : Safe M s r W f) (rows : List ℕ)
    (all : f ||| collect (extra M s r W) rows = (1 <<< (W+1))-1) :
    ∀ i : ℕ, i≤W → 0≤M*((W:ℤ)-i)+9*r-4*s → Seed (M*((W:ℤ)-i)+9*r-4*s) := by
  intro i hi hn
  have hit : (f ||| collect (extra M s r W) rows).testBit i=true := by
    rw [all,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · exact hf i h hn
  obtain ⟨w,_,hw⟩ := hasTerm _ _ _ h
  exact extraSafe _ _ _ _ _ i hw hn

-- 107 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five0 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*0-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*0-4*1) := by
  let rows : List ℕ := [
    169788218340991,174117496505899,196173529056841,193499204211847,193493972842069,171852218217670,
    189989279848231,188958839723698,166901598279481,61355128296889,173292408780454,198447312643003,
    193288013956687,193493470815787,68363353941658,85059620525776,63210200483416,174117142255252,
    95367188424229,66095714797132,62179912115623,61767090464689,195760960489003,113507017815823,
    209784466527121,69187890500968,189993509450782,197825819481052,180301542975007,171848746624933,
    165458137462639,64446598485562,71456438146231,193493470385665,63415955412796,187721183983534,
    161543643772144,194936225023531,109177690535692,193493116429909,191844000093817,191432388392443,
    162985192576450,172673229706993,101137864644469,60736448435896,193080501179623,70630291687069,
    197823851287897,57850585179772,177414269683453,207103395349645,170824446714745,188545414706908,
    203397022716820,75989706216991,165870101571229,155974496651068,210819785663113,68569109374573,
    176176967235340,199479812592448,58881575941582,164014223574874,162571215349480,182773231523590,
    171847991318221,165869648672461,72691573765639,54346243143604,65684805416098,150201608062936,
    70011565807213,184835971290562,154324525094902,179888219309542,54964517512852,174527346513556,
    184833556821946,191843949933952,170404177614589,64445892306577,177619774072321,68362248808003,
    164426992190893,61353968518837,105260327056915,185658392839711,187512509744881,173083181299516,
    177618565854868,182771822618218,171027537236992,167518312601068,61972493526517,51460024665955,
    181741181425105,161538007451347,180503725364821,112472350472056,64032719746657,175966581438100,
    180296613029314,155351845111465,118449182480119,162977442129721,102575687480890]
  exact verified 63 1 0 15873016 _
    (combine 63 1 0 15873016 _ _
      (denseSafe 63 1 0 1 1 4 1 1 800 1100 1290 1450 8126985 0 15873016 16132673 28561704 46873017 15873016
       (by decide) (by decide) (by decide))
      (denseSafe 63 1 0 0 0 0 0 0 635 955 985 1370 4064252 0 15077176 8109334 17611278 43577177 15873016
       (by decide) (by decide) (by decide))) rows (by decide +kernel)

-- 23 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five1 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*1-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*1-4*1) := by
  let rows : List ℕ := [
    61767291938761,173911135237774,172261566654361,185248440461134,154120078419811,174323150993083,
    195555001849486,190813611763498,64240790877844,165252280690564,100313733785452,195967672640998,
    192669238089265,191226128242306,130411556440027,195555006051574,155562683598775,64446698165890,
    184423152600763,185041376245522,81554726266729,185041023985495,54552149620723]
  exact verified 63 1 1 15873016 _
    (denseSafe 63 1 1 0 0 1 0 0 650 990 1010 1390 4359127 0 15873016 8638273 19587563 44373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 3 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five2 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*2-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*2-4*1) := by
  let rows : List ℕ := [
    196585894700617,58056943695844,186690442680112]
  exact verified 63 1 2 15873016 _
    (denseSafe 63 1 2 0 1 0 1 0 630 960 990 1400 3950130 (-1) 15215638 7825379 17831088 43715639 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 16 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five3 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*3-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*3-4*1) := by
  let rows : List ℕ := [
    64859165234935,169169341503292,192050361411271,192874792134409,109796920026685,99489201403540,
    82379561547643,194317749241489,163190293907353,62179156244215,187721032324870,187721132889745,
    184835269473862,196173526783456,196173628061002,185658391390063]
  exact verified 63 1 3 15873016 _
    (denseSafe 63 1 3 1 1 0 1 0 650 990 1010 1390 4180551 (-1) 15873016 8519591 19508430 44373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 85 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five4 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*4-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*4-4*1) := by
  let rows : List ℕ := [
    195968375993794,178033600145317,195967068636826,173910834169537,207515362075690,195967419545173,
    175766010361372,118042503526273,60530542266061,182568533055199,70218578892349,197828586861469,
    66301972367032,191226128008921,192670496613763,98664667449055,195556512400729,188752228222765,
    206899705295734,88769767663384,190202283516814,59705758078885,181537387083517,187309473007063,
    172879339107904,59087484655204,70836349355707,193493270877400,194523960620482,62179104573175,
    188957382661441,72279006218143,175146676692712,189784428025180,191224619374354,57025950979843,
    202775131521889,59087484052987,167931132790630,69394198635853,175146375206596,178238752519771,
    165251072890792,149171118515881,188752934438191,159890953324411,187309018719706,61149117850960,
    191639755396336,179476760421721,185453592503779,165044360578981,182566317774769,172877928777580,
    188132342711893,185246678496838,167105944770244,60118626596173,186894688003900,63621860673055,
    175145622296077,156591864657751,159893922288817,185864951944753,54139833018088,54346040956537,
    61766890132870,61148161844737,62590817318512,146283491035045,72074407810192,59086727751268,
    165043857778261,52696725542464,69186277013128,182976873113395,185247532426690,188751021036892,
    64858358355367,70423427692024,147931449853819,150611408513008,120306721973935,181533159949858,
    172873800771136]
  exact verified 63 1 4 15873016 _
    (combine 63 1 4 15873016 _ _
      (denseSafe 63 1 4 0 0 4 0 0 800 1100 1290 1450 8035898 0 15873016 16132445 28993892 46873017 15873016
       (by decide) (by decide) (by decide))
      (denseSafe 63 1 4 1 1 1 1 0 635 955 985 1370 4006920 (-1) 14802774 7938241 17756461 43302775 15873016
       (by decide) (by decide) (by decide))) rows (by decide +kernel)

-- 200 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five5 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*5-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*5-4*1) := by
  let rows : List ℕ := [
    192050613745207,129175059175339,196173428995672,128968900597654,81349323142987,197410780657132,
    193493720372905,87739630007956,58881577379659,117630538286794,193699476297622,124639573624774,
    162985140831934,180919666890478,77432815646557,160717097031508,194524060718806,181331934992020,
    194318152275646,159273988106092,190813811922769,117424180238077,180094983083836,122371830351733,
    60736651028263,85884203939629,194317953922552,148141483722667,194317700814673,166901548205992,
    118660978989028,191225978648347,63210249291391,95572544079679,194111995000444,189164695672681,
    113713479120580,97221811680928,61561083336511,196379888567794,191844402845398,89800661239633,
    193905334974004,123814838441788,188134758188611,194523658065715,194730269148784,163810228753858,
    98458559903443,194523659613658,191638496749165,177827544172039,110414893143826,193493015840635,
    69805960583035,188340011779984,191638397118001,117423927609307,191226131277247,172879791220465,
    79906213418812,193493771540014,166901346805630,149172024239995,192875395622455,115156185098086,
    198853989152209,191019468068635,189576560088955,99901266704209,193080799508164,191019366717313,
    188545919571712,187927543592812,191019617576659,193287612507661,191225424177019,92686324889458,
    146904130021285,191637891479251,166694988326644,187721335691047,187102960006975,185247735977869,
    72897683265325,170818255296211,195554650596880,86914493597449,189576610125481,185041628739283,
    192463080900055,189370098894718,181743344789353,188133501703894,186484435637998,86296018700008,
    78669061928878,189576056895265,186896350828126,189576056121082,188339911263808,190812705326851,
    186278325880489,188545214265232,188339155957534,71248415049559,191224619669350,185247282390784,
    191019214444180,108764921010022,187720579966801,194317953922396,190400086550293,180712099284886,
    193905131128321,190606043334556,182773532567284,187926486824914,187308162307945,187926587377417,
    188132595906316,192256165369348,186071715313300,189782718776812,192255562176070,179887414949683,
    191018865292741,186483529287433,189575200593745,183185447806687,164220331710184,182154605029159,
    163395496159165,99282085824163,147933815244709,186690241058326,187307709753082,189576862373260,
    181330675324441,186895695226480,158447694300949,184422044640937,183597160785685,183803720394385,
    186070608693079,184834161084097,180711445317364,176794737121105,187925631481672,188133348472333,
    181948998993436,177413011294096,188337696167800,186482673907501,185658642876052,106496524531495,
    128142303844177,180092516882383,170816344880851,182360210732629,184627096303516,164219374339978,
    187100343326650,185658943919704,182979136845334,177825226679938,187719170127508,149788385404882,
    152880661219153,182360712095212,155560619607856,169372530046816,187306350134932,166692571031470,
    127522972890979,188543755838920,113710610155387,182978435052931,155972483680177,168547896153805,
    153910899795799,184832197301977,161950726522768,174937902479125,166485959874547,132676228732849,
    179884395530050,172257640466152,117214246664029,180090100201255,180914282522377,155558858160016,
    123810661762945,180089245632415,174730132477822,161743158486973,116595468523198,133087236958117,
    161330186872657,166895407658944]
  exact verified 63 1 5 15873016 _
    (denseSafe 63 1 5 0 1 4 0 0 815 1100 1290 1450 8592752 (-1) 15873016 17153914 29117177 48373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 245 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem five6 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*6-4*1 →
    Seed (63*((15873016:ℤ)-i)+9*6-4*1) := by
  let rows : List ℕ := [
    193699929061021,192256720271269,115156637923057,192875396998813,162572473296805,179889075635920,
    193905988241020,166077115959079,59912168965924,194730016790431,196173629462062,86914895464267,
    195554800903885,173704575063886,127113474062140,91862145271585,59499901663198,185660706805522,
    101344576636810,188958688212823,119279554438972,185866864842511,104024435148718,174116791273426,
    107116610680678,193493419550419,116393337276262,194111692961533,194936175564514,187309572024205,
    152264752535251,170612752676413,154120128653011,182156216514232,195760960968283,186897255249838,
    152883077482279,83822821185277,192669290915182,194729816925910,190607604991594,194111694534187,
    194111592666835,66714087581641,150202917238609,189370653181819,194318253233719,109796368148305,
    179064090257149,192462426920575,158036786198458,183598972577584,160923255707263,171436630673251,
    191431884953320,198235565471107,194936325920341,189370602063649,193080648832837,112063909136281,
    193493419820623,123814587275119,189782718248785,148965916104424,194523657291427,121546894923568,
    121134527535028,192874641249985,159685852313530,188133702207250,188752278812323,172055056467655,
    63416056469209,193287362434561,115362192201553,189164395206244,70218026117065,103818024236755,
    190194733463377,190813309613752,158242792871686,156387266889652,116392883382133,195143140652434,
    190813107316507,164015178671803,102168656746435,189370251806323,179063587223485,190401244264045,
    79699803957220,188751825827596,192461973309139,171024061896460,188133551249095,59911815784375,
    181124869351372,192669287413228,190813257561790,196379638433155,102374815151821,157830174537592,
    67744426477387,192874290009727,174322244802310,192462427805032,190812906469069,185866060248745,
    191430928258966,190606799611477,195760911447448,186484334999203,189988473042619,191430878160805,
    192256065873487,187514976167575,190194431239888,179475601528624,188133097674544,78050587645723,
    185247584454292,169580601239482,157005339219814,185865758750398,193493569119682,108352755267292,
    189369645664057,183392109811378,118660122736453,86501874009883,151439313741460,67950384478003,
    124432358082469,194317648258624,79699501955002,191430828504766,160509781821283,128349216769924,
    178650766223122,152881969559476,183185600091658,193492667032774,185040671700931,186689687951185,
    108558561265528,190605942843175,187515276756481,190193627113129,173290899642214,187721334756865,
    117010654140211,186277571446483,186071666087527,180712048387834,190812301702819,194730318509443,
    105466486617763,186071564478082,188957380535899,195349044008395,187102207292929,192256216266187,
    106290768238498,69186881558518,188751320999527,187101652207399,181948999337572,190399834388116,
    179268739401490,188750516516662,184010633455141,188957733029362,192050408633851,190811950462606,
    116804193929041,188132293523134,188544409818772,189370000971085,187926387525181,93922168469296,
    189368740652755,188132092651177,189781056272092,176794737600358,189368388159418,179062429079248,
    188544560359012,197822947628293,183597109212976,177825478018843,186688932534034,174733304747725,
    185040066995923,187926386087476,110619391010701,186894839220064,192873986667970,170404127848351,
    188131437651748,184009224292093,171640927557394,166280959907641,171846884624323,178855616165719,
    169785550898983,187512661083931,165456225462064,184009125127807,173702008235899,169372933080913,
    168961018750585,184832751884080,174938556679984,168548047898491,177413261096524,174527144375830,
    129790715647864,151643408291749,182152842463099,176793428473801,158652644169529,164631087761107,
    185039111591497,153910799464276,177411300128614,135562547959738,114328935089809,182771719890475,
    174525333518140,181533611902753,155971879884730,169371725072134,114328531896076,169577531512708,
    120100363065232,164011303823089,172050777847558,150404796815227,178440179369893,109998549604186,
    166072182781777,169987733768005,107317684987726,158649070954279,164830703261530]
  exact verified 63 1 6 15873016 _
    (denseSafe 63 1 6 1 0 4 1 0 815 1100 1290 1450 8404367 (-1) 15873016 16871221 29364198 48373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 120 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four0 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*0-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*0-4*(-1)) := by
  let rows : List ℕ := [
    154463759206260,64584422057628,209514452128413,196929576715794,168069863769957,185385812793225,
    177552849827472,192601812383058,82311428667003,177758754977568,155084500194537,57988307978121,
    208482548933532,164774147728575,71798557570968,124776894605133,117561701316270,58606632494940,
    192189343667601,114263166297831,210127488406650,166008077760456,59224956458892,180644822681193,
    196931035399506,156735277167675,173429681309307,178995354711777,191984040088878,180644470728417,
    185802759611430,150136546616553,194867793839490,170956232455695,64378061354646,176109387167394,
    179613828515493,173223170815662,191981474465340,155081681082219,194868344391105,179201160550197,
    155082234828324,57988107142947,71798355580659,196311154275666,186210044020326,182086925059947,
    67470388938126,189095608211064,170336902289091,180438361486938,113232073913967,61698304698012,
    107459586467727,193630842570183,62729197143549,62110470010563,193633155269886,110345804539545,
    168069209802384,187248134419287,194867995104573,62317633009011,161884456773324,64379066217807,
    59430712407957,71594259113139,195074304185661,166007273793165,82929199351359,182498838750885,
    186415999944186,150133173794571,68912842212783,170955527308773,73240712713563,182086221706878,
    118384926009081,161677693220640,185185792009149,164563760420640,172397479442127,63758982145824,
    72830605014318,173639209624638,186208333567629,186414591506061,163120450574118,72622134499077,
    178993592735460,153227211867432,177550382630826,167449425889038,174870625740597,147246251300829,
    55101788972817,197754913113426,176313733523088,150338275518408,111787503613629,168892081018614,
    187649980946229,171984458368635,153636658866042,85401339336402,133020614457036,58605574141599,
    186415545386439,171983704020495,88082806838550,183320653899387,55719608035059,62727486543441,
    61284728735280,174662754215502,115495889880891,66437229369126,176309857556028,160228847494914]
  exact verified 63 (-1) 0 15873016 _
    (combine 63 (-1) 0 15873016 _ _
      (denseSafe 63 (-1) 0 6 6 3 6 3 800 1100 1290 1450 8005690 1 15873016 16132673 29253969 46873017 15873016
       (by decide) (by decide) (by decide))
      (denseSafe 63 (-1) 0 0 0 0 0 0 635 955 985 1370 4045081 (-1) 15031208 8109334 17673379 43531209 15873016
       (by decide) (by decide) (by decide))) rows (by decide +kernel)

-- 31 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four6 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*6-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*6-4*(-1)) := by
  let rows : List ℕ := [
    177140381591343,87670843283121,188477685536742,194249014765395,182912062416831,167245178660655,
    191569659594420,61492346931033,190126602696204,70767866083161,60255547332507,194661786563931,
    155287939721121,188065018344999,150546295936905,189920089364271,104779880425227,64996736804382,
    180850176812859,171161384277861,192805251442521,150546145089198,185178496268085,198166777185705,
    70561102899057,180848967808797,188889598404045,187238973310581,186621201950187,176520094705185,
    179816515733307]
  exact verified 63 (-1) 6 15873016 _
    (denseSafe 63 (-1) 6 0 0 6 0 0 650 990 1010 1390 4279145 (-1) 15873016 8638273 19574766 44373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 3 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four5 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*5-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*5-4*(-1)) := by
  let rows : List ℕ := [
    113644591855437,195898384086522,67675942246311]
  exact verified 63 (-1) 5 15873016 _
    (denseSafe 63 (-1) 5 0 6 0 6 1 630 960 990 1400 3875249 0 15308417 7825379 17818747 43808418 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 26 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four4 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*4-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*4-4*(-1)) := by
  let rows : List ℕ := [
    191982076172043,194867590891275,198991462602141,59843431479099,63759787624164,69325058877357,
    66439344170742,194042453976852,190538665342677,87258124310391,119622632585019,64171701868377,
    196516959315378,125600874309492,88288614876888,191156787635865,184766581176036,147041149638501,
    71385838389039,193424583476625,185384755779180,190537759950402,188269664761614,170335844992836,
    188887686428406,160437723404139]
  exact verified 63 (-1) 4 15873016 _
    (denseSafe 63 (-1) 4 6 6 0 6 2 650 990 1010 1390 4339040 0 15873016 8519591 19535499 44373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 95 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four3 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*3-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*3-4*(-1)) := by
  let rows : List ℕ := [
    74684929905747,67470490584438,165596515173966,177140381837046,198166627087866,64172004767484,
    193837401196131,162709844645652,164977737512628,88907441346375,69325058385771,195281468265852,
    180027303556539,100658119435743,182293486303134,198166780847478,200024670217383,66645553989189,
    191363198351124,198168389039358,169924836140910,183535067284527,171162341389839,151989405034449,
    194454871881351,164979702203625,181469205296739,105810671531931,187034880603579,66439896700317,
    72416730675084,111583106520756,60667662915447,63141111424923,194455879693629,98596182210081,
    202498775237697,94678820513607,62728895768229,180025492416288,135290270578608,184149615797685,
    57988005840663,176934927791484,72210421520193,195280511276433,179406915786612,64996083586875,
    89937880659591,191569209128232,186621506569785,192393637959225,185798631323055,188476929799821,
    118797595326297,178376276682255,175697273943441,184147855455990,191574589957164,191568300418719,
    163945537574709,189719369614281,110757416990553,175696566658617,61492045395501,68087605225260,
    114467916203847,184354012276359,172191169415025,195692476085580,180024787871352,185795864446941,
    92616736212312,61697699796735,54895980676731,190949320595085,187032059979666,55926220494645,
    189507370059174,180023981704866,186621052245477,111993310435260,62934097098726,192608401711911,
    69324959098185,168273455175498,167861137995540,160446279119796,164974768780962,182908237321884,
    177136455747213,70765953726306,184144686601617,166417174009296,176516268824079]
  exact verified 63 (-1) 3 15873016 _
    (combine 63 (-1) 3 15873016 _ _
      (denseSafe 63 (-1) 3 0 0 3 0 0 800 1100 1290 1450 8096546 (-1) 15873016 16132445 28990496 46873017 15873016
       (by decide) (by decide) (by decide))
      (denseSafe 63 (-1) 3 6 6 6 6 3 635 955 985 1370 3931322 1 15169391 7938241 17745384 43669392 15873016
       (by decide) (by decide) (by decide))) rows (by decide +kernel)

-- 225 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four2 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*2-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*2-4*(-1)) := by
  let rows : List ℕ := [
    173017465186089,154257600739248,74066450708004,107254233896691,173429731039149,178789448505066,
    195280158709371,195692374783608,193630790850378,96946915923783,87670693099380,193424632493919,
    114881643394824,194455475173035,114881693075184,62729146972017,195898333263459,180026498188962,
    182293738723146,194455222654758,176522057455266,110758574372721,195280409359950,192600350836407,
    191775666931497,88907441751927,198991511999982,172811154913158,192188033631948,191981673985944,
    80456003618598,185797978523445,93442424096733,196311304988067,194867841246828,150958915008351,
    192393990502137,195692879427030,190332808681221,190951133124363,105604865423088,70355649554406,
    166420444829619,171780312233922,80456003765967,190126449280905,192806360618406,194248813229856,
    192393789347631,191775667877511,189920443897428,79837527996183,175078595397507,195898382599737,
    70149491210076,193630439376609,94266856208277,123952110737277,193631346292131,189714335516277,
    196104591693342,79219052545947,90350199117720,151989506041713,170337202878249,193424129619795,
    191156889995082,148072546322187,166832560215987,193217971029873,193219030132008,190332306003804,
    197341892789712,194042554492620,195280308155979,187652649260979,154050939434895,194248862848653,
    187858908415728,70561657788117,191569609705017,63553377523671,157967848085361,194455023601125,
    194455876707798,179407217874801,189095757264564,151164670601013,94885030074237,57369782945493,
    176933517879177,163327766534046,189919888959261,193424480478807,170749117810611,108078112446339,
    193011914847696,189302016824919,77363677349736,194042603533938,193630237300359,191568754005759,
    77569785939771,185797524285150,191362695808728,101481395025861,191156687414967,153019844777922,
    189507621668535,185797272970989,184560423261936,194454970037859,190744421389953,69737224066617,
    186003180062526,194042956592631,191980667070255,188476881102498,192393136584303,165595106367318,
    189507169138464,189507068008290,190538215490913,194248661571099,195280161289482,190950379722330,
    165182689261470,185178395383689,193218676741521,171367342118559,189920038749756,185797122086541,
    190743619032441,186209086342938,179818830006189,169718074664610,179200405366749,194043660805494,
    181880112748434,75714359207700,190331550389943,187239829366401,190125291296469,181467745556355,
    186621755057784,185178043246515,65408198506221,196517362533672,170954621720283,187239881086437,
    195280509654381,62522283382710,184766480365113,185589857060724,188269615056597,132403196622726,
    185177740629762,188475571386108,181467242682165,183734885635662,185383848986325,185796216399522,
    189093895423707,188888142779739,181467090950025,182498083419861,184559316616863,184765022136180,
    177962699823069,175901467203333,172809393649344,175695108097953,113230613239614,195280156644777,
    181054974371541,176107324356447,171778349188938,186001468884840,180642607744671,176519691732705,
    184764669654939,189507873400182,178581627065913,164769163740975,171778551228012,186001066624983,
    181672596211419,191363197711719,95295887009646,172602530293704,182496926652234,170334738347700,
    170334636234654,185588296681353,160027168151421,147039388153662,131783563827144,181053466621680,
    180435090655059,178373858465526,184557253007313,181259674375884,164768258803488,151986687715167,
    147038884861722,162294205958001,146420157765594,126422690121546,152604507932613,162499810850808,
    175280676620145,103540110043005,169921313699496,158170634897175,178784767145697,113847376738005,
    170128124806671,109517849593731,117351366293382,169302334318317,159406931326833,173425604445750,
    127451870861256,102714770917077,109516791584454]
  exact verified 63 (-1) 2 15873016 _
    (denseSafe 63 (-1) 2 0 6 3 0 1 815 1100 1290 1450 8561162 0 15873016 17153914 29719737 48373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

-- 224 witnesses complete this residue class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem four1 : ∀ i : ℕ, i≤15873016 → 0≤63*((15873016:ℤ)-i)+9*1-4*(-1) →
    Seed (63*((15873016:ℤ)-i)+9*1-4*(-1)) := by
  let rows : List ℕ := [
    186828821387082,194043157796637,193424935147191,194249468880453,193837252056723,153432967288782,
    189096160950165,151989857687433,191363602994835,63347570861904,173017966278267,180438563588001,
    189714585184053,77776447735491,191775717668664,195073496962929,195074200991310,93648632895360,
    154257500112846,62523038553915,119623185729273,195486219326781,191982028887474,194455627482624,
    161885211183039,170131347076860,193631093970504,194661230028609,194248966927677,98389823792940,
    95503807600527,195486016439889,157143568111377,181675161946041,195899087857107,188271375939486,
    126838378981221,193630488504138,80662061434668,90556708222650,156937358145438,194662135211556,
    82104918333366,197135684310507,190538717419191,190126398863199,120447517878051,180025944872802,
    164565068846841,177552244729725,196723418727888,151577189353320,191156991592077,74271954888561,
    189920141096760,190744623257412,177552195196725,95503606126389,190126149944811,191981171185467,
    191568904398699,192394094654739,118179623401275,193423877543805,193630035273546,189713882470062,
    194042754135714,186415849305909,102306229606137,79425059501898,192187328583438,104161404213165,
    192187228006194,191569508894271,191774861932449,188271124711095,58606431205278,194248812836451,
    195692223665649,189714184287819,178376425478025,192186976802739,188889500161638,114674779707348,
    182705349429003,189919888099011,117148681078521,198372835579281,194249214531090,75714611689227,
    187446338828022,80661608093610,188683290441327,184148056475427,191156185831143,186415397058348,
    184766430918402,113850095028003,190743867864927,186621606704784,185178546821043,194867890460187,
    195073648915920,191774458345230,183941999531682,157761237444495,82310623090467,180437457004341,
    191362295489937,73653177755538,169305706846053,186209036859210,192188184073659,194249115600321,
    174047099561655,189094601492214,184560321984168,182704998667917,191156334724749,187858103121570,
    187651896006180,164564012570532,187033269143247,195692274156936,185178244376313,190743314941728,
    181261586954112,193423827334671,193011659798076,179200203646899,122920411363116,122507994564543,
    186209086281378,180437003134848,191980920387072,193217616840270,180437003417397,191981170091514,
    191568352065051,173222062315326,169923678599103,189300155561865,180230744299296,194042554172859,
    188683037173326,179200054236834,184765677467277,112818649044897,189918379194213,190744575591639,
    175695561795363,186414794712543,194043106862463,191568553293285,189093796087563,175901668763394,
    80661054629667,188889348478395,187857148319310,188888545580319,103954139076396,197342197077231,
    179199853033041,177963000891084,175076934723297,179611766208363,195280259765550,177550382925726,
    177550484928135,175901316220770,181879206176577,188474967750501,181879005403080,174252199724754,
    174664516929201,187856493528759,170747405797179,182909344409445,165181430036289,188681528317509,
    177137713203018,177962296456992,166006013597457,184558209886032,176519137691493,174870072325887,
    186003383784750,182084610332532,177756239169165,163325803009833,158584310392590,156110358873987,
    125599062407073,195692976403836,179198592935835,155285624661966,176106972243597,170335038064311,
    182496575719122,152399306024937,182496473274165,159408541607853,145802336847585,180228832139115,
    170334283925349,125804818343775,169715657824242,176725549045206,150749535389637,181877396301396,
    183526108460862,156934086649791,173838171416355,177754477598517,147863971677714,160025909626815,
    130133139052407,156521468192481,153428739344355,170950947657588,170745996424731,116732639368974,
    177134291412864,149303708383203]
  exact verified 63 (-1) 1 15873016 _
    (denseSafe 63 (-1) 1 6 0 3 6 2 815 1100 1290 1450 8466854 1 15873016 16871221 29358966 48373017 15873016
       (by decide) (by decide) (by decide)) rows (by decide +kernel)

private theorem residueFour (n : ℤ) (lo : 0≤n) (hi : n≤1000000000) (res : n%9=4) :
    Seed n := by
  let k := (n+4*(-1))/9
  let r := k%7
  let i := (15873016-k/7).toNat
  have lt : i≤15873016 := by unfold i k; omega
  have eq : 63*((15873016:ℤ)-i)+9*r-4*(-1)=n := by unfold i r k; omega
  rw [← eq]
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by unfold r; omega with
    h|h|h|h|h|h|h <;> rw [h] at eq ⊢
  · exact four0 i lt (by omega)
  · exact four1 i lt (by omega)
  · exact four2 i lt (by omega)
  · exact four3 i lt (by omega)
  · exact four4 i lt (by omega)
  · exact four5 i lt (by omega)
  · exact four6 i lt (by omega)


private theorem residueFive (n : ℤ) (lo : 0≤n) (hi : n≤1000000000) (res : n%9=5) :
    Seed n := by
  let k := (n+4*1)/9
  let r := k%7
  let i := (15873016-k/7).toNat
  have lt : i≤15873016 := by unfold i k; omega
  have eq : 63*((15873016:ℤ)-i)+9*r-4*1=n := by unfold i r k; omega
  rw [← eq]
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by unfold r; omega with
    h|h|h|h|h|h|h <;> rw [h] at eq ⊢
  · exact five0 i lt (by omega)
  · exact five1 i lt (by omega)
  · exact five2 i lt (by omega)
  · exact five3 i lt (by omega)
  · exact five4 i lt (by omega)
  · exact five5 i lt (by omega)
  · exact five6 i lt (by omega)

/-- Every nonnegative target in the two exceptional classes through 1000000000
has a negative pair of unequal bases and a positive pair. -/
theorem through (n : ℤ) (lo : 0≤n) (hi : n≤1000000000) (res : n%9=4 ∨ n%9=5) : Seed n :=
  res.elim (residueFour n lo hi) (residueFive n lo hi)

theorem startThrough (n : ℤ) (bound : n.natAbs≤1000000000) (res : n%9=4 ∨ n%9=5) :
    Start n := by
  have pos (t : ℤ) (ht : 0≤t) (lim : t≤1000000000) (hr : t%9=4 ∨ t%9=5) : Start t := by
    obtain ⟨a,b,c,d,e,h,ne,k⟩ := through t ht lim hr
    exact startOf (a:=c) (b:=d) (c:=a) (d:=b) (by rw [e]; ring) k h (.inr ne)
  rcases le_total 0 n with h|h
  · exact pos n h (by omega) res
  · simpa only [neg_neg] using flip (pos (-n) (by omega) (by omega) (by omega))

/-- Fix two pair sums and an initial representation. For every bound and
positive modulus there is a new representation respecting all four residues,
with distinct absolute values and two large entries of either sign. -/
theorem rich (n : ℤ) (bound : n.natAbs≤1000000000) (res : n%9=4 ∨ n%9=5) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ 0<a+b ∧ c+d<0 ∧
      ∀ B M : ℤ, 0<M → ∃ x y z w : ℤ, n=x^3+y^3+z^3+w^3 ∧
      x+y=a+b ∧ z+w=c+d ∧ x ≡ a [ZMOD M] ∧ y ≡ b [ZMOD M] ∧
      z ≡ c [ZMOD M] ∧ w ≡ d [ZMOD M] ∧
      B<x ∧ y< -B ∧ B<z ∧ w< -B ∧ [|x|,|y|,|z|,|w|].Nodup :=
  liftStart n res (startThrough n bound res)

/-- Infinitely many representations with distinct absolute values. -/
theorem infinite (n : ℤ) (bound : n.natAbs≤1000000000) (res : n%9=4 ∨ n%9=5) :
    {v : Fin 4 → ℤ | (∑ i, v i^3)=n ∧ [|v 0|,|v 1|,|v 2|,|v 3|].Nodup}.Infinite :=
  infiniteOfStart n res (startThrough n bound res)

#print axioms large
#print axioms rich
#print axioms infinite
end MixedPairs
