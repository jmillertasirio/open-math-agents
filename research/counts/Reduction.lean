import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1
import Mathlib

-- Reduction OeisA160324.conjecture3.R1.H2.R1.H1.R1
-- Credit: @jmillertasirio

/-!
# Prime-power multiplicities of the ordinary (4,5,6) sum

Two unconditional results narrow down the exact-value problem.

* Every count k from 1 through 3838 occurs at an input n below 16514042
  satisfying 4 n ≤ 9 k². This includes the composite counts too.
* For every positive k there is an input n < 7 k² with strictly more
  than k representations. For k ≥ 3780 we can require n ≡ 2 mod 35.

The proof of the first 100 counts by @dogaozden (commit c5489ed1a)
inspired the use of integer multiplication for polynomial coefficients.
Here the dimension is arbitrary. A two-coordinate injection proves
that the chosen base prevents carries. Balanced subdivision builds
three truncated series and reads the requested coefficients. All
numerical tests in the proof are evaluated by the Lean kernel.

For the second result, take m = floor(k/27). In a positive octant
ellipsoid we use 97707 disjoint boxes of side m. In each coordinate
round down to a multiple of 35 and insert a residue. A margin of m/4
in the grid test absorbs any increase when m ≥ 140. There are 1680
residue triples giving 2 modulo 35. Keeping the three discarded digits
makes this construction injective. There are only 140 m² possible
outputs in this progression, so one output occurs more than k times
even allowing 35³ preimages per triple.

The remaining tasks separate primes from higher powers. Only a strict
jump over the desired count at the first crossing needs a later return.
The lemma return_iff proves necessity as well as sufficiency. It imposes
no bound on the later return.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

namespace Counts

open OeisA160324 Finset

private def box (m : ℕ) := range m ×ˢ (range m ×ˢ range m)

private def value (t : ℕ × ℕ × ℕ) := t.1^2 + OeisA160324.pentagonal t.2.1 + hexagonal t.2.2

private def ways (m n : ℕ) := (box m).filter (fun t => value t=n)

theorem poly (d x : ℕ) : 2*polygonalNumber (d+2) x=d*(x*(x-1))+2*x := by
  have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one x)
  unfold polygonalNumber
  rw [Nat.add_sub_cancel,Nat.mul_add,mul_left_comm 2 d,h]

theorem ge_sq {d : ℕ} (hd : 2≤d) (x : ℕ) : x^2≤polygonalNumber (d+2) x := by
  have f := poly d x
  have q := Nat.mul_le_mul_right (x*(x-1)) hd
  cases x with
  | zero => simp
  | succ x =>
    simp only [Nat.add_sub_cancel] at f q
    nlinarith

theorem increase (d : ℕ) : StrictMono (polygonalNumber (d+2)) := by
  apply strictMono_nat_of_lt_succ
  intro x
  have l := poly d x
  have r := poly d (x+1)
  rw [Nat.add_sub_cancel] at r
  have g : x*(x-1)≤(x+1)*x := by
    rw [mul_comm (x+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have := Nat.mul_le_mul_left d g
  omega

theorem member {t : ℕ × ℕ × ℕ} {m n : ℕ} (eq : value t=n) (h : n < m^2) : t∈box m := by
  have bound (x : ℕ) (e : x^2≤n) : x < m := by
    by_contra! a
    exact not_le.mpr h ((Nat.pow_le_pow_left a 2).trans e)
  have f : t.2.1^2≤OeisA160324.pentagonal t.2.1 := ge_sq (d:=3) (by decide) _
  have g : t.2.2^2≤hexagonal t.2.2 := ge_sq (d:=4) (by decide) _
  unfold value at eq
  simp only [box,mem_product,mem_range]
  exact ⟨bound _ (by omega),bound _ (by omega),bound _ (by omega)⟩

theorem ways_eq {m n : ℕ} (h : n < m^2) : (ways m n).card=a n := by
  have k : n<(n.sqrt+2)^2 := by
    have := Nat.lt_succ_sqrt n
    nlinarith
  have e : ways m n=ways (n.sqrt+2) n := by
    ext t
    simp only [ways,mem_filter]
    exact ⟨fun x => ⟨member x.2 k,x.2⟩,fun x => ⟨member x.2 h,x.2⟩⟩
  rw [e,ways]
  have g := Finset.sum_boole (R:=ℕ) (fun t => value t=n) (box (n.sqrt+2))
  simp only [Nat.cast_id] at g
  rw [←g]
  simp only [box,sum_product,value,a]
  rfl

theorem coefficient (m n : ℕ) : (ways m n).card ≤ m*m := by
  have h : (ways m n).card ≤ (range m ×ˢ range m).card := by
    apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
    · intro x hx
      simp only [ways,box,mem_coe,mem_filter,mem_product] at hx
      exact mem_product.mpr ⟨hx.1.1,hx.1.2.1⟩
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hu).2
    simp only [value] at a b
    have f : z=w := (increase 4).injective (show hexagonal z=hexagonal w by omega)
    rw [f]
  simpa using h

theorem recurrence (B m n : ℕ) :
    (∑ x ∈ (box m).filter (fun t => value t < n+1), B^(value x)) =
    (∑ x ∈ (box m).filter (fun t => value t < n), B^(value x)) +
      B^n * (ways m n).card := by
  have r : B^n * (ways m n).card = ∑ x ∈ ways m n, B^n := by simp [mul_comm]
  rw [r,ways,sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases lt_trichotomy (value x) n with h|h|h
  · rw [if_pos (by omega),if_pos h,if_neg h.ne,add_zero]
  · simp [h]
  rw [if_neg (by omega),if_neg (by omega),if_neg h.ne',zero_add]

theorem no_carry {B m : ℕ} (h : m*m<B) (n : ℕ) :
    (∑ x ∈ (box m).filter (fun t => value t < n), B^(value x)) < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k : (ways m n).card+1≤B := (coefficient m n).trans_lt h
    rw [recurrence,pow_succ]
    have := Nat.mul_le_mul_left (B^n) k
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

theorem prefix_eq {B m : ℕ} (h : m*m<B) (n : ℕ) :
    (∑ x ∈ box m, B^(value x))%B^n =
    ∑ x ∈ (box m).filter (fun t => value t < n), B^(value x) := by
  have g : B^n ∣ ∑ x ∈ (box m).filter (fun t => ¬value t<n), B^(value x) := by
    apply dvd_sum
    intro t ht
    exact pow_dvd_pow B (not_lt.mp (mem_filter.mp ht).2)
  rw [←sum_filter_add_sum_filter_not (box m) (fun t => value t<n),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd g,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (no_carry h n)]

theorem unpack {B m : ℕ} (h : m*m<B) (n : ℕ) :
    (∑ x ∈ box m, B^(value x))/B^n%B = (ways m n).card := by
  have f := Nat.mod_pow_succ (x:=∑ x ∈ box m, B^(value x)) (b:=B) (k:=n)
  rw [prefix_eq h,prefix_eq h,recurrence] at f
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos (show 0<B by omega) n) (Nat.add_left_cancel f)).symm

end Counts

/- A balanced evaluator for a truncated generating function. -/
namespace Counts

open OeisA160324 Finset

private def trim (v n : ℕ) : ℕ := v - ((v >>> n) <<< n)

private def encode (w : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let b := a + 2^d
    encode w f a d + (encode w f b d <<< (w*(f b - f a)))

private def factor (w d r : ℕ) (f : ℕ → ℕ) :=
  encode w (fun i => min (f i) r) 0 d

private def series (w d r : ℕ) : ℕ :=
  let x := factor w d r (fun i => i^2)
  let y := factor w d r OeisA160324.pentagonal
  let z := factor w d r hexagonal
  trim (trim (x*y) (w*r)*z) (w*r)

private def digit (w v n : ℕ) : ℕ := (v >>> (w*n))%2^w

theorem trimmed (v n : ℕ) : trim v n=v%2^n := by
  rw [trim,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,mul_comm,Nat.mod_eq_sub_mul_div]

theorem digit_eq (w v n : ℕ) : digit w v n=v/(2^w)^n%2^w := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]

theorem encode_eq {f : ℕ → ℕ} (hf : Monotone f) (w a d : ℕ) :
    encode w f a d*(2^w)^(f a)=∑ i ∈ range (2^d), (2^w)^(f (a+i)) := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    rw [encode,Nat.shiftLeft_eq,add_mul,ih,pow_mul,mul_assoc,←pow_add,
      Nat.sub_add_cancel (hf (Nat.le_add_right a (2^d))),ih,pow_succ,mul_two,sum_range_add]
    simp only [Nat.add_assoc]

theorem truncated_term (B r j : ℕ) : B^(min j r) ≡ B^j [MOD B^r] := by
  rcases le_total j r with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact Eq.trans (Nat.mod_self _) (Nat.mod_eq_zero_of_dvd (pow_dvd_pow B h)).symm

theorem factor_eq {f : ℕ → ℕ} (hf : Monotone f) (hz : f 0=0) (w d r : ℕ) :
    factor w d r f ≡ ∑ i ∈ range (2^d), (2^w)^(f i) [MOD (2^w)^r] := by
  have g := encode_eq (fun _ _ h => min_le_min_right r (hf h)) w 0 d
  simp only [hz,zero_add,Nat.zero_min,pow_zero,mul_one] at g
  rw [factor,g]
  exact Nat.ModEq.sum (fun i _ => truncated_term _ _ _)

theorem mul_factors (w d r : ℕ) :
    series w d r ≡ ∑ x ∈ box (2^d), (2^w)^(value x) [MOD (2^w)^r] := by
  have f := factor_eq (f:=fun i => i^2) (by intro x y h;exact Nat.pow_le_pow_left h _) rfl w d r
  have g := factor_eq (f:=OeisA160324.pentagonal) (increase 3).monotone rfl w d r
  have h := factor_eq (f:=hexagonal) (increase 4).monotone rfl w d r
  have eq := (f.mul g).mul h
  have rem (x : ℕ) : trim x (w*r) ≡ x [MOD (2^w)^r] := by
    rw [trimmed,pow_mul]
    exact Nat.mod_mod _ _
  refine (rem _).trans (((rem _).mul_right _).trans (eq.trans ?_))
  have id (B m : ℕ) :
      (∑ x ∈ range m, B^(x^2)) * (∑ y ∈ range m, B^(OeisA160324.pentagonal y)) *
        (∑ z ∈ range m, B^(hexagonal z)) = ∑ t ∈ box m, B^(value t) := by
    rw [box,sum_product,mul_assoc,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_product,sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [value,←pow_add,Nat.add_assoc]
  rw [id]

theorem digit_congr {w x y r n : ℕ} (h : x ≡ y [MOD (2^w)^r]) (l : n<r) :
    digit w x n=digit w y n := by
  have f : x%(2^w)^n=y%(2^w)^n := h.of_dvd (pow_dvd_pow _ l.le)
  have g : x%(2^w)^(n+1)=y%(2^w)^(n+1) := h.of_dvd (pow_dvd_pow _ l)
  rw [Nat.mod_pow_succ,Nat.mod_pow_succ (x:=y),f] at g
  rw [digit_eq,digit_eq]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel g)

theorem exact_digit {w d r n : ℕ} (wide : 2*d<w) (cap : r≤(2^d)^2) (l : n<r) :
    digit w (series w d r) n=OeisA160324.a n := by
  have hw : 2^d * 2^d < 2^w := by
    rw [←pow_add,←two_mul]
    exact Nat.pow_lt_pow_right (by decide) wide
  rw [digit_congr (mul_factors w d r) l,digit_eq,unpack hw,ways_eq (l.trans_le cap)]

end Counts

/- Read only the coefficients requested by a binary tree of witnesses. -/
namespace Counts

private inductive Query where
  | empty
  | one (i k : ℕ)
  | pair (left right : Query)

private def read (w start r v : ℕ) : Query → ℕ
  | .empty => 0
  | .one i k => if i<r ∧ 4*(start+i)≤9*k^2 ∧ digit w v i=k then 1 <<< k else 0
  | .pair a b =>
    let h := r/2
    read w start h (trim v (w*h)) a ||| read w (start+h) (r-h) (v >>> (w*h)) b

theorem read_ok {w start r v k : ℕ} {Q : Query}
    (h : (read w start r v Q).testBit k=true) : ∃ i<r, 4*(start+i)≤9*k^2 ∧ digit w v i=k := by
  induction Q generalizing start r v with
  | empty => simp [read] at h
  | one i j =>
    rw [read] at h
    split at h
    next g =>
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
      subst j
      exact ⟨i,g⟩
    simp at h
  | pair a b l m =>
    rw [read,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with g|g
    · obtain ⟨i,hi,le,e⟩ := l g
      have f : trim v (w*(r/2)) ≡ v [MOD (2^w)^(r/2)] := by
        rw [trimmed,pow_mul]
        exact Nat.mod_mod _ _
      exact ⟨i,by omega,le,(digit_congr f hi).symm.trans e⟩
    obtain ⟨i,hi,le,e⟩ := m g
    exact ⟨r/2+i,by omega,by omega,by rw [digit,Nat.mul_add,Nat.shiftRight_add];exact e⟩

private def checked (w d r K : ℕ) (Q : Query) :=
  (1 ||| read w 0 r (series w d r) Q)=2^(K+1)-1

theorem coverage {w d r K : ℕ} {Q : Query}
    (width : 2*d<w) (bound : r≤(2^d)^2) (h : checked w d r K Q) :
    ∀ k : ℕ, 0<k → k≤K → ∃ n<r, 4*n≤9*k^2 ∧ OeisA160324.a n=k := by
  intro k k0 hk
  have g : (1 ||| read w 0 r (series w d r) Q).testBit k=true := by
    rw [show (1 ||| read w 0 r (series w d r) Q)=2^(K+1)-1 from h,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_or,Bool.or_eq_true] at g
  have f : (1:ℕ).testBit k≠true := by
    have e := Nat.testBit_two_pow (n:=0) (m:=k)
    rw [pow_zero] at e
    rw [e,ne_eq,decide_eq_true_eq]
    omega
  obtain ⟨n,e,le,a⟩ := read_ok (g.resolve_left f)
  exact ⟨n,e,by omega,(exact_digit width bound e).symm.trans a⟩

end Counts

/- A lower bound from the residue class 2 modulo 35. -/

namespace Counts

open Finset

private abbrev Triple := ℕ × ℕ × ℕ

private def countTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => countTo f i + f i

theorem countTo_sum (n : ℕ) (f : ℕ → ℕ) : (∑ i ∈ range n, f i)=countTo f n := by
  induction n with
  | zero => simp [countTo]
  | succ n ih => rw [sum_range_succ,ih,countTo]

private def residues := (box 35).filter (fun t => value t % 35=2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem residue_count : residues.card=1680 := by
  have h := Finset.sum_boole (R:=ℕ) (fun t => value t % 35=2) (box 35)
  simp only [Nat.cast_id] at h
  rw [residues,←h]
  simp only [box,sum_product,countTo_sum]
  decide +kernel

private def headroom (i j : ℕ) := 2*280^2 - (2*(4*(i+1)+1)^2 + 3*(4*(j+1)+1)^2)

private def height (i j : ℕ) := ((headroom i j/4).sqrt-1)/4

private abbrev Column := Σ _ : ℕ × ℕ, ℕ

private irreducible_def columns : Finset Column :=
  (range 70 ×ˢ range 70).sigma (fun t => range (height t.1 t.2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem volume : columns.card=97707 := by
  rw [columns_def,card_sigma]
  simp only [card_range,sum_product,countTo_sum]
  decide +kernel

set_option maxRecDepth 16384 in
theorem inside {u : Column} (h : u∈columns) :
    2*(4*(u.1.1+1)+1)^2 + 3*(4*(u.1.2+1)+1)^2 + 4*(4*(u.2+1)+1)^2 ≤ 2*280^2 := by
  simp only [columns_def,mem_sigma,mem_product,mem_range] at h
  have g := h.2
  unfold height at g
  have e : 4*(u.2+1)+1 ≤ (headroom u.1.1 u.1.2/4).sqrt := by omega
  rw [Nat.le_sqrt,←pow_two] at e
  unfold headroom at e
  have l : 0 < (4*(u.2+1)+1)^2 := by positivity
  omega

end Counts

/- Each small box of the ellipsoid supplies triples in one arithmetic progression. -/

namespace Counts

open Finset

private abbrev Parcel := Column × Triple × Triple

private def pool (m : ℕ) := columns ×ˢ (box m ×ˢ residues)

private def place (m i x r : ℕ) := 35*((m*i+x)/35)+r

private def triple (m : ℕ) (u : Parcel) : Triple :=
  (place m u.1.1.1 u.2.1.1 u.2.2.1,
   place m u.1.1.2 u.2.1.2.1 u.2.2.2.1,
   place m u.1.2 u.2.1.2.2 u.2.2.2.2)

private def offset (m : ℕ) (u : Parcel) : Triple :=
  ((m*u.1.1.1+u.2.1.1)%35,(m*u.1.1.2+u.2.1.2.1)%35,(m*u.1.2+u.2.1.2.2)%35)

theorem decode {m i j x y r s : ℕ}
    (hx : x < m) (hy : y < m) (hr : r<35) (hs : s<35)
    (h : place m i x r=place m j y s) (g : (m*i+x)%35=(m*j+y)%35) :
    i=j ∧ x=y ∧ r=s := by
  unfold place at h
  have eq : m*i+x=m*j+y := by omega
  have ev := congrArg (·%m) eq
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at ev
  refine ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega),ev,by omega⟩

set_option maxRecDepth 16384 in
theorem injective {m : ℕ} {u v : Parcel} (hu : u∈pool m) (hv : v∈pool m)
    (e : (triple m u,offset m u)=(triple m v,offset m v)) : u=v := by
  rcases u with ⟨⟨⟨a,b⟩,c⟩,⟨x,y,z⟩,r,s,t⟩
  rcases v with ⟨⟨⟨d,f⟩,g⟩,⟨i,j,k⟩,l,p,q⟩
  simp only [pool,mem_product,box,mem_range,residues,mem_filter] at hu hv
  simp only [triple,offset,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := decode hu.2.1.1 hv.2.1.1 hu.2.2.1.1 hv.2.2.1.1 e.1.1 e.2.1
  obtain ⟨rfl,rfl,rfl⟩ := decode hu.2.1.2.1 hv.2.1.2.1 hu.2.2.1.2.1 hv.2.2.1.2.1 e.1.2.1 e.2.2.1
  obtain ⟨rfl,rfl,rfl⟩ := decode hu.2.1.2.2 hv.2.1.2.2 hu.2.2.1.2.2 hv.2.2.1.2.2 e.1.2.2 e.2.2.2
  rfl

theorem exact_poly (d x : ℕ) :
    2*OeisA160324.polygonalNumber (d+2) x+d*x=d*x^2+2*x := by
  rw [poly]
  cases x with
  | zero => simp
  | succ x => rw [Nat.add_sub_cancel];ring

theorem residue (d m i x r : ℕ) :
    OeisA160324.polygonalNumber (d+2) (place m i x r) ≡
    OeisA160324.polygonalNumber (d+2) r [MOD 35] := by
  have f : place m i x r ≡ r [MOD 35] := Nat.mul_add_mod _ _ _
  apply Nat.ModEq.cancel_left_of_coprime (c:=2) (by decide)
  apply Nat.ModEq.add_right_cancel (f.mul_left d)
  rw [exact_poly,exact_poly]
  exact ((f.pow _).mul_left _).add (f.mul_left _)

set_option maxRecDepth 16384 in
theorem class_two {m : ℕ} {u : Parcel} (hu : u∈pool m) : value (triple m u)%35=2 := by
  have e := (mem_filter.mp (mem_product.mp (mem_product.mp hu).2).2).2
  have f : place m u.1.1.1 u.2.1.1 u.2.2.1 ≡ u.2.2.1 [MOD 35] := Nat.mul_add_mod _ _ _
  have g : value (triple m u) ≡ value u.2.2 [MOD 35] :=
    ((f.pow 2).add (residue 3 _ _ _ _)).add (residue 4 _ _ _ _)
  exact Eq.trans g e

theorem estimate {m i x r : ℕ} (hm : 140 ≤ m) (hx : x < m) (hr : r<35) :
    16*(place m i x r)^2 < (4*(i+1)+1)^2*m^2 := by
  have l : 4*place m i x r < (4*(i+1)+1)*m := by
    unfold place
    have e : (4*(i+1)+1)*m=4*(m*i)+5*m := by ring
    omega
  rw [←mul_pow,show (16:ℕ)=4^2 by decide,←mul_pow]
  exact Nat.pow_lt_pow_left l (by decide)

set_option maxRecDepth 16384 in
theorem below {m : ℕ} {u : Parcel} (hm : 140 ≤ m) (hu : u∈pool m) :
    value (triple m u) < 4900*m^2 := by
  have s := inside (mem_product.mp hu).1
  have vol := Nat.mul_le_mul_right (m^2) s
  simp only [add_mul,mul_assoc] at vol
  simp only [pool,mem_product,box,mem_range,residues,mem_filter] at hu
  have a := estimate (i:=u.1.1.1) hm hu.2.1.1 hu.2.2.1.1
  have b := estimate (i:=u.1.1.2) hm hu.2.1.2.1 hu.2.2.1.2.1
  have c := estimate (i:=u.1.2) hm hu.2.1.2.2 hu.2.2.1.2.2
  have pent := exact_poly 3 (place m u.1.1.2 u.2.1.2.1 u.2.2.2.1)
  have hex := exact_poly 4 (place m u.1.2 u.2.1.2.2 u.2.2.2.2)
  norm_num only [show 3+2=5 by rfl, show 4+2=6 by rfl] at pent hex
  simp only [value,triple,OeisA160324.pentagonal,OeisA160324.hexagonal]
  omega

end Counts

/- The first crossing is always at most quadratic in the target. -/
namespace Counts

open Finset

set_option maxRecDepth 16384 in
theorem trial {m k : ℕ} (hm : 140 ≤ m) (hk : k ≤ 27*m+26) :
    ∃ n<4900*m^2, n%35=2 ∧ k<OeisA160324.a n := by
  let f : Parcel → ℕ := fun u => value (triple m u) / 35
  have total : (range (140*m^2)).card • (k*35^3) < ((pool m).card : ℕ) := by
    have w : 140*(k*35^3)<97707*m*1680 := by omega
    have g := Nat.mul_lt_mul_of_pos_right w (pow_pos (by omega : 0 < m) 2)
    simp only [pool,card_product,box,card_range,volume,residue_count,smul_eq_mul]
    convert g using 1 <;> ring
  have land : ∀ u ∈ pool m, f u ∈ range (140*m^2) := by
    intro u hu
    have g := below hm hu
    rw [mem_range, show f u=value (triple m u)/35 from rfl,Nat.div_lt_iff_lt_mul (by decide)]
    omega
  obtain ⟨j,hj,h⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to land total
  have ij := mem_range.mp hj
  let n := 35*j+2
  have small : n < 4900*m^2 := by unfold n;omega
  refine ⟨n,small,by unfold n;omega,?_⟩
  have b : n < (n+1)^2 := by nlinarith
  have g : ((pool m).filter (fun u => f u=j)).card ≤ (ways (n+1) n ×ˢ box 35).card := by
    apply card_le_card_of_injOn (fun u => (triple m u,offset m u))
    · intro u hu
      obtain ⟨hp,hf⟩ := mem_filter.mp hu
      have e := class_two hp
      change value (triple m u)/35=j at hf
      have id : value (triple m u)=n := by unfold n;omega
      refine mem_product.mpr ⟨mem_filter.mpr ⟨member id b,id⟩,?_⟩
      simp only [offset,box,mem_product,mem_range]
      exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
    intro u hu v hv eq
    exact injective (mem_filter.mp hu).1 (mem_filter.mp hv).1 eq
  rw [card_product,ways_eq b,box,card_product,card_product,card_range] at g
  have l : k*35^3<OeisA160324.a n*35^3 := lt_of_lt_of_le h g
  omega

theorem many {k : ℕ} (hk : 3780≤k) :
    ∃ n<7*k^2, n%35=2 ∧ k<OeisA160324.a n := by
  obtain ⟨n,hn,e,h⟩ := trial (k:=k) (m:=k/27) (by omega) (by omega)
  have g := Nat.pow_le_pow_left (show 27*(k/27) ≤ k by omega) 2
  rw [mul_pow] at g
  exact ⟨n,by omega,e,h⟩

end Counts

/- Exact counts from 1 to 3838. -/
namespace Counts
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private def requests : Query :=
  (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 0 1) (.one 0 3)) (.one 3 4)) (.one 2 2)) (.one 1 5)) (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 0 6) (.one 0 8)))) .empty) (.one 4 7)))
                                      (.pair (.pair (.one 4 9) (.one 5 10)) (.one 28 12)))
                                    (.pair (.pair .empty (.pair (.pair (.one 6 13) (.one 3 11)) .empty)) (.pair .empty (.pair (.one 7 15) (.one 1 14)))))
                                  (.pair (.pair (.pair (.one 25 16) (.one 20 17)) .empty) (.pair .empty (.pair (.pair (.one 6 18) (.one 2 21)) (.one 7 19)))))
                                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 3 24) (.one 6 20))) .empty) (.one 20 22)) (.pair (.pair .empty (.pair (.one 6 25) (.one 1 23))) .empty)) (.pair (.pair .empty (.pair .empty (.pair (.one 3 26) (.one 12 28)))) (.pair .empty (.pair .empty (.pair (.one 1 27) (.one 15 29)))))))
                              (.pair (.pair (.one 39 30) (.pair (.pair (.one 18 31) (.one 59 32)) (.one 122 35))) (.pair (.pair (.one 45 34) (.pair (.one 20 36) (.one 32 38))) (.pair (.pair .empty (.pair (.one 6 37) (.one 0 33))) (.one 118 41)))))
                            (.pair (.pair (.pair (.one 102 44) (.pair (.pair (.pair .empty (.pair (.one 1 40) (.one 12 43))) (.one 6 39)) (.pair .empty (.pair .empty (.pair (.one 15 46) (.one 13 47)))))) (.pair (.pair (.pair .empty (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 0 45) (.one 0 48))) .empty)) .empty) .empty)) (.one 32 42)) .empty))
                              (.pair (.pair (.pair (.one 83 49) (.one 3 51)) (.one 146 55)) (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 5 57) (.one 7 50))) .empty) (.one 62 53)) .empty) (.one 192 52)))))
                          (.pair (.pair (.pair (.pair (.one 80 60) (.pair (.one 18 54) (.pair .empty (.pair (.one 24 62) (.one 24 56))))) (.pair (.pair (.one 52 61) (.one 25 59)) (.one 130 58)))
                              (.pair (.pair .empty (.pair (.one 38 66) (.pair (.pair (.one 10 63) (.one 13 64)) .empty))) (.pair .empty (.pair .empty (.pair (.one 45 69) (.one 53 71))))))
                            (.pair (.pair (.one 360 65) (.pair (.pair (.pair (.one 20 67) (.one 27 76)) (.one 125 70)) (.pair (.one 38 74) (.pair (.one 27 68) (.one 20 73))))) (.pair (.one 111 72) (.one 48 77)))))
                        (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.pair (.pair (.one 7 81) (.pair (.one 3 82) (.one 5 75))) .empty) .empty) (.one 67 79))) (.one 250 78))
                              (.pair (.one 306 87) (.pair (.pair (.one 123 84) (.pair .empty (.pair .empty (.pair .empty (.pair (.pair (.one 2 80) (.one 2 94)) .empty))))) (.pair (.one 96 93) (.one 89 88)))))
                            (.pair (.pair (.pair (.one 193 92) (.pair (.pair (.pair .empty (.pair (.one 1 89) (.one 0 83))) (.one 19 86)) .empty)) (.pair (.pair (.one 105 90) (.one 28 85)) (.one 152 98))) (.pair .empty (.pair (.one 147 99) (.one 214 91)))))
                          (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 46 103) (.one 18 95)) (.one 40 96))) (.one 173 97)) (.pair (.one 455 107) (.one 270 112)))
                            (.pair (.pair (.pair (.one 91 101) (.one 54 106)) (.pair (.pair (.pair .empty (.pair (.pair (.one 14 113) (.one 4 100)) .empty)) .empty) (.pair (.one 11 102) (.one 60 105)))) (.pair (.one 488 108) (.pair (.one 35 109) (.one 147 104)))))))
                      (.pair (.pair (.pair (.pair (.pair (.one 151 111) (.pair (.one 62 118) (.pair (.one 96 117) (.pair (.one 29 123) (.one 57 114))))) (.pair (.pair .empty (.pair (.one 111 110) (.pair (.one 6 116) (.one 13 115)))) (.one 475 121)))
                            (.pair (.pair (.pair (.one 201 119) (.one 43 120)) (.pair (.one 41 125) (.pair (.one 50 122) (.one 34 131)))) .empty))
                          (.pair (.pair (.pair (.one 124 139) (.pair .empty (.pair (.pair (.one 18 127) (.one 61 143)) (.one 78 138)))) (.one 351 136))
                            (.pair (.pair (.pair (.pair (.pair (.one 29 129) (.one 36 124)) (.pair (.one 53 126) (.one 29 135))) (.one 1 132)) (.one 225 130)) (.pair .empty (.pair (.one 246 128) (.one 124 133))))))
                        (.pair (.pair (.pair (.pair (.one 253 134) (.one 8 137)) (.pair (.pair (.pair (.one 120 140) (.one 103 152)) (.one 167 142)) (.pair (.one 131 141) (.one 48 146)))) (.pair (.one 607 145) (.one 183 149)))
                          (.pair (.pair (.pair (.one 120 161) (.pair (.pair .empty (.pair (.one 40 144) (.one 27 150))) .empty)) (.pair (.pair (.pair (.one 97 164) (.one 57 148)) (.one 15 151)) (.one 173 160)))
                            (.pair (.pair (.pair (.pair .empty (.pair (.one 8 162) (.one 6 154))) (.one 62 147)) (.one 15 155)) (.pair (.one 292 153) (.one 288 156)))))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 10 158) (.one 9 163)))) .empty) (.one 28 165)) (.one 371 169)) (.pair (.pair (.pair (.one 97 175) (.one 16 168)) .empty) (.one 483 167))) (.pair (.pair (.one 454 174) (.one 329 166)) (.one 551 159)))
                          (.pair (.pair (.pair (.one 462 157) (.one 189 173)) .empty) (.pair (.one 692 176) (.pair (.pair (.one 224 170) (.one 121 181)) .empty))))
                        (.pair (.pair (.pair (.pair .empty (.pair (.one 167 171) (.pair (.one 105 179) (.one 104 189)))) (.pair (.one 503 172) (.pair .empty (.pair (.one 6 183) (.one 16 177))))) (.pair (.one 805 184) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 20 202) (.one 7 187)))))))
                          (.pair (.pair (.pair (.pair (.pair (.one 48 195) (.one 62 180)) .empty) (.pair (.pair (.pair (.one 14 190) (.one 42 200)) .empty) .empty)) (.pair (.pair (.pair (.one 111 186) (.one 84 178)) (.one 163 196)) (.one 146 193)))
                            (.pair (.pair .empty (.pair (.pair (.one 63 191) (.one 13 192)) (.one 76 188))) (.one 300 185)))))
                      (.pair (.pair (.pair (.pair (.pair (.one 191 205) (.one 468 208)) (.one 239 182)) (.pair (.one 862 197) (.one 143 204)))
                          (.pair (.pair (.one 955 213) (.pair (.one 3 207) (.one 38 210))) (.pair (.one 49 199) (.pair (.pair (.pair (.one 21 206) (.one 71 212)) (.one 199 201)) (.pair (.one 232 219) (.one 206 211))))))
                        (.pair (.pair (.pair (.pair (.pair (.pair (.one 113 198) (.pair (.one 52 228) (.one 15 203))) (.one 87 209)) (.pair (.one 224 217) (.one 227 223))) (.pair (.one 365 194) (.one 52 222))) (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair (.one 52 233) (.one 50 216)))))))
                          (.pair (.pair (.one 546 214) (.pair (.one 78 238) (.one 50 225))) (.pair (.pair (.one 246 224) (.one 266 218)) (.pair (.pair (.pair (.one 122 226) (.one 91 231)) .empty) (.one 248 215))))))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 784 240) (.pair .empty (.pair (.pair (.pair (.one 53 245) (.one 51 237)) (.one 37 220)) (.one 22 230)))) (.pair .empty (.pair (.one 212 232) (.pair (.one 128 242) (.one 226 221)))))
                          (.pair (.pair (.one 9 229) (.pair (.pair (.one 46 260) (.one 93 235)) (.pair .empty (.pair (.one 29 227) (.one 109 239))))) (.one 338 236)))
                        (.pair (.pair (.pair (.pair (.one 261 253) (.pair (.pair (.one 37 241) (.one 2 251)) (.pair (.one 60 247) (.one 25 246)))) (.one 988 234)) (.pair (.one 625 264) (.one 722 250)))
                          (.pair (.pair (.pair (.one 109 243) (.one 295 249)) .empty) (.pair (.one 43 262) (.pair (.pair (.pair (.pair (.pair (.pair (.one 11 244) (.one 15 267)) .empty) .empty) .empty) .empty) (.one 317 274))))))
                      (.pair (.pair (.pair (.pair (.one 617 254) (.one 936 256)) (.pair (.pair (.pair (.one 192 252) (.one 110 259)) .empty) (.one 194 266)))
                          (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 24 255) (.one 7 265))) .empty) (.one 75 257)) .empty) (.pair (.pair .empty (.pair (.one 121 271) (.one 10 263))) .empty)) (.pair (.pair (.pair (.one 131 248) (.one 114 258)) .empty) .empty)))
                        (.pair (.pair (.pair (.pair (.one 254 278) (.one 75 275)) .empty) (.pair (.pair (.pair (.pair (.one 108 270) (.one 3 269)) .empty) (.one 59 280)) (.one 591 273)))
                          (.pair (.one 1227 261) (.pair (.one 446 292) (.pair (.pair (.one 19 279) (.one 107 287)) (.one 310 277)))))))
                    (.pair (.pair (.pair (.pair .empty (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 1 282) (.one 1 300)) .empty))) .empty))) (.one 72 268)) .empty))
                          (.pair (.pair (.pair (.one 479 284) (.one 440 276)) (.one 277 297)) (.pair (.pair (.one 59 291) (.pair .empty (.pair (.one 62 281) (.one 81 290)))) (.pair (.pair (.pair (.one 46 302) (.one 90 272)) (.one 129 295)) .empty))))
                        (.pair (.pair (.pair (.pair (.one 32 293) (.pair (.one 199 298) (.one 167 303))) .empty) (.pair (.pair (.pair .empty (.pair (.one 34 296) (.one 18 305))) (.pair .empty (.pair (.pair (.pair (.one 11 283) (.one 24 285)) .empty) .empty))) (.pair (.one 24 286) (.one 370 288))))
                          (.pair (.one 930 299) (.pair (.pair (.pair (.pair (.one 45 311) (.one 118 320)) (.one 97 317)) .empty) (.pair (.one 192 309) (.one 262 313))))))
                      (.pair (.pair (.pair (.pair (.one 808 307) (.pair (.pair (.one 172 289) (.pair (.one 5 294) (.one 54 310))) .empty)) .empty)
                          (.pair (.pair (.pair (.one 147 316) (.one 194 308)) (.one 690 314)) (.pair (.pair (.pair (.pair (.one 91 324) (.pair .empty (.pair .empty (.pair (.pair (.pair (.pair (.one 1 321) (.one 0 304)) .empty) .empty) .empty)))) .empty) .empty) (.pair (.one 284 315) (.one 459 333)))))
                        (.pair (.pair (.one 1606 328) (.pair .empty (.pair (.pair (.one 102 330) (.one 145 301)) .empty))) (.pair (.pair (.pair .empty (.pair (.one 215 312) (.pair (.one 68 326) (.one 56 319)))) .empty) (.pair (.one 77 332) (.one 369 336))))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 672 327) (.pair .empty (.pair (.pair (.one 209 323) (.one 92 338)) (.one 69 331)))) (.pair (.one 608 306) (.pair (.one 365 345) (.pair .empty (.pair (.one 83 334) (.one 41 341))))))
                        (.pair (.pair (.pair (.one 153 318) (.pair (.one 421 337) (.one 236 339))) (.pair (.pair (.one 412 343) (.one 404 329)) .empty)) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair (.one 8 322) (.one 2 348))))))) (.one 561 344))))
                      (.pair (.pair (.pair (.one 1604 340) (.pair (.pair (.one 105 359) (.one 161 353)) (.pair (.one 296 335) (.one 447 369)))) (.pair (.pair (.one 618 352) (.one 140 325)) (.pair (.pair (.pair (.one 77 354) (.one 210 350)) .empty) (.one 335 360))))
                        (.pair (.pair (.one 1526 376) (.one 525 358)) (.pair (.pair (.pair (.one 464 364) (.one 370 342)) (.one 527 355)) (.pair (.one 874 347) (.pair (.pair (.one 240 368) (.one 69 349)) .empty))))))
                    (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 22 351) (.one 50 356)) .empty))) (.one 535 363)) (.pair (.pair .empty (.pair (.one 134 371) (.one 52 378))) (.one 889 391)))
                          (.pair (.pair (.pair (.one 311 346) (.one 113 365)) (.one 133 361)) (.pair (.one 610 374) (.pair .empty (.pair .empty (.pair (.one 27 381) (.one 66 362)))))))
                        (.pair (.pair (.one 722 366) (.pair (.pair (.one 329 394) (.pair .empty (.pair .empty (.pair (.one 52 380) (.one 38 396))))) (.one 966 388))) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 234 370) (.one 192 386)))))))
                      (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 29 412) (.one 81 367))) .empty) (.pair .empty (.pair .empty (.pair (.pair (.one 58 390) (.one 50 387)) (.one 56 357))))) (.pair (.one 590 375) (.one 583 377)))
                          (.pair (.pair (.one 429 385) (.one 697 406)) (.pair (.one 219 401) (.pair (.one 401 372) (.one 246 393)))))
                        (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 116 398) (.one 79 400))) .empty) .empty) (.pair (.one 751 397) (.one 634 384)))
                          (.pair (.pair (.pair (.one 155 383) (.pair (.pair (.pair (.one 57 373) (.one 44 428)) .empty) .empty)) (.pair (.pair (.one 212 379) (.one 246 389)) .empty)) (.pair (.one 935 404) (.pair (.pair (.pair (.pair (.one 1 410) (.one 18 399)) .empty) .empty) .empty)))))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 436 405) (.one 331 392)))) (.pair (.one 793 409) (.pair (.one 187 421) (.pair (.one 199 430) (.pair (.one 185 411) (.one 208 419))))))
                        (.pair (.pair (.pair (.one 206 443) (.pair (.pair (.one 108 420) (.one 121 415)) (.one 54 426))) (.pair (.one 135 413) (.one 997 402))) (.pair (.pair .empty (.pair (.pair (.one 101 395) (.one 184 382)) .empty)) (.pair (.pair (.one 138 403) (.one 439 417)) .empty))))
                      (.pair (.pair (.pair (.pair (.pair (.one 236 414) (.one 349 436)) .empty) (.pair (.pair .empty (.pair (.one 87 416) (.one 171 439))) .empty)) (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 90 407) (.one 18 423)))) .empty) (.pair (.one 10 429) (.pair .empty (.pair (.pair (.one 102 442) (.one 52 425)) (.one 80 422))))))
                        (.pair (.pair (.one 1998 427) (.pair .empty (.pair .empty (.pair (.one 186 451) (.one 228 441))))) (.pair (.pair (.one 717 434) (.one 619 418)) (.one 1105 424)))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 255 438) (.one 126 433)) (.one 812 449)) (.one 2014 437)) .empty)
                        (.pair (.pair (.one 1736 468) (.one 1211 461)) (.pair (.pair (.pair .empty (.pair (.pair (.pair (.one 60 431) (.one 12 432)) .empty) .empty)) (.pair (.pair (.one 7 444) (.one 14 446)) (.one 103 408))) .empty)))
                      (.pair (.pair (.pair (.pair (.pair (.pair (.one 168 452) (.one 27 457)) (.pair (.pair (.one 5 450) (.one 78 477)) .empty)) (.one 260 440)) (.one 278 448))
                          (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 2 445) (.one 4 435)) .empty))) .empty) .empty) (.one 13 463)) .empty) (.pair (.one 341 482) (.one 397 479))))
                        (.pair (.one 3809 466) (.pair (.one 453 453) (.one 1742 460))))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 720 475) (.one 573 447)) (.pair (.pair (.one 350 476) (.pair (.pair (.one 51 462) (.one 90 455)) .empty)) (.one 83 454))) (.pair (.one 965 459) (.pair (.one 653 464) (.one 546 484))))
                        (.pair (.pair (.pair (.one 587 465) (.one 345 474)) (.pair (.one 307 456) (.one 443 471))) (.pair (.one 370 486) (.one 674 470))))
                      (.pair (.pair (.pair (.pair (.pair (.one 468 467) (.pair (.one 136 458) (.one 224 472))) (.pair (.one 477 490) (.one 73 496))) (.one 213 478)) (.pair .empty (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 28 501) (.one 18 483))) .empty) .empty) .empty) (.pair (.one 248 497) (.one 129 487)))))
                        (.pair (.pair (.pair (.one 190 492) (.one 423 525)) (.pair (.pair (.pair (.one 150 498) (.pair .empty (.pair (.one 36 469) (.one 8 481)))) (.one 35 488)) .empty)) (.pair (.pair .empty (.pair (.one 441 511) (.one 472 514))) (.one 178 480)))))
                    (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 225 503) (.one 247 489)) (.one 471 494))) (.one 36 493)) (.pair (.pair .empty (.pair .empty (.pair (.one 144 502) (.one 232 485)))) (.pair (.pair (.one 190 473) (.one 256 499)) (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 22 509) (.one 26 506))) .empty)) .empty))))
                        (.pair (.one 2594 504) (.pair (.one 1591 515) (.one 1170 495))))
                      (.pair (.pair (.one 30 510) (.pair (.pair (.one 359 520) (.pair (.pair (.one 30 527) (.one 114 537)) (.pair (.one 241 507) (.one 220 519)))) .empty))
                        (.pair (.pair (.pair (.one 747 512) (.one 233 521)) (.pair (.pair (.pair (.one 75 546) (.one 208 530)) .empty) .empty)) (.pair (.one 1025 522) (.pair (.one 388 553) (.one 10 516)))))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 137 500) (.one 269 556))) (.pair (.one 937 491) (.pair (.one 605 505) (.pair (.one 227 517) (.one 144 513)))))
                        (.pair (.pair .empty (.pair (.pair (.pair (.one 193 526) (.one 62 543)) (.one 370 535)) .empty)) (.pair .empty (.pair .empty (.pair (.one 438 534) (.one 129 508))))))
                      (.pair (.pair (.pair (.one 321 573) (.pair (.one 921 540) (.pair (.pair (.pair .empty (.pair (.pair (.one 21 524) (.one 16 529)) (.one 28 538))) .empty) .empty))) (.pair (.pair (.one 805 528) (.one 746 518)) (.one 544 532)))
                        (.pair (.pair (.pair .empty (.pair (.one 154 550) (.one 266 536))) (.pair (.pair (.pair (.one 7 582) (.one 39 547)) (.one 53 531)) .empty)) (.pair (.pair (.one 810 551) (.pair (.one 207 523) (.one 54 552))) (.pair (.pair .empty (.pair (.one 221 539) (.one 33 548))) .empty)))))
                    (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 62 541) (.one 33 560))) .empty))) (.one 659 566)) (.pair .empty (.pair .empty (.pair (.one 244 569) (.one 180 554)))))
                        (.pair (.pair .empty (.pair (.one 69 544) (.one 957 549))) (.pair (.pair (.one 638 559) (.pair (.pair (.pair .empty (.pair (.one 20 561) (.one 41 555))) .empty) .empty)) (.one 1958 593))))
                      (.pair (.pair (.pair (.pair (.pair (.one 41 557) (.one 454 577)) (.one 860 578)) (.one 1906 565)) (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 48 591) (.one 0 567))))) (.one 667 587)) (.one 539 580)))
                        (.pair (.pair (.pair .empty (.pair (.one 301 592) (.one 342 558))) .empty) (.pair (.one 1017 545) (.pair (.one 391 542) (.one 23 583))))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 57 594) (.one 64 572))) .empty) (.pair (.one 619 533) (.one 1002 574))) (.pair (.pair (.one 351 563) (.pair (.pair (.one 36 562) (.one 59 568)) .empty)) (.pair (.one 798 585) (.one 479 581))))
                        (.pair (.one 2782 564) (.pair (.pair (.one 360 598) (.one 56 603)) .empty)))
                      (.pair (.pair (.pair (.pair (.one 92 575) (.one 151 616)) (.pair .empty (.pair (.one 214 611) (.one 435 570)))) (.pair (.one 1856 584) (.pair (.pair (.one 295 601) (.one 366 571)) (.one 988 595))))
                        (.pair (.one 2500 588) (.pair (.one 1642 586) (.pair (.pair (.one 176 614) (.one 193 607)) (.one 778 606))))))
                    (.pair (.pair (.pair (.pair (.one 1996 602) (.pair (.one 675 576) (.one 103 589))) (.pair (.pair (.one 19 605) (.one 187 596)) (.pair (.one 369 590) (.one 185 617)))) (.pair (.one 3433 597) (.one 1900 600)))
                      (.pair (.pair (.pair (.one 829 608) (.one 858 579)) (.one 1987 629))
                        (.pair (.pair (.one 1151 623) (.pair (.one 815 612) (.one 976 613))) (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 53 635) (.one 62 647)))) (.one 885 624)) (.pair (.one 312 604) (.one 270 628)))))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 14 625) (.one 29 637))) .empty) .empty) .empty) (.pair (.pair (.one 19 641) (.one 117 636)) (.one 35 639))) (.pair (.one 417 622) (.pair (.one 434 599) (.one 124 618))))
                          (.pair (.pair (.one 361 633) (.one 978 631)) (.one 1895 661)))
                        (.pair (.pair (.one 1953 621) (.pair (.pair (.one 207 655) (.one 264 609)) .empty)) (.pair .empty (.pair .empty (.pair (.one 467 610) (.pair (.one 84 634) (.one 56 642)))))))
                      (.pair (.pair (.pair (.pair (.pair (.one 420 620) (.one 496 667)) .empty) (.pair (.pair (.one 449 615) (.one 495 626)) .empty)) (.pair (.pair (.one 874 652) (.one 75 648)) (.pair (.one 302 632) (.one 845 643))))
                        (.pair (.pair (.pair (.one 841 619) (.one 883 658)) .empty) (.one 3184 683))))
                    (.pair (.pair (.pair (.one 342 627) (.pair (.pair (.one 51 630) (.one 678 657)) (.one 1701 672)))
                        (.pair (.pair (.pair (.pair (.one 384 649) (.one 65 654)) .empty) (.pair (.one 293 644) (.one 951 665))) (.pair (.pair (.one 728 701) (.one 755 638)) (.one 597 674))))
                      (.pair (.pair (.pair (.pair (.pair (.one 240 682) (.one 28 664)) .empty) .empty) .empty) (.pair .empty (.pair (.pair (.one 266 677) (.one 722 653)) (.pair (.pair (.one 329 668) (.one 150 663)) (.one 666 645))))))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 129 671) (.pair (.one 172 650) (.one 442 640))) .empty) (.pair (.one 1103 678) (.one 456 662)))
                        (.pair (.pair (.one 326 669) (.pair .empty (.pair (.one 207 700) (.one 275 675)))) (.pair (.pair (.pair .empty (.pair (.one 79 680) (.one 93 646))) .empty) (.pair (.one 263 651) (.pair (.one 309 666) (.one 340 670))))))
                      (.pair (.one 6871 693) (.pair (.pair (.one 1783 679) (.pair (.pair (.one 157 686) (.one 248 660)) .empty)) (.pair (.pair (.one 947 659) (.one 268 690)) (.pair (.pair (.pair (.one 205 694) (.one 103 685)) .empty) .empty)))))
                    (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 431 681) (.one 272 717)))) (.pair (.pair (.pair (.one 144 687) (.one 200 710)) .empty) (.one 503 692))) (.pair (.pair (.one 1061 731) (.one 360 673)) (.pair .empty (.pair (.one 314 695) (.pair .empty (.pair (.pair (.pair (.one 27 742) (.one 59 721)) .empty) .empty))))))
                      (.pair (.pair (.pair (.pair .empty (.pair (.one 320 728) (.one 292 705))) .empty) (.pair (.pair (.one 46 656) (.one 768 703)) (.one 1341 697))) (.pair (.pair (.pair (.one 599 676) (.one 922 689)) .empty) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 39 712) (.one 102 684))))) .empty)))))
                  (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 404 740) (.one 330 713))) (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 12 719) (.one 15 688)))) .empty) .empty) .empty) .empty)) (.pair (.one 659 726) (.one 909 696))) (.pair (.pair (.pair (.one 622 698) (.one 600 733)) .empty) .empty))
                      (.pair (.pair (.pair (.one 1658 708) (.one 749 706)) (.pair (.pair (.one 272 707) (.pair (.one 114 722) (.one 301 691))) (.one 742 748)))
                        (.pair (.one 1365 716) (.pair (.pair (.pair (.pair (.pair (.one 28 711) (.one 58 715)) .empty) (.one 174 739)) .empty) (.one 1687 702)))))
                    (.pair (.pair (.pair (.pair (.one 552 699) (.pair (.one 126 709) (.pair (.one 64 729) (.pair .empty (.pair .empty (.pair (.pair (.one 22 723) (.one 25 763)) .empty)))))) (.pair (.pair (.one 10 735) (.pair (.pair (.one 248 732) (.one 176 727)) .empty)) (.one 1169 704)))
                        (.pair (.pair .empty (.pair (.one 87 747) (.one 364 734))) (.one 1197 775)))
                      (.pair (.pair (.pair (.pair (.one 329 745) (.one 72 724)) (.pair (.one 30 756) (.one 36 718))) (.pair (.one 694 725) (.one 57 765)))
                        (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 240 746) (.one 72 714)))) .empty) (.pair (.pair (.one 610 753) (.one 837 730)) (.pair (.one 904 750) (.one 865 752))))))))
                (.pair (.pair (.pair (.pair (.pair (.one 473 720) (.pair (.pair .empty (.pair (.one 394 792) (.one 325 737))) (.one 1410 743))) (.pair (.pair (.one 9 761) (.pair (.one 964 738) (.one 241 760))) .empty))
                      (.pair (.pair (.pair (.pair (.one 131 749) (.pair (.one 179 784) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 3 744) (.one 17 772))))))) .empty) .empty) (.pair (.pair (.one 1082 769) (.pair (.pair (.one 137 798) (.one 52 741)) .empty)) (.one 1686 758))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 69 781) (.one 490 806)) .empty) (.one 999 736)) (.pair (.pair (.one 432 782) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 3 773) (.one 5 762))) .empty)))) .empty)) .empty)) (.pair .empty (.pair (.pair (.one 168 783) (.pair .empty (.pair (.one 151 766) (.one 175 790)))) (.one 1208 780))))
                      (.pair (.pair (.one 2301 774) (.pair (.pair (.one 621 807) (.one 328 764)) (.one 1014 779)))
                        (.pair (.pair (.pair (.pair (.one 398 786) (.one 195 771)) (.pair (.one 355 759) (.one 162 795))) (.one 323 832)) (.pair (.pair (.pair (.pair .empty (.pair (.one 69 768) (.one 69 808))) .empty) .empty) (.pair (.pair (.pair (.one 96 811) (.one 134 757)) .empty) .empty))))))
                  (.pair (.pair (.pair (.pair (.one 3240 822) (.pair (.pair (.pair (.one 198 751) (.one 499 834)) .empty) .empty)) (.pair (.pair .empty (.pair (.pair (.one 20 777) (.one 231 788)) (.one 483 754))) (.one 1199 770)))
                      (.pair (.pair (.one 3117 819) (.one 1326 796)) (.pair (.one 1324 787) (.pair (.one 1428 815) (.pair (.one 822 805) (.one 274 803))))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 301 778) (.one 338 767)) (.one 43 755)) (.one 540 827)) .empty) (.pair (.one 597 794) (.pair (.one 1495 817) (.one 29 824))))
                      (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 201 799) (.one 89 802)) .empty)) (.pair .empty (.pair .empty (.pair (.one 61 816) (.one 184 857))))) (.pair (.one 1412 800) (.one 1846 789)))
                        (.pair (.pair (.pair .empty (.pair (.one 248 877) (.one 373 814))) (.one 479 791)) (.pair (.one 1433 829) (.pair (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 3 801) (.one 21 793)) .empty)) .empty)) .empty))))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 776 785) (.one 249 823))) .empty) (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 69 842) (.one 88 810)) .empty)) .empty) .empty) (.pair (.pair (.pair (.one 186 839) (.pair (.one 108 831) (.one 10 854))) .empty) (.one 1495 797))))
                      (.pair (.pair (.pair (.one 235 804) (.pair (.one 280 828) (.one 411 841))) (.pair (.one 403 847) (.one 47 821))) (.pair (.pair (.pair (.one 12 838) (.one 543 825)) (.pair .empty (.pair (.pair (.one 133 809) (.one 25 812)) .empty))) (.one 1414 776))))
                    (.pair (.pair (.pair (.pair (.one 208 856) (.one 1758 848)) (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 6 835) (.one 110 843)) .empty)) (.one 167 911)))) (.pair (.one 355 876) (.one 1933 853)))
                      (.pair (.pair (.pair (.pair (.one 566 862) (.one 499 861)) (.pair (.one 300 826) (.one 363 820))) (.one 70 850))
                        (.pair (.pair (.one 153 845) (.one 811 868)) (.pair .empty (.pair (.one 79 881) (.pair (.pair .empty (.pair (.pair (.one 34 851) (.one 56 830)) .empty)) (.one 413 895))))))))
                  (.pair (.pair (.pair (.pair .empty (.pair (.one 1688 888) (.one 1261 913))) (.pair (.pair (.one 155 878) (.one 29 884)) (.pair (.pair (.pair (.pair .empty (.pair (.one 7 852) (.one 115 818))) .empty) .empty) .empty)))
                      (.pair (.pair (.one 2957 886) (.pair (.pair .empty (.pair (.one 57 844) (.pair .empty (.pair .empty (.pair (.one 15 871) (.one 22 837)))))) (.pair (.pair (.pair (.one 120 855) (.one 198 813)) .empty) (.one 302 840)))) (.pair (.one 3298 891) (.pair (.pair .empty (.pair (.pair (.pair (.one 53 858) (.one 95 846)) .empty) .empty)) .empty))))
                    (.pair (.pair (.pair (.one 844 867) (.pair (.one 93 885) (.one 1223 890))) (.pair (.pair (.one 1636 833) (.pair (.pair (.one 296 849) (.one 82 912)) (.one 768 859))) (.pair (.one 1255 836) (.pair .empty (.pair (.one 401 864) (.one 346 893))))))
                      (.pair (.pair (.one 1052 894) (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 10 941) (.one 41 902))))) (.one 913 880)) (.pair (.pair (.one 185 860) (.one 396 869)) .empty))) (.pair (.one 2799 874) (.pair (.pair (.one 927 879) (.one 389 907)) .empty))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 951 865) (.pair (.one 585 923) (.pair (.one 138 882) (.one 474 920)))) (.pair (.pair (.pair (.pair (.one 4 866) (.one 187 934)) .empty) .empty) .empty)) (.pair (.pair (.one 1138 901) (.one 1911 887)) (.pair (.pair (.one 621 910) (.one 222 896)) .empty)))
                      (.pair (.pair (.pair (.one 894 899) (.pair (.pair (.one 489 863) (.one 104 870)) .empty)) (.pair (.pair (.one 803 961) (.one 169 875)) .empty)) (.pair (.pair (.one 755 897) (.one 2015 927)) (.pair (.pair (.one 734 872) (.one 740 905)) (.one 733 889)))))
                    (.pair (.pair (.one 4822 892) (.pair (.pair .empty (.pair (.one 168 900) (.one 499 873))) (.one 212 904)))
                      (.pair (.pair (.pair (.one 35 942) (.one 605 903)) (.one 3454 898)) (.pair (.pair (.pair (.one 591 947) (.one 974 909)) (.pair .empty (.pair (.one 388 940) (.one 358 919)))) .empty))))
                  (.pair (.pair (.pair (.pair (.one 232 937) (.pair (.pair (.one 736 883) (.one 289 963)) .empty)) (.pair (.pair (.one 200 953) (.pair (.pair .empty (.pair (.one 155 915) (.one 18 985))) .empty)) (.pair (.one 933 908) (.one 652 906))))
                      (.pair (.pair (.one 1906 924) (.one 1164 989)) (.pair (.one 1968 930) (.one 3020 944))))
                    (.pair (.pair (.pair (.pair (.one 1333 982) (.one 179 956)) (.one 3693 914)) (.pair (.pair (.one 1201 921) (.pair (.one 349 928) (.one 391 945))) (.pair (.one 318 948) (.pair (.one 563 973) (.one 885 957)))))
                      (.pair (.one 111 979) (.pair (.pair (.one 1159 918) (.one 1778 917)) (.pair (.pair .empty (.pair (.one 424 939) (.one 460 932))) (.pair .empty (.pair (.one 172 1007) (.pair (.pair .empty (.pair .empty (.pair (.one 14 955) (.one 9 916)))) .empty))))))))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 3589 958) (.pair (.one 1819 922) (.pair (.pair .empty (.pair (.one 118 938) (.one 152 925))) .empty)))
                        (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 97 926) (.one 26 962)) .empty)) .empty) (.pair (.one 951 998) (.one 713 968))) (.pair (.one 379 959) (.pair (.one 384 954) (.one 806 933)))))
                      (.pair (.pair (.pair (.one 2008 950) (.pair (.pair (.one 457 967) (.one 184 929)) (.one 870 931))) (.one 1862 1023)) (.pair .empty (.pair (.one 352 981) (.one 917 952)))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 51 969) (.pair .empty (.pair .empty (.pair (.one 0 984) (.one 31 993))))) .empty) .empty) (.one 675 995)) (.pair (.one 3647 978) (.pair .empty (.pair (.one 260 988) (.pair (.one 122 964) (.one 367 943))))))
                      (.pair (.pair (.pair (.pair .empty (.pair (.one 317 976) (.pair (.one 22 1014) (.one 225 935)))) .empty) (.pair (.one 1458 977) (.one 121 972))) (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 184 949) (.one 141 997))) .empty))))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 96 1020) (.pair (.one 73 971) (.pair .empty (.pair (.one 45 974) (.one 61 1028))))) .empty)) (.pair .empty (.pair (.one 744 975) (.one 362 991)))) (.pair (.pair (.one 1543 1010) (.pair (.pair (.one 122 1022) (.one 394 936)) .empty)) .empty))
                      (.pair (.pair (.pair .empty (.pair (.one 1005 1011) (.one 17 1040))) (.pair (.one 1453 1005) (.one 67 1038))) (.pair (.pair (.pair (.one 829 951) (.one 354 966)) (.one 1088 1006)) (.pair .empty (.pair (.pair (.one 48 992) (.one 475 1000)) (.one 290 986))))))
                    (.pair (.pair (.pair (.one 608 960) (.pair (.one 392 1033) (.pair (.one 600 980) (.one 593 1025)))) (.pair (.pair (.one 1950 987) (.one 1498 996)) (.one 3108 1043)))
                      (.pair (.one 7315 983) (.pair (.pair (.pair (.one 477 1001) (.one 715 1030)) (.pair (.pair (.one 246 946) (.one 463 1015)) (.one 393 1046))) (.one 810 1017))))))
                (.pair (.pair (.pair (.pair (.pair (.one 3519 1035) (.pair (.pair (.one 357 1012) (.pair (.pair (.one 209 970) (.pair (.pair .empty (.pair (.one 9 999) (.one 4 1041))) .empty)) .empty)) (.one 1227 1036))) (.pair (.pair (.pair (.pair (.one 175 1084) (.one 387 1056)) .empty) (.one 1899 994)) (.one 3759 1026)))
                      (.pair (.pair (.one 2946 1062) (.one 1155 1016)) (.one 2969 1054)))
                    (.pair (.pair (.pair (.pair (.one 1280 1008) (.pair (.one 589 1037) (.one 561 1063))) (.pair (.one 1149 1039) (.one 407 1019))) (.pair (.pair (.pair (.one 107 1009) (.one 954 1027)) (.pair (.one 485 1050) (.one 827 965))) (.one 3644 1029)))
                      (.pair (.pair (.one 1717 990) (.pair (.pair .empty (.pair (.one 149 1004) (.one 59 1024))) (.one 1136 1073))) (.pair (.pair (.pair (.one 304 1051) (.one 122 1013)) .empty) .empty))))
                  (.pair (.pair (.pair (.pair (.one 2956 1077) (.one 2719 1003)) (.pair (.pair (.pair (.pair (.pair (.one 17 1078) (.one 151 1094)) .empty) .empty) (.pair (.one 521 1002) (.one 88 1058))) (.one 2355 1032)))
                      (.pair (.pair .empty (.pair (.pair (.one 928 1018) (.one 830 1055)) .empty)) (.pair (.pair (.one 1090 1044) (.one 119 1053)) (.one 2674 1059))))
                    (.pair (.pair (.pair (.one 2996 1072) (.pair (.pair (.one 146 1042) (.one 568 1080)) .empty)) (.pair (.pair (.pair (.one 484 1021) (.one 496 1101)) .empty) (.pair (.one 1336 1079) (.pair (.one 890 1045) (.one 727 1065)))))
                      (.pair (.pair (.one 2540 1109) (.one 2708 1057)) (.pair (.pair .empty (.pair (.one 860 1070) (.one 202 1067))) (.one 1659 1129)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 447 1047) (.pair (.pair (.one 252 1034) (.one 134 1060)) .empty)) (.pair (.one 2044 1061) (.one 1977 1066))) (.pair (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 81 1087) (.one 100 1068)) .empty)) .empty)) (.pair (.pair .empty (.pair (.one 211 1121) (.one 284 1169))) (.one 571 1082))))
                    (.pair (.pair (.pair (.one 2314 1064) (.pair (.pair (.pair (.pair (.pair (.one 87 1153) (.one 96 1116)) .empty) .empty) .empty) (.pair .empty (.pair (.one 58 1049) (.one 9 1132))))) (.pair (.pair (.pair (.one 66 1075) (.one 723 1076)) (.pair .empty (.pair (.one 331 1086) (.one 423 1081)))) (.one 2194 1114)))
                      (.pair (.pair (.pair (.one 1727 1141) (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair (.one 3 1152) (.one 28 1125)))))))) .empty) (.pair (.pair (.pair (.one 858 1147) (.one 696 1143)) .empty) (.pair (.pair (.one 66 1069) (.one 724 1164)) .empty)))))
                  (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 704 1096) (.one 966 1048)) .empty)) (.pair (.pair (.one 1166 1085) (.one 1020 1135)) (.pair (.one 1239 1103) (.one 1069 1148))))
                      (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 180 1052) (.one 223 1031))) .empty) (.one 1888 1105)) (.pair (.pair .empty (.pair (.pair (.one 99 1097) (.one 152 1119)) .empty)) (.one 705 1088))) (.pair .empty (.pair (.pair (.pair (.one 433 1089) (.one 484 1123)) .empty) (.one 1686 1142)))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 55 1090) (.one 422 1099)) .empty) (.one 1420 1091)) (.one 2974 1104)) (.pair .empty (.pair (.one 1421 1134) (.one 2004 1136))))
                      (.pair (.pair (.one 149 1108) (.pair (.one 892 1163) (.pair (.one 637 1106) (.one 344 1156)))) (.pair (.pair (.pair (.pair (.pair (.pair (.one 50 1093) (.one 35 1092)) .empty) .empty) .empty) (.one 920 1138)) (.pair (.pair (.one 794 1130) (.one 995 1200)) (.one 1933 1117)))))))
                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 338 1168) (.one 239 1102))) (.one 2010 1095))) (.one 4013 1151)) (.pair (.pair (.one 2549 1145) (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 9 1122) (.one 61 1126))) .empty)) .empty) .empty)) (.pair (.pair (.one 1027 1071) (.one 225 1100)) .empty)))
                    (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 5 1118) (.one 7 1083)))) .empty) .empty))) .empty) (.one 893 1113)) (.pair (.pair (.one 101 1107) (.one 1004 1112)) .empty)) (.pair (.pair (.one 1389 1149) (.pair .empty (.pair (.one 116 1074) (.one 326 1139)))) (.pair .empty (.pair (.one 566 1150) (.one 104 1162)))))
                      (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 138 1110) (.one 200 1127))) (.one 448 1192)) .empty) (.one 2385 1111)) (.one 532 1120))))
                  (.pair (.pair (.pair (.pair (.one 663 1140) (.one 2812 1186)) (.pair (.one 1996 1178) (.pair (.one 904 1172) (.pair (.one 708 1202) (.one 624 1133)))))
                      (.pair (.pair (.pair (.one 222 1189) (.pair (.one 357 1137) (.one 828 1128))) (.pair (.one 1976 1115) (.one 874 1220))) (.one 1168 1218)))
                    (.pair (.pair (.one 2690 1146) (.pair (.one 2166 1098) (.one 3319 1180))) (.pair (.pair (.one 252 1176) (.one 1171 1193)) (.pair (.one 660 1165) (.one 2027 1188))))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 499 1167) (.one 94 1224))) (.pair (.pair (.one 10 1198) (.one 306 1194)) .empty)) (.pair (.pair (.one 59 1144) (.one 887 1225)) .empty)) (.pair (.one 2347 1173) (.pair (.pair (.one 850 1216) (.one 233 1131)) .empty)))
                      (.pair (.pair (.one 789 1210) (.pair (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 52 1157) (.one 25 1214)) .empty)) .empty)) (.one 1557 1159))) (.pair .empty (.pair (.one 804 1177) (.one 692 1231)))))
                    (.pair (.pair (.pair (.pair (.one 321 1170) (.one 1216 1158)) (.one 1575 1205)) (.one 2989 1174)) (.pair (.one 1090 1161) (.pair (.pair (.one 1219 1124) (.one 706 1204)) .empty))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 643 1196) (.pair (.pair (.pair (.one 21 1184) (.one 104 1183)) .empty) .empty)) .empty) (.one 177 1211)) (.pair (.pair (.pair (.one 55 1208) (.one 576 1166)) (.one 629 1241)) (.one 3507 1171)))
                      (.pair (.pair (.one 2841 1197) (.one 794 1179)) (.pair (.pair (.one 1918 1199) (.one 1841 1249)) (.pair (.pair (.one 395 1195) (.one 288 1228)) (.pair (.one 589 1222) (.pair (.one 456 1269) (.one 407 1155)))))))
                    (.pair (.pair (.pair (.pair (.one 378 1181) (.pair (.one 169 1182) (.pair (.one 191 1255) (.one 316 1187)))) .empty)
                        (.pair (.pair (.one 288 1160) (.one 575 1238)) (.pair (.pair .empty (.pair (.one 485 1201) (.one 477 1185))) (.pair (.pair .empty (.pair (.one 184 1175) (.one 51 1154))) (.one 879 1190)))))
                      (.pair (.pair .empty (.pair .empty (.pair (.one 675 1276) (.one 712 1251)))) (.one 3778 1221)))))
                (.pair (.pair (.pair (.pair (.pair (.one 649 1237) (.pair (.one 1091 1217) (.pair (.pair (.one 433 1248) (.one 83 1227)) .empty))) (.pair (.pair (.one 1676 1261) (.one 1131 1235)) (.pair (.pair (.one 755 1219) (.one 482 1263)) (.one 1753 1252))))
                      (.pair (.pair (.one 1942 1270) (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 49 1229) (.one 60 1240)))) .empty) .empty) (.pair (.one 245 1245) (.one 172 1234)))) (.one 5114 1209)))
                    (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 342 1206) (.one 223 1232)))) .empty) (.pair (.one 3168 1223) (.pair (.pair (.one 631 1233) (.one 883 1191)) (.one 400 1268))))
                      (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 97 1226) (.one 170 1358)) .empty)) (.one 1658 1212)) (.one 1423 1254)) (.pair .empty (.pair (.pair (.one 314 1244) (.one 216 1246)) (.one 105 1207))))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 231 1265) (.one 24 1292)) .empty) (.one 875 1299)) (.pair .empty (.pair (.pair (.one 441 1271) (.one 848 1301)) (.one 225 1344))))
                      (.pair (.pair (.pair (.one 710 1290) (.one 484 1215)) (.one 1303 1236)) (.pair (.pair (.pair (.one 211 1273) (.one 443 1311)) .empty) (.one 3340 1203))))
                    (.pair (.pair (.one 1338 1230) (.one 115 1281))
                      (.pair (.pair (.pair (.one 1661 1312) (.one 1851 1309)) (.pair .empty (.pair (.one 564 1250) (.one 11 1297))))
                        (.pair (.pair (.pair (.pair (.one 143 1243) (.one 94 1256)) (.one 734 1274)) (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 24 1257) (.one 60 1279))) .empty)))) (.pair (.one 115 1315) (.one 1847 1213))))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 63 1262) (.one 326 1304))) .empty) (.pair (.one 3756 1296) (.pair .empty (.pair (.pair .empty (.pair (.one 19 1267) (.one 26 1287))) (.one 385 1280)))))
                      (.pair (.pair (.pair (.pair (.one 61 1303) (.one 139 1239)) (.one 1146 1308)) (.one 3673 1253)) (.pair .empty (.pair .empty (.pair (.one 15 1324) (.pair (.one 503 1242) (.one 363 1264)))))))
                    (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 56 1258) (.one 149 1282))) .empty)) .empty) (.pair (.one 2282 1266) (.pair (.one 244 1335) (.one 399 1306)))) (.pair (.one 4423 1293) (.pair (.pair (.one 829 1275) (.one 1044 1295)) (.one 743 1314)))))
                  (.pair (.pair (.pair .empty (.pair (.pair (.pair .empty (.pair (.pair (.one 179 1284) (.one 137 1363)) .empty)) (.pair .empty (.pair (.one 463 1353) (.one 284 1399)))) .empty)) (.pair (.pair .empty (.pair (.pair (.pair (.one 402 1391) (.one 248 1294)) .empty) (.one 481 1278))) (.one 4455 1323)))
                    (.pair (.pair (.pair (.one 3601 1320) (.pair (.pair .empty (.pair (.one 297 1302) (.one 473 1285))) .empty)) (.pair (.pair (.pair (.pair (.one 419 1378) (.one 270 1362)) .empty) (.pair (.one 17 1361) (.one 340 1351))) (.pair (.one 501 1289) (.pair (.one 795 1307) (.one 697 1260)))))
                      (.pair (.pair (.pair (.one 1004 1259) (.pair (.one 999 1327) (.pair (.one 46 1291) (.pair (.one 222 1340) (.one 126 1247))))) (.pair (.one 928 1277) (.pair .empty (.pair (.pair .empty (.pair .empty (.pair (.one 21 1286) (.one 4 1348)))) .empty)))) (.pair (.one 47 1345) (.one 2245 1374))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 987 1336) (.one 1933 1316)) (.one 3072 1317)) (.pair (.one 3200 1283) (.one 3263 1330))) (.pair (.one 4555 1305) (.pair (.one 3912 1318) (.pair (.pair .empty (.pair (.one 378 1342) (.one 188 1300))) .empty))))
                    (.pair (.pair (.one 2359 1341) (.pair (.pair (.one 456 1333) (.pair .empty (.pair (.one 346 1355) (.one 8 1359)))) .empty))
                      (.pair (.pair (.pair (.pair (.one 246 1338) (.pair (.pair .empty (.pair (.one 32 1373) (.one 72 1381))) .empty)) (.one 211 1288)) (.one 3291 1331)) (.pair .empty (.pair (.one 2006 1326) (.one 1915 1322))))))
                  (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 1664 1332) (.pair (.one 313 1400) (.one 250 1417))))) (.pair (.pair (.one 68 1346) (.one 157 1376)) (.pair (.pair (.pair (.one 179 1420) (.one 557 1367)) .empty) (.pair .empty (.pair (.pair (.one 192 1366) (.one 83 1401)) (.one 613 1298))))))
                    (.pair (.pair .empty (.pair (.pair (.one 518 1310) (.one 921 1405)) (.one 3301 1419))) (.pair (.pair (.pair (.one 483 1339) (.one 439 1375)) (.one 183 1386)) (.pair (.pair (.pair (.pair (.pair (.one 155 1329) (.one 13 1319)) .empty) .empty) (.one 944 1380)) (.one 2934 1416))))))))))
        (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 7831 1272) (.pair (.pair .empty (.pair (.one 304 1321) (.one 56 1352))) (.pair .empty (.pair (.one 91 1392) (.one 339 1360))))) (.pair (.pair (.pair .empty (.pair (.pair (.pair (.one 106 1354) (.one 158 1347)) (.one 407 1434)) .empty)) (.one 2549 1453)) (.one 6028 1313)))
                    (.pair (.pair (.pair (.one 408 1396) (.pair (.pair (.pair (.one 227 1337) (.one 23 1365)) (.one 234 1427)) (.pair (.pair (.one 12 1334) (.one 2 1461)) (.one 954 1382)))) (.pair (.one 2446 1470) (.one 2459 1475)))
                      (.pair (.pair .empty (.pair (.pair (.pair (.one 416 1409) (.one 171 1436)) .empty) .empty)) (.pair (.pair (.pair (.one 73 1387) (.pair (.pair (.one 101 1343) (.one 69 1384)) .empty)) .empty) (.pair (.one 706 1404) (.one 251 1371))))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 935 1328) (.one 851 1413))) (.one 2469 1357)) .empty) (.pair (.pair (.pair .empty (.pair (.one 502 1377) (.one 29 1431))) (.pair (.one 1091 1491) (.pair (.one 890 1441) (.one 573 1350)))) (.one 1580 1394)))
                    (.pair (.pair (.pair (.pair (.one 341 1472) (.pair (.pair (.one 226 1471) (.one 147 1364)) .empty)) (.pair (.one 245 1389) (.one 1364 1397))) (.pair (.pair .empty (.pair (.one 727 1422) (.one 863 1325))) (.pair (.pair (.pair (.one 461 1423) (.one 56 1435)) .empty) (.one 525 1449))))
                      (.pair (.pair (.pair .empty (.pair (.one 973 1398) (.one 511 1429))) (.pair (.one 528 1388) (.pair (.one 722 1369) (.one 483 1407)))) (.pair (.one 2705 1536) (.one 3913 1356))))))
                (.pair (.pair (.pair (.pair (.pair (.one 1337 1437) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 72 1372) (.one 116 1428))))) .empty)) (.one 7464 1393))
                      (.pair (.pair (.pair (.one 674 1447) (.pair (.one 10 1426) (.one 586 1411))) (.one 1188 1395)) (.pair (.pair (.pair .empty (.pair (.pair (.one 128 1408) (.one 222 1450)) .empty)) .empty) (.one 2144 1385))))
                    (.pair (.one 6380 1390) (.pair (.pair .empty (.pair .empty (.pair (.one 424 1469) (.one 481 1368)))) (.pair (.one 2177 1349) (.pair (.pair (.one 301 1468) (.one 712 1421)) (.one 679 1433))))))
                  (.pair (.pair (.pair (.pair (.one 3344 1481) (.one 313 1446)) (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 27 1414) (.one 26 1486))))) (.one 1779 1402)) .empty))
                      (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 97 1370) (.pair (.pair .empty (.pair (.one 27 1383) (.one 9 1412))) .empty))) (.one 485 1379))) (.pair (.one 609 1403) (.one 3852 1477))))
                    (.pair (.pair (.pair (.one 924 1508) (.one 1179 1418)) (.pair .empty (.pair (.pair (.pair (.one 379 1430) (.one 21 1425)) (.one 661 1455)) .empty))) (.pair (.pair (.one 1438 1506) (.pair .empty (.pair .empty (.pair (.pair (.one 233 1432) (.one 51 1439)) .empty)))) (.pair (.pair .empty (.pair (.one 898 1518) (.one 891 1483))) .empty))))))
              (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 1167 1444) (.one 45 1485))) (.pair (.pair .empty (.pair .empty (.pair (.one 52 1462) (.one 73 1424)))) (.pair .empty (.pair (.pair (.one 153 1438) (.one 20 1473)) .empty))))
                    (.pair (.pair (.pair (.one 2391 1445) (.pair (.one 460 1442) (.pair (.one 875 1465) (.pair .empty (.pair (.one 123 1454) (.one 116 1406)))))) (.pair .empty (.pair (.one 367 1410) (.pair (.one 735 1457) (.one 637 1440))))) (.pair (.pair (.one 1890 1452) (.one 559 1520)) .empty)))
                  (.pair (.pair (.one 15293 1501) (.pair (.pair (.one 301 1463) (.one 2460 1459)) (.one 738 1466)))
                    (.pair (.pair (.pair (.pair (.pair (.one 154 1512) (.one 127 1495)) .empty) (.one 603 1530)) (.pair (.pair (.pair (.one 956 1487) (.one 492 1480)) (.one 550 1494)) (.pair (.one 869 1500) (.one 1838 1496))))
                      (.pair (.pair (.pair (.one 417 1478) (.one 311 1476)) (.one 2921 1443)) (.pair .empty (.pair (.pair (.pair (.one 37 1456) (.one 478 1415)) .empty) .empty))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 789 1482) (.one 249 1460)) .empty) (.one 1031 1479))
                      (.pair (.pair (.one 1217 1493) (.pair .empty (.pair (.one 560 1464) (.one 98 1505)))) (.pair (.pair (.pair (.one 84 1504) (.one 557 1507)) (.one 334 1484)) (.pair (.pair .empty (.pair (.one 469 1467) (.one 371 1458))) .empty))))
                    (.pair (.pair (.pair (.one 3680 1503) (.pair (.one 629 1561) (.one 1993 1529))) (.pair (.one 887 1474) (.one 2336 1537))) (.pair (.one 3023 1523) (.pair (.one 111 1559) (.one 1309 1513)))))
                  (.pair (.pair (.pair (.one 1281 1525) (.one 2149 1490)) (.pair (.one 5859 1489) (.pair (.pair (.one 1492 1492) (.one 660 1544)) .empty)))
                    (.pair (.pair (.pair (.one 1213 1498) (.pair .empty (.pair (.one 31 1527) (.one 192 1546)))) (.pair (.pair .empty (.pair .empty (.pair (.pair (.pair .empty (.pair (.one 5 1560) (.one 2 1550))) (.one 94 1521)) .empty))) .empty))
                      (.pair (.pair (.pair (.pair (.one 500 1514) (.one 468 1577)) .empty) (.pair (.pair (.one 550 1532) (.one 312 1451)) .empty)) (.one 1992 1524)))))))
            (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 3885 1488) (.pair .empty (.pair (.one 662 1551) (.one 404 1614))))) (.pair .empty (.pair (.one 659 1517) (.one 3036 1528))))
                    (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 728 1497) (.one 314 1533)))) (.pair (.one 1182 1612) (.pair (.one 1085 1618) (.one 1078 1509)))) (.pair (.pair (.one 3397 1578) (.pair .empty (.pair (.one 771 1570) (.one 402 1448)))) (.pair (.one 2380 1510) (.one 3303 1534)))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 170 1562) (.one 473 1579))) (.one 1719 1604)) (.pair (.one 2522 1630) (.pair (.pair .empty (.pair (.one 457 1522) (.pair .empty (.pair (.one 107 1541) (.one 51 1499))))) (.one 1880 1620))))
                      (.pair (.one 7303 1545) (.pair (.pair (.pair (.pair (.one 241 1588) (.one 367 1502)) .empty) (.one 950 1589)) .empty)))
                    (.pair (.pair (.pair (.pair (.one 1816 1554) (.one 1686 1566)) .empty) (.pair (.one 2293 1590) (.pair .empty (.pair (.one 746 1538) (.one 697 1592)))))
                      (.pair (.pair (.pair (.one 165 1581) (.pair .empty (.pair (.pair (.one 222 1606) (.one 179 1608)) .empty))) .empty) (.pair (.pair (.pair (.pair (.one 466 1593) (.pair (.one 112 1601) (.one 25 1549))) .empty) (.one 1435 1542)) .empty)))))
                (.pair (.pair (.pair (.pair (.one 3057 1548) (.pair (.pair (.one 225 1647) (.one 419 1553)) .empty)) (.pair (.pair (.one 2231 1624) (.pair (.one 20 1564) (.one 1574 1535))) (.pair (.pair (.one 223 1571) (.one 1056 1526)) (.pair (.one 405 1573) (.one 1834 1605)))))
                    (.pair (.pair (.pair (.pair (.one 1449 1611) (.one 248 1555)) .empty) (.pair (.pair (.pair (.one 575 1595) (.one 612 1679)) (.one 1814 1511)) (.pair .empty (.pair (.one 707 1626) (.pair (.one 260 1540) (.one 231 1519))))))
                      (.pair (.one 6142 1552) (.pair (.pair (.pair .empty (.pair (.one 345 1585) (.one 127 1600))) (.pair (.one 697 1576) (.one 914 1631))) .empty))))
                  (.pair (.pair (.pair (.one 884 1543) (.pair .empty (.pair .empty (.pair (.pair (.one 423 1531) (.one 465 1664)) .empty)))) (.pair (.pair (.one 317 1582) (.one 1812 1572)) (.pair (.one 3245 1574) (.pair (.pair (.pair (.pair (.pair (.one 87 1569) (.one 101 1619)) .empty) .empty) .empty) .empty))))
                    (.pair (.pair .empty (.pair (.pair (.one 1813 1698) (.one 546 1676)) (.one 2385 1623)))
                      (.pair (.pair (.pair (.pair .empty (.pair (.one 421 1586) (.one 313 1584))) (.one 1233 1516)) (.one 3743 1587))
                        (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 124 1627) (.one 92 1575)) .empty))) (.one 895 1678)) (.pair (.one 1273 1563) (.pair .empty (.pair (.pair .empty (.pair (.one 117 1558) (.one 82 1617))) (.one 440 1515))))))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 127 1635) (.one 884 1672)) .empty) .empty) (.pair (.pair .empty (.pair (.one 587 1669) (.one 195 1625))) (.one 1826 1613)))
                      (.pair (.pair (.pair (.pair (.one 160 1547) (.one 133 1633)) (.one 675 1636)) .empty) (.pair (.pair (.pair (.one 722 1644) (.one 189 1603)) (.one 941 1580)) (.one 1330 1567))))
                    (.pair (.pair (.pair (.pair (.one 1478 1568) (.one 1257 1629)) (.pair (.one 256 1598) (.one 130 1602))) (.pair (.one 844 1565) (.one 988 1681))) (.pair (.pair .empty (.pair (.one 164 1649) (.one 1088 1634))) (.pair (.pair (.one 1643 1599) (.one 766 1680)) .empty))))
                  (.pair (.pair (.one 864 1696) (.pair (.pair .empty (.pair (.one 1911 1655) (.one 369 1594))) (.pair (.pair (.pair (.pair (.one 168 1556) (.one 280 1651)) (.pair (.one 130 1583) (.one 47 1632))) (.one 242 1717)) (.pair (.one 392 1650) (.one 665 1666)))))
                    (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 258 1615) (.one 440 1701)))) .empty) (.pair (.pair (.one 292 1628) (.one 3912 1607)) (.pair (.one 3919 1656) (.pair (.pair (.pair (.pair (.pair (.one 28 1695) (.one 91 1539)) (.one 16 1639)) (.one 303 1667)) .empty) (.one 1652 1591)))))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 511 1609) (.one 799 1610)) .empty) (.one 220 1622)) (.pair (.pair .empty (.pair (.pair (.one 197 1597) (.one 213 1642)) .empty)) .empty)) (.pair (.pair (.pair (.pair (.one 8 1557) (.one 156 1616)) (.one 799 1652)) (.one 2997 1638)) (.one 7576 1722)))
                    (.pair (.pair (.pair (.one 207 1707) (.one 915 1659)) (.one 5014 1673)) (.pair (.pair (.pair (.pair (.one 810 1646) (.one 902 1693)) .empty) .empty) (.pair (.one 2362 1728) (.pair (.one 1679 1710) (.one 1858 1711))))))
                  (.pair (.pair (.pair (.one 403 1641) (.one 5264 1637)) (.pair (.one 1446 1694) (.pair (.pair (.one 1797 1689) (.one 806 1654)) (.one 1611 1720))))
                    (.pair (.pair (.pair .empty (.pair (.pair (.pair (.one 258 1727) (.one 79 1762)) (.one 534 1770)) .empty)) (.pair (.one 2295 1596) (.pair .empty (.pair (.pair (.one 427 1759) (.one 63 1621)) .empty)))) (.pair .empty (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 141 1706) (.one 185 1658)))) .empty) .empty))))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 3895 1660) (.one 3264 1721)) (.pair (.pair (.one 221 1692) (.one 1996 1661)) (.pair .empty (.pair (.one 263 1657) (.one 366 1752))))) (.pair (.pair (.pair .empty (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 19 1703) (.one 14 1699))) .empty) .empty) .empty) .empty)) (.one 436 1688)) .empty))
                    (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 377 1665) (.one 489 1724)))) (.pair (.one 969 1740) (.one 1403 1668))) (.pair (.pair (.one 2013 1663) (.pair (.pair (.one 151 1675) (.one 258 1640)) .empty)) .empty))
                      (.pair (.one 528 1704) (.pair .empty (.pair (.pair (.one 984 1682) (.pair (.one 385 1719) (.pair (.pair (.one 46 1662) (.one 26 1685)) .empty))) .empty)))))
                  (.pair (.pair (.pair (.pair (.one 812 1653) (.one 2196 1715)) (.one 734 1683)) (.pair (.one 4705 1775) (.pair (.pair (.one 1496 1643) (.one 765 1690)) (.pair (.one 1490 1686) (.one 273 1691)))))
                    (.pair (.pair (.pair (.one 513 1739) (.one 1981 1714)) (.pair (.pair (.one 854 1732) (.one 329 1648)) .empty)) (.pair (.one 4460 1726) (.pair (.pair (.pair (.one 78 1782) (.one 680 1670)) (.one 36 1645)) (.one 1870 1725))))))
                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 1122 1753) (.one 1452 1712))) (.pair (.pair (.one 1711 1671) (.one 1314 1734)) .empty)) (.pair (.pair (.one 2511 1705) (.one 2726 1697)) (.pair (.one 2859 1729) (.one 1581 1708))))
                    (.pair (.pair (.one 5484 1794) (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 74 1741) (.one 207 1756)))) (.one 1796 1709)) .empty)) (.pair .empty (.pair (.pair (.pair (.one 85 1744) (.one 397 1738)) .empty) (.one 722 1774)))))
                  (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 700 1736) (.one 797 1758)) (.one 1395 1730)))) (.pair (.pair .empty (.pair (.one 1897 1749) (.one 542 1716))) (.pair .empty (.pair (.one 8 1700) (.one 707 1742)))))
                    (.pair (.pair (.one 3167 1723) (.pair (.one 1199 1677) (.one 1556 1788))) (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 12 1771) (.one 170 1733))) .empty) .empty) .empty) (.pair (.one 856 1841) (.one 1549 1702)))))))
              (.pair (.pair (.pair (.pair (.pair (.one 1983 1684) (.one 5529 1674)) (.pair (.pair (.one 2125 1745) (.one 49 1812)) (.pair (.one 1713 1746) (.pair (.one 1426 1801) (.one 560 1750)))))
                    (.pair (.pair (.pair (.one 1538 1743) (.one 1030 1769)) (.one 6980 1737)) (.pair (.one 7771 1781) (.pair (.one 3348 1772) (.pair (.pair (.pair (.pair (.one 27 1869) (.one 230 1845)) .empty) .empty) (.pair .empty (.pair (.one 307 1687) (.one 489 1826))))))))
                  (.pair (.pair (.pair (.one 664 1828) (.pair (.pair (.pair (.one 377 1713) (.one 693 1809)) .empty) (.one 2815 1798))) (.pair (.pair (.one 798 1751) (.pair (.one 471 1814) (.one 1591 1776))) (.pair (.one 1269 1827) (.one 3627 1764))))
                    (.pair (.pair (.pair (.pair (.pair (.one 30 1804) (.one 373 1731)) .empty) (.one 2005 1796)) (.one 3083 1773))
                      (.pair (.pair (.one 2168 1790) (.pair .empty (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 6 1747) (.one 0 1757))))) .empty) (.one 844 1763)))) (.pair .empty (.pair (.pair (.one 578 1779) (.one 746 1837)) (.one 1172 1824)))))))
                (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 539 1760) (.one 572 1807)) (.pair (.one 1467 1834) (.pair (.one 420 1786) (.one 467 1816))))) (.pair (.pair .empty (.pair (.one 1408 1811) (.one 1097 1787))) (.pair (.pair (.one 1307 1754) (.one 1051 1893)) (.one 2735 1829))))
                    (.pair (.pair (.pair (.pair (.one 503 1836) (.one 307 1842)) .empty) (.pair (.pair .empty (.pair (.one 258 1855) (.one 335 1800))) (.pair (.pair .empty (.pair (.one 464 1823) (.one 175 1852))) (.pair .empty (.pair (.pair (.one 104 1838) (.one 107 1766)) .empty)))))
                      (.pair (.pair (.one 3121 1718) (.pair (.one 1620 1847) (.pair (.one 864 1839) (.one 645 1825)))) (.one 7357 1831))))
                  (.pair (.pair (.pair (.one 6679 1767) (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 36 1820) (.one 64 1755)) (.one 207 1795)))) (.pair .empty (.pair (.one 463 1761) (.one 519 1735))))) (.pair (.one 1437 1791) (.pair (.pair .empty (.pair (.one 828 1789) (.pair (.one 239 1765) (.one 31 1780)))) .empty)))
                    (.pair (.pair (.one 2490 1846) (.pair (.one 2981 1885) (.pair (.one 255 1832) (.pair .empty (.pair (.one 6 1784) (.one 342 1822)))))) (.one 8012 1876))))))
            (.pair (.pair (.pair (.pair (.pair (.one 1076 1768) (.pair (.one 4863 1926) (.one 6685 1900)))
                    (.pair (.pair (.pair (.one 1192 1777) (.one 3396 1799)) (.pair (.one 3928 1810) (.one 3822 1830))) (.pair (.pair (.pair (.pair (.one 329 1919) (.one 347 1870)) (.pair (.pair (.one 309 1808) (.one 501 1892)) .empty)) .empty) (.pair (.pair (.pair .empty (.pair (.one 18 1863) (.one 445 1848))) .empty) .empty))))
                  (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 24 1792) (.one 220 1903))) .empty)) (.pair (.pair (.one 330 1778) (.one 1143 1932)) (.pair (.pair (.one 733 1793) (.one 579 1905)) (.pair (.one 947 1805) (.one 268 1819)))))
                      (.pair (.one 3715 1857) (.pair (.one 1242 1907) (.one 930 1849))))
                    (.pair (.pair (.pair (.one 2869 1862) (.one 3038 1802)) (.pair (.pair (.pair (.one 410 1929) (.one 257 1865)) (.one 1104 1921)) .empty)) (.pair (.one 2569 1813) (.pair .empty (.pair (.pair (.pair (.one 232 1964) (.one 377 1785)) .empty) .empty))))))
                (.pair (.pair (.pair (.pair (.pair (.one 139 1965) (.one 1938 1843)) (.one 5901 1890)) (.pair (.pair (.one 272 1803) (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 87 1873) (.one 85 1844)) .empty)) .empty))) .empty))
                    (.pair (.pair .empty (.pair (.one 3733 1918) (.pair (.pair (.one 15 1874) (.one 288 1871)) .empty))) (.pair (.one 4404 1748) (.one 3390 1902))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 936 1783) (.one 794 1912)) .empty) .empty) (.pair (.pair (.one 753 1806) (.one 528 1889)) (.one 4001 1833)))
                      (.pair (.pair (.one 2300 1904) (.pair (.one 1239 2009) (.one 1202 1952))) (.pair (.one 2532 1884) (.pair (.one 655 1883) (.one 189 1835)))))
                    (.pair (.pair (.pair (.one 1012 1906) (.pair .empty (.pair (.one 146 1854) (.one 447 1866)))) (.pair .empty (.pair (.pair (.one 572 1899) (.one 1000 1878)) .empty)))
                      (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 107 1888) (.one 107 1860))))) .empty) (.one 380 1981)) (.pair (.pair (.one 1098 1956) (.one 497 1931)) (.one 3360 1917)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 1973 1859) (.pair (.one 777 1887) (.pair (.pair (.one 112 1840) (.one 367 1868)) .empty))) (.pair .empty (.pair (.one 773 1961) (.pair (.pair (.one 98 1875) (.one 189 1879)) (.one 10 1933)))))
                      (.pair (.pair (.one 2572 1911) (.one 1296 1909)) (.pair (.one 228 1894) (.one 492 1818))))
                    (.pair (.pair (.one 1920 1958) (.pair (.pair (.one 591 1880) (.one 205 1821)) (.one 3505 1853))) (.pair (.pair .empty (.pair (.one 66 1891) (.one 235 1867))) .empty)))
                  (.pair (.pair (.pair (.pair (.one 1480 1856) (.one 1169 1881)) (.one 928 1898)) (.pair (.pair (.one 3129 1995) (.one 1938 1944)) (.pair (.pair (.one 1301 1976) (.one 1954 1992)) (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 19 1858) (.one 83 1998)) .empty)) .empty)))))
                    (.pair (.pair (.pair (.one 411 1815) (.one 3880 1937)) (.pair (.one 2228 1997) (.pair (.one 982 1797) (.one 126 1971)))) (.one 8990 1942))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 903 1996) (.one 911 2011)) .empty) (.one 51 1915)) (.pair .empty (.pair .empty (.pair (.one 982 1861) (.one 778 1896))))) (.pair (.one 366 1967) (.pair (.one 1277 1920) (.one 220 1882))))
                    (.pair (.pair (.one 1934 2027) (.one 1110 1817)) (.pair (.one 7907 1973) (.pair (.pair .empty (.pair (.one 922 1955) (.one 130 1851))) (.pair (.pair (.one 851 2047) (.one 189 1999)) .empty)))))
                  (.pair (.pair (.pair (.pair (.pair (.one 1650 1895) (.pair (.one 544 1934) (.pair (.pair (.pair .empty (.pair (.one 15 1850) (.one 47 1936))) .empty) .empty))) .empty) (.pair (.pair .empty (.pair .empty (.pair (.one 92 1928) (.one 363 1954)))) (.one 2890 1951)))
                      (.pair (.pair (.pair (.one 197 2012) (.one 83 1877)) (.one 727 1916)) (.one 2459 1963)))
                    (.pair (.pair .empty (.pair (.one 3888 2006) (.pair (.pair (.one 960 1925) (.one 323 2014)) (.one 1120 2051)))) (.pair (.pair (.pair .empty (.pair (.one 303 1886) (.one 876 2022))) (.one 2258 1972)) (.pair .empty (.pair (.one 583 1985) (.one 667 1974))))))))))))
      (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 12 1901) (.one 325 2042))) .empty) (.pair (.one 1696 1970) (.one 1755 1910))) (.one 4933 1864)) (.pair (.pair .empty (.pair (.pair (.one 390 1913) (.pair (.one 61 1897) (.one 33 1949))) .empty)) (.one 1853 2073)))
                    (.pair (.pair (.pair (.one 1764 1908) (.one 3037 1988)) (.one 5531 2008)) (.pair (.one 5437 2001) (.pair (.one 2813 1943) (.pair (.one 21 1872) (.one 1686 2030))))))
                  (.pair (.pair (.pair (.pair (.pair (.one 359 1975) (.one 1835 1966)) .empty) (.one 5281 1923)) (.pair (.one 2562 2013) (.pair (.one 674 1935) (.pair (.pair (.one 613 1940) (.one 169 2057)) .empty))))
                    (.pair (.pair .empty (.pair (.one 2403 1962) (.pair (.pair (.pair (.one 401 2059) (.one 51 1941)) (.pair .empty (.pair (.pair (.one 108 1957) (.one 52 2082)) .empty))) (.one 1650 1969)))) (.pair (.one 7709 2003) (.one 4001 2025)))))
                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 1236 2087) (.pair .empty (.pair (.one 47 2039) (.one 397 2000))))) (.pair (.pair (.one 179 1938) (.one 1328 2035)) (.pair .empty (.pair (.pair (.one 390 1978) (.one 326 1922)) .empty)))) (.pair (.pair (.pair (.pair (.one 754 1953) (.one 253 2043)) (.one 734 2018)) .empty) .empty))
                    (.pair (.pair (.pair (.one 292 1927) (.pair (.one 2 1950) (.one 1351 1914))) (.pair (.pair (.one 1469 1991) (.one 413 1984)) (.pair (.one 443 1986) (.one 636 2004))))
                      (.pair (.pair (.pair .empty (.pair (.one 358 1948) (.pair (.pair (.one 63 2124) (.one 0 1989)) .empty))) .empty) (.pair (.pair .empty (.pair (.one 302 1979) (.pair (.one 423 1939) (.one 64 2002)))) (.one 3321 1946)))))
                  (.pair (.pair (.pair (.one 304 1987) (.pair (.pair (.pair (.one 246 1982) (.one 473 1930)) .empty) .empty)) (.pair (.pair (.one 1467 2058) (.one 3370 2007)) (.one 4233 1983)))
                    (.pair (.pair (.one 7439 2037) (.one 7536 1924)) (.pair (.pair (.pair (.one 1487 2024) (.one 1622 2021)) (.one 327 2031)) .empty)))))
              (.pair (.pair (.pair (.pair (.one 5775 2048) (.pair .empty (.pair (.one 1780 1945) (.pair .empty (.pair .empty (.pair (.one 385 1994) (.one 30 1947)))))))
                    (.pair (.pair (.one 3117 2111) (.pair .empty (.pair (.one 1102 2104) (.one 1191 2040)))) (.pair (.pair (.one 2709 2038) (.one 974 2050)) (.pair (.one 492 1960) (.one 289 1968)))))
                  (.pair (.pair (.pair .empty (.pair (.one 3295 2023) (.one 2543 2020))) (.pair (.one 171 2034) (.pair (.pair (.one 1327 2053) (.one 1686 2074)) (.pair (.one 1546 2015) (.pair (.one 669 2120) (.one 132 2083))))))
                    (.pair (.pair (.one 668 2055) (.pair .empty (.pair .empty (.pair (.pair (.pair (.pair (.one 7 2044) (.one 102 2026)) .empty) .empty) .empty)))) .empty)))
                (.pair (.pair (.pair (.one 10225 2019) (.pair (.pair (.one 3313 2152) (.pair (.one 777 2066) (.one 115 1980))) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 171 2134) (.one 199 1977))))) .empty)))
                    (.pair (.pair (.pair .empty (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 15 2077) (.one 19 2122)))) .empty) .empty) .empty) .empty)) (.pair (.pair .empty (.pair (.pair (.one 67 1959) (.one 267 2065)) (.one 844 2049))) (.one 3021 2091)))
                      (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 306 2010) (.one 37 2005)) (.one 514 1993)))) (.pair (.one 2991 2096) (.one 3944 2056)))))
                  (.pair (.pair (.one 101 2189) (.pair .empty (.pair (.one 3442 2078) (.one 1505 2080)))) (.pair (.pair (.pair (.one 1218 2060) (.one 377 2115)) (.pair (.one 635 2046) (.one 2157 2133))) (.pair (.one 3310 2016) (.pair .empty (.pair .empty (.pair (.one 730 2090) (.one 826 2029))))))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.one 133 2032) (.one 5215 2063)) (.pair (.pair (.one 3641 2187) (.pair (.one 1565 2052) (.pair (.one 85 2191) (.one 312 2088)))) .empty))
                    (.pair (.pair (.pair (.one 3140 2112) (.one 1769 2106)) (.pair (.one 3901 2126) (.one 1780 2171))) (.pair (.pair .empty (.pair (.one 272 2137) (.one 606 2165))) (.pair .empty (.pair (.one 1613 2085) (.one 822 2071))))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 773 2079) (.one 259 2068)) .empty) (.pair .empty (.pair (.pair (.one 368 2101) (.one 329 2119)) .empty))) (.pair (.one 3577 2045) (.pair (.one 1036 2069) (.pair (.one 634 2064) (.one 746 2100)))))
                      (.pair .empty (.pair (.one 1595 2089) (.pair (.one 1013 2099) (.one 1797 2198)))))
                    (.pair (.pair (.one 806 2036) (.pair (.pair (.pair (.pair .empty (.pair (.one 245 2028) (.one 233 2117))) .empty) (.one 1892 2114)) (.one 2582 2125))) (.pair (.pair (.one 2634 2128) (.one 1914 2033)) (.pair (.pair (.pair (.one 196 2149) (.one 729 2131)) .empty) (.one 1275 2138))))))
                (.pair (.pair (.pair (.pair (.pair (.one 1273 1990) (.one 3131 2148)) (.pair (.one 2650 2129) (.one 2963 2103))) (.pair .empty (.pair (.one 1312 2061) (.one 30 2062))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 94 2118) (.one 186 2070)) .empty) (.one 809 2081)) (.one 3973 2067)) (.one 10 2094)) (.pair (.pair (.one 3217 2132) (.one 2146 2141)) (.pair .empty (.pair .empty (.pair (.pair (.one 130 2172) (.one 417 2102)) .empty))))))
                  (.pair (.pair (.pair (.one 2315 2092) (.pair (.pair (.one 22 2127) (.one 575 2095)) .empty)) (.pair (.pair .empty (.pair (.pair (.one 121 2139) (.one 699 2097)) .empty)) (.pair (.one 1570 2072) (.pair (.one 1108 2109) (.one 391 2223)))))
                    (.pair (.pair (.pair (.one 1535 2041) (.pair (.one 455 2186) (.one 479 2143))) (.pair (.pair (.pair (.one 17 2153) (.one 794 2151)) .empty) (.pair .empty (.pair (.one 325 2252) (.one 232 2098)))))
                      (.pair (.pair (.pair (.one 189 2147) (.one 743 2215)) (.pair (.one 53 2054) (.one 1731 2164))) (.one 6770 2108))))))
              (.pair (.pair (.pair (.pair (.pair (.one 7337 2158) (.one 6403 2107)) (.one 9859 2166)) (.pair (.one 6338 2123) (.pair (.one 5691 2204) (.pair (.one 573 2086) (.one 1916 2084)))))
                  (.pair (.pair (.pair .empty (.pair (.pair (.one 1175 2110) (.pair (.one 874 2017) (.one 686 2326))) .empty)) (.pair (.pair (.pair (.one 1381 2220) (.one 1907 2218)) .empty) (.one 3493 2168)))
                    (.pair (.pair (.one 3265 2116) (.pair (.one 3067 2231) (.pair (.one 1220 2236) (.one 1499 2145)))) (.pair (.pair (.one 3053 2167) (.pair (.one 1606 2205) (.pair (.one 976 2160) (.one 33 2174)))) (.one 1039 2197)))))
                (.pair (.pair (.pair (.pair (.one 6571 2135) (.pair (.one 612 2157) (.one 1130 2201))) (.pair (.one 4948 2216) (.pair .empty (.pair (.pair (.one 998 2229) (.one 466 2076)) .empty))))
                    (.pair (.pair (.pair (.one 3302 2182) (.pair .empty (.pair (.one 369 2184) (.one 657 2093)))) (.pair (.one 3533 2161) (.pair .empty (.pair (.pair (.one 15 2156) (.one 314 2142)) .empty)))) (.pair (.pair (.one 370 2185) (.one 2144 2150)) (.one 3852 2075))))
                  (.pair (.pair (.pair .empty (.pair (.one 1004 2200) (.one 2612 2194))) (.pair (.pair (.one 3650 2213) (.pair (.one 1584 2314) (.one 354 2224))) .empty)) (.pair (.pair .empty (.pair .empty (.pair (.pair (.pair (.one 163 2146) (.one 269 2121)) .empty) .empty))) (.pair (.pair .empty (.pair (.one 1005 2228) (.one 165 2105))) .empty)))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 3079 2162) (.one 399 2176)) .empty) (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 99 2273) (.one 43 2293))) .empty)) .empty) (.one 761 2221)) (.pair (.pair (.pair (.pair (.one 369 2225) (.one 370 2322)) .empty) .empty) .empty))) (.pair (.one 456 2271) (.pair (.one 2709 2214) (.one 7945 2331))))
                  (.pair (.pair (.pair (.pair (.one 581 2305) (.pair (.pair (.one 925 2130) (.one 718 2193)) (.one 1194 2170))) (.pair (.pair .empty (.pair (.one 967 2257) (.one 975 2269))) (.one 2746 2226))) (.pair (.pair .empty (.pair (.one 1703 2154) (.one 1248 2242))) (.one 3776 2267)))
                    (.pair (.pair (.pair (.pair .empty (.pair (.pair (.pair (.pair (.one 53 2180) (.one 116 2238)) (.one 230 2244)) .empty) .empty)) (.pair (.pair .empty (.pair (.pair (.pair (.pair .empty (.pair (.one 6 2289) (.one 22 2181))) .empty) (.one 111 2359)) .empty)) (.one 850 2233))) (.one 2169 2140))
                      (.pair (.pair (.one 2750 2190) (.one 1260 2177)) (.one 7987 2159)))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 273 2113) (.one 265 2290)) .empty) .empty) (.pair .empty (.pair (.one 412 2261) (.one 348 2144)))) (.pair (.pair .empty (.pair (.one 579 2136) (.one 531 2219))) .empty)) .empty)
                    (.pair (.pair (.pair (.pair (.one 630 2178) (.one 1505 2309)) (.one 4028 2352)) (.pair (.one 1947 2199) (.pair .empty (.pair (.one 98 2155) (.one 981 2272))))) (.pair (.one 6828 2209) (.one 5664 2343))))
                  (.pair (.pair (.one 8831 2173) (.pair (.pair (.pair .empty (.pair (.pair (.one 388 2424) (.one 424 2203)) .empty)) .empty) (.pair (.one 781 2207) (.one 2579 2179)))) (.pair (.pair (.one 5067 2329) (.one 2226 2163)) (.pair .empty (.pair (.one 761 2420) (.one 1580 2195)))))))
              (.pair (.pair (.pair (.pair (.pair (.one 6788 2234) (.one 6645 2175)) (.pair (.pair .empty (.pair (.pair (.one 920 2270) (.one 462 2192)) .empty)) (.pair .empty (.pair (.one 1701 2263) (.one 1414 2206)))))
                    (.pair (.pair (.one 3174 2243) (.pair .empty (.pair (.pair (.pair (.one 478 2358) (.one 30 2211)) (.one 400 2279)) .empty))) (.pair (.one 86 2210) (.pair (.pair .empty (.pair .empty (.pair (.one 430 2297) (.one 156 2241)))) (.pair .empty (.pair (.one 950 2169) (.one 402 2301)))))))
                  (.pair (.pair (.pair (.pair (.one 2054 2248) (.one 1228 2246)) (.pair (.pair (.one 2012 2299) (.one 1271 2341)) (.pair (.one 80 2183) (.one 1858 2280)))) (.pair .empty (.pair .empty (.pair (.pair (.pair (.one 382 2262) (.one 168 2370)) .empty) .empty))))
                    (.pair (.pair (.one 5551 2260) (.pair (.pair .empty (.pair (.one 687 2264) (.one 734 2388))) (.pair (.one 1646 2208) (.one 890 2268)))) (.pair (.pair (.one 909 2307) (.pair (.pair (.one 282 2285) (.one 429 2335)) (.one 972 2291))) (.one 951 2256)))))
                (.pair (.pair (.pair (.pair (.one 401 2277) (.one 5313 2217)) (.pair (.pair (.one 917 2222) (.pair .empty (.pair (.pair .empty (.pair (.one 114 2429) (.pair .empty (.pair (.one 30 2196) (.one 22 2278))))) (.one 925 2275)))) (.pair (.pair (.one 1822 2258) (.one 1 2288)) .empty)))
                    (.pair (.pair (.pair (.one 2132 2316) (.pair (.pair .empty (.pair (.one 23 2374) (.one 500 2274))) .empty)) (.one 6144 2202)) (.pair (.one 4196 2365) (.one 3448 2324))))
                  (.pair (.pair (.pair (.one 5918 2313) (.pair (.one 1236 2235) (.one 3428 2230))) (.pair (.one 2597 2239) (.pair (.pair (.one 418 2286) (.one 1812 2284)) .empty)))
                    (.pair (.pair (.pair (.one 2990 2346) (.one 3548 2281)) .empty) (.pair (.one 1582 2304) (.pair (.pair (.one 1324 2250) (.one 889 2334)) .empty)))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.one 7511 2302) (.one 438 2240)) (.pair .empty (.pair .empty (.pair (.one 1503 2308) (.one 548 2254)))))
                    (.pair (.pair (.pair .empty (.pair (.pair (.one 606 2336) (.one 627 2287)) .empty)) (.pair (.pair (.one 864 2212) (.one 977 2356)) (.one 2446 2188)))
                      (.pair (.pair (.pair (.one 314 2319) (.one 875 2247)) (.pair (.pair .empty (.pair .empty (.pair (.one 137 2325) (.one 200 2283)))) (.pair (.one 938 2389) (.one 95 2367)))) (.pair (.one 896 2340) (.one 1754 2317)))))
                  (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 1352 2390) (.pair (.one 897 2296) (.one 629 2315))))) (.pair (.pair (.one 3820 2497) (.one 1759 2237)) (.pair (.pair (.one 763 2232) (.pair (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 23 2227) (.one 31 2348))) .empty))) .empty)) (.one 916 2330))))
                    (.pair (.pair (.pair (.pair (.pair (.pair (.one 343 2245) (.one 325 2265)) .empty) .empty) (.one 2187 2266)) .empty) (.one 4347 2391))))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 505 2402) (.one 635 2298)) (.pair .empty (.pair (.one 17 2393) (.one 450 2364)))) (.one 6592 2294)) (.pair (.pair (.one 962 2282) (.pair (.pair (.one 962 2432) (.one 538 2249)) .empty)) (.one 2440 2332)))
                    (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.pair (.pair (.pair (.one 28 2344) (.one 16 2412)) .empty) (.one 116 2371)) .empty) .empty))) (.pair .empty (.pair .empty (.pair (.one 105 2253) (.one 277 2251))))) .empty) (.one 3934 2404)))
                  (.pair (.pair (.pair (.one 6327 2383) (.pair (.one 1953 2259) (.pair .empty (.pair (.one 945 2345) (.one 58 2333))))) (.pair (.pair (.one 3934 2355) (.one 3874 2434)) (.pair (.one 2052 2300) (.one 1114 2327))))
                    (.pair (.pair (.one 4802 2321) (.one 4680 2350)) (.pair .empty (.pair (.one 2117 2414) (.one 2760 2351)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 3698 2310) (.one 1992 2373)) (.one 3251 2357)) (.pair (.pair (.one 3041 2425) (.one 1845 2323)) (.pair (.one 1218 2361) (.one 1047 2306))))
                    (.pair (.pair (.pair (.one 3659 2295) (.pair .empty (.pair (.one 428 2463) (.one 425 2339)))) (.pair (.one 2017 2437) (.one 2575 2376))) (.pair (.pair (.one 2232 2255) (.one 952 2328)) (.one 5539 2385))))
                  (.pair (.pair (.pair (.pair (.one 2051 2469) (.one 3839 2342)) (.one 6352 2419)) (.one 6784 2401))
                    (.pair (.pair (.one 3067 2381) (.pair (.one 3594 2337) (.pair (.one 206 2384) (.one 640 2395)))) (.pair (.pair (.pair (.pair (.one 215 2368) (.one 662 2394)) (.pair (.pair (.one 94 2363) (.one 10 2430)) .empty)) .empty) (.pair (.one 3016 2353) (.one 2015 2318))))))
                (.pair (.pair (.pair (.pair (.pair (.one 1530 2276) (.one 2597 2516)) (.one 350 2417)) (.pair (.pair (.pair (.one 721 2303) (.one 1685 2539)) .empty) (.one 5783 2423)))
                    (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.pair (.pair (.one 0 2362) (.one 20 2487)) .empty) .empty)))) .empty) (.pair (.pair (.one 742 2397) (.one 454 2447)) .empty)) (.pair (.one 566 2320) (.one 1934 2292))) (.one 2536 2349)))
                  (.pair (.pair (.pair (.pair (.one 269 2347) (.one 58 2421)) (.one 5952 2472)) (.pair (.one 6057 2456) (.pair (.one 3579 2396) (.one 3327 2369)))) (.pair (.pair (.one 551 2312) (.pair (.pair (.one 87 2382) (.one 242 2413)) .empty)) (.one 3958 2311))))))))
        (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.one 34 2398) (.one 34 2386))) .empty)))) (.one 1574 2467)) (.pair (.one 5445 2537) (.one 1637 2416)))
                    (.pair (.pair (.pair .empty (.pair (.pair (.pair (.one 322 2406) (.one 252 2441)) .empty) (.pair (.one 981 2405) (.one 168 2392)))) (.one 822 2354)) (.pair (.pair (.pair .empty (.pair (.one 246 2438) (.one 613 2446))) (.one 1745 2451)) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 477 2399) (.one 277 2460))))))))
                  (.pair (.pair (.one 11853 2433) (.one 12792 2508))
                    (.pair (.pair (.pair (.pair (.one 290 2442) (.one 620 2377)) (.one 658 2458)) (.pair (.one 952 2477) (.one 1845 2484))) (.pair (.pair (.pair (.one 683 2378) (.one 1497 2403)) (.pair (.one 1177 2550) (.one 790 2418))) .empty))))
                (.pair (.pair (.pair (.pair (.pair (.one 4030 2459) (.one 4010 2379)) (.one 5523 2570)) (.pair (.pair (.one 3248 2440) (.one 577 2499)) (.one 1645 2426)))
                    (.pair (.pair (.one 6671 2387) (.one 7394 2431)) (.pair (.pair (.one 3180 2565) (.one 758 2338)) (.pair (.one 3552 2428) (.pair .empty (.pair .empty (.pair (.one 285 2509) (.one 457 2380))))))))
                  (.pair (.pair (.pair (.pair (.one 2658 2454) (.one 167 2479)) (.pair (.one 1144 2595) (.pair .empty (.pair (.one 396 2575) (.one 1004 2538))))) (.pair (.pair .empty (.pair .empty (.pair (.one 868 2366) (.one 455 2502)))) (.pair .empty (.pair .empty (.pair (.one 844 2488) (.one 817 2526))))))
                    (.pair (.pair (.one 6004 2500) (.one 4885 2411)) (.pair (.pair (.pair (.one 127 2372) (.one 1511 2475)) .empty) (.pair (.pair (.pair (.one 224 2489) (.one 800 2360)) .empty) (.pair (.one 1407 2473) (.one 195 2375))))))))
              (.pair (.pair (.pair (.pair .empty (.pair (.one 2488 2533) (.pair (.one 1170 2494) (.one 1103 2505))))
                    (.pair (.pair (.pair (.one 310 2422) (.one 495 2603)) (.one 2753 2501)) (.pair (.pair (.one 3733 2468) (.one 3497 2436)) (.pair (.pair (.pair (.one 81 2400) (.one 752 2590)) .empty) (.pair (.one 53 2498) (.one 167 2465))))))
                  (.pair (.pair (.pair (.pair (.one 1411 2452) (.pair (.one 581 2408) (.one 845 2602))) (.pair (.pair (.pair (.one 784 2439) (.one 466 2455)) .empty) (.one 3322 2540))) (.one 9660 2492))
                    (.pair (.pair .empty (.pair (.pair (.one 1610 2507) (.one 639 2466)) (.pair (.one 1148 2457) (.one 237 2529)))) (.pair (.one 2555 2527) (.pair (.one 4007 2415) (.pair .empty (.pair (.one 904 2524) (.one 696 2560))))))))
                (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 810 2506) (.pair (.one 268 2470) (.one 248 2474))) .empty)) (.pair (.pair (.one 1129 2510) (.one 103 2410)) (.one 451 2557))))
                    (.pair (.pair .empty (.pair (.one 2237 2448) (.one 2950 2443))) (.pair (.pair (.pair .empty (.pair (.pair (.one 278 2511) (.one 434 2450)) .empty)) (.pair (.one 417 2453) (.one 145 2633))) (.pair (.pair .empty (.pair .empty (.pair (.one 446 2444) (.one 96 2409)))) (.one 747 2577)))))
                  (.pair (.pair (.pair (.pair .empty (.pair (.one 1219 2515) (.one 1314 2518))) (.pair (.one 603 2481) (.pair (.one 740 2485) (.one 470 2464)))) (.pair (.pair (.one 299 2449) (.one 1833 2530)) (.pair .empty (.pair (.one 1253 2579) (.one 58 2549)))))
                    (.pair (.pair (.one 1861 2543) (.pair (.one 1618 2483) (.one 1926 2435))) (.pair (.pair (.one 2544 2594) (.one 2069 2574)) (.pair (.one 3431 2599) (.pair (.one 940 2536) (.one 1999 2636)))))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 1278 2525) (.one 212 2476)) (.one 1522 2512)) (.one 2705 2427)) (.one 14705 2598)) (.pair (.pair (.one 5863 2626) (.pair (.one 1965 2504) (.one 3479 2532))) (.one 5222 2471)))
                  (.pair (.pair (.pair (.one 2729 2558) (.one 3626 2534)) (.pair (.one 7433 2587) (.one 1589 2572))) (.pair (.pair (.one 1891 2522) (.one 7127 2546)) (.pair (.one 3504 2496) (.one 4721 2643)))))
                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 1210 2520) (.one 1075 2482))) (.one 2498 2625)) (.pair (.one 6415 2523) (.pair .empty (.pair .empty (.pair (.one 999 2551) (.one 635 2588))))))
                    (.pair (.pair (.one 5877 2461) (.one 2574 2552)) (.pair (.pair (.one 306 2493) (.one 1665 2559)) (.pair (.pair (.pair .empty (.pair (.one 70 2445) (.one 440 2610))) .empty) (.pair (.one 401 2478) (.one 805 2632))))))
                  (.pair (.pair (.pair (.pair (.one 1043 2519) (.one 2348 2547)) (.pair .empty (.pair (.pair (.pair (.pair (.one 3 2578) (.one 92 2629)) .empty) .empty) .empty))) (.pair (.one 6002 2541) (.pair (.one 3144 2668) (.pair (.pair (.pair (.one 302 2514) (.one 93 2584)) .empty) (.pair (.one 86 2486) (.one 862 2583))))))
                    (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 96 2528) (.one 138 2462)))) (.one 663 2585)) .empty) (.pair (.one 6618 2407) (.pair (.one 3419 2593) (.one 528 2693)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 369 2661) (.one 131 2491)) .empty)) .empty) (.pair (.pair (.one 623 2674) (.one 3443 2544)) .empty)) (.pair (.one 4446 2690) (.pair .empty (.pair (.one 1816 2639) (.pair (.pair (.one 820 2642) (.one 826 2573)) .empty)))))
                  (.pair (.pair (.pair (.pair (.one 3697 2682) (.pair (.pair .empty (.pair .empty (.pair (.one 225 2608) (.one 218 2576)))) (.one 1556 2531))) (.pair (.one 3194 2606) (.one 2942 2569))) (.one 2500 2618))
                    (.pair (.pair (.pair (.one 2903 2545) (.one 88 2580)) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 214 2649) (.one 391 2563)))))) (.one 1621 2656))))
                (.pair (.pair (.pair (.pair .empty (.pair (.one 2561 2684) (.one 2535 2616))) (.pair (.one 1623 2582) (.one 7574 2503))) (.pair (.pair (.pair (.one 2526 2555) (.pair (.one 1030 2480) (.one 714 2589))) (.one 6103 2517)) (.pair .empty (.pair .empty (.pair (.one 834 2620) (.one 877 2614))))))
                  (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 57 2553) (.one 26 2672))) .empty)) .empty) (.pair (.pair .empty (.pair (.one 402 2646) (.one 93 2667))) .empty)) .empty) (.pair (.pair .empty (.pair (.one 1838 2490) (.one 1208 2567))) (.one 7167 2592)))
                    (.pair (.pair (.pair .empty (.pair (.one 382 2658) (.one 1820 2605))) .empty) (.pair (.one 530 2609) (.pair (.pair (.one 848 2586) (.one 1891 2707)) (.one 1370 2653)))))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.one 13063 2663) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 276 2676) (.one 602 2548))))))
                    (.pair (.pair (.pair (.one 1214 2554) (.one 1044 2647)) (.one 4001 2644)) (.pair (.pair (.one 788 2651) (.one 3799 2607)) (.pair (.pair (.one 1164 2637) (.pair (.one 488 2628) (.one 31 2722))) .empty))))
                  (.pair (.pair (.one 3845 2495) (.pair (.pair (.pair (.pair (.one 969 2521) (.one 116 2612)) .empty) (.one 3238 2619)) .empty)) (.pair (.one 2156 2742) (.one 2435 2513))))
                (.pair (.pair (.pair (.one 112 2568) (.one 7560 2571)) (.pair (.pair (.one 323 2596) (.one 5281 2657)) (.pair (.one 7492 2566) (.one 6458 2556))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 970 2631) (.one 532 2744)) .empty) .empty) (.pair .empty (.pair (.one 1589 2727) (.one 964 2670)))) (.pair (.pair (.pair (.one 1208 2675) (.one 1077 2669)) (.one 2402 2677)) (.one 7985 2600)))
                    (.pair (.pair (.one 2715 2807) (.pair (.pair (.one 58 2665) (.pair (.one 391 2680) (.one 664 2624))) (.one 951 2709))) (.pair (.pair (.one 629 2650) (.one 3818 2662)) (.pair (.one 3871 2597) (.one 78 2535)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 3657 2562) (.one 2685 2828)) (.pair (.pair (.one 1633 2721) (.one 1208 2758)) .empty)) (.one 7400 2756)) (.pair (.pair (.pair (.pair (.pair (.one 348 2561) (.one 186 2794)) (.one 808 2542)) (.one 3056 2645)) .empty) (.one 8721 2654)))
                  (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 603 2739) (.one 370 2601)) (.one 1566 2617))) .empty) (.pair (.pair (.pair (.one 397 2704) (.one 1507 2621)) .empty) .empty))
                    (.pair (.one 5994 2611) (.pair (.pair (.pair (.one 1242 2769) (.pair (.one 872 2627) (.one 540 2634))) (.one 1152 2725)) (.one 7485 2687)))))
                (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 1059 2686) (.one 1419 2720))) .empty) (.pair (.pair (.one 4023 2673) (.one 878 2735)) (.pair (.pair (.pair (.one 790 2755) (.one 717 2623)) .empty) (.pair (.one 13 2763) (.one 1567 2638)))))
                    (.pair (.pair .empty (.pair (.pair (.pair (.one 249 2724) (.one 600 2641)) (.pair (.pair (.pair (.one 137 2683) (.one 236 2738)) .empty) .empty)) .empty)) (.pair (.pair (.one 1019 2648) (.one 3344 2757)) (.pair (.pair (.one 1321 2564) (.one 631 2630)) .empty))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.one 908 2761) (.one 76 2692)) .empty) (.one 56 2652)) (.pair (.one 324 2615) (.one 658 2581))) (.pair (.one 3310 2706) (.pair .empty (.pair (.one 1225 2689) (.pair (.one 504 2666) (.one 966 2613))))))
                    (.pair (.pair (.pair (.one 3368 2824) (.pair (.one 373 2777) (.one 606 2681))) (.one 851 2717)) (.pair .empty (.pair (.pair (.pair (.one 173 2640) (.one 205 2622)) (.one 1732 2791)) (.one 17 2719))))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 353 2604) (.one 454 2695))) .empty) (.one 2048 2591)) .empty) (.pair (.one 7788 2760) (.one 7039 2734)))
                    (.pair (.pair (.pair (.pair (.one 60 2781) (.one 855 2745)) (.pair (.one 1049 2770) (.pair (.one 463 2765) (.one 526 2823)))) (.pair (.one 2882 2655) (.one 2941 2710))) (.one 15608 2660)))
                  (.pair (.pair (.pair (.one 4836 2731) (.pair (.pair (.pair (.pair (.pair (.one 108 2782) (.one 141 2845)) .empty) .empty) .empty) (.one 1191 2718))) (.one 10095 2753)) (.pair (.pair (.one 1332 2726) (.pair (.pair (.one 269 2696) (.pair (.one 464 2730) (.one 215 2699))) .empty)) (.one 13380 2664))))
                (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 1763 2817) (.pair (.one 468 2771) (.one 799 2703))) .empty))) (.pair (.one 5640 2701) (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 199 2714) (.one 101 2818))) .empty)) .empty) (.one 3984 2799))))
                  (.pair (.pair (.pair (.pair (.pair (.one 626 2700) (.one 1695 2702)) .empty) .empty) .empty) (.pair (.pair (.pair (.one 1746 2861) (.pair (.pair (.pair (.one 235 2896) (.one 237 2881)) .empty) .empty)) .empty) (.one 8434 2635)))))
              (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 761 2803) (.one 1441 2749))) (.pair (.one 1209 2741) (.one 3092 2767))) (.pair (.pair .empty (.pair .empty (.pair (.one 714 2827) (.one 608 2715)))) (.pair (.one 3397 2685) (.one 945 2713))))
                    (.pair (.pair .empty (.pair (.one 1210 2705) (.one 274 2788))) (.pair (.pair (.pair (.one 806 2688) (.pair (.pair (.one 387 2746) (.one 197 2820)) .empty)) (.one 2111 2750)) (.pair (.one 93 2802) (.one 2881 2783)))))
                  (.pair (.pair (.one 13679 2849) (.pair (.one 7317 2740) (.one 7900 2659))) (.pair (.pair (.one 4875 2759) (.one 7977 2863)) (.pair .empty (.pair (.pair (.one 1370 2853) (.one 680 2732)) .empty)))))
                (.pair (.pair (.pair (.pair (.one 6852 2779) (.pair (.pair .empty (.pair (.one 513 2774) (.one 289 2712))) .empty)) (.pair (.pair .empty (.pair (.one 1743 2944) (.pair (.one 848 2716) (.one 169 2837)))) (.pair (.pair (.one 1016 2874) (.one 105 2691)) (.pair (.pair (.one 325 2775) (.one 491 2694)) .empty))))
                    (.pair (.pair (.pair (.one 217 2678) (.pair (.pair (.pair (.one 36 2751) (.one 368 2729)) .empty) (.one 1521 2762))) .empty) (.pair (.one 5825 2748) (.pair (.pair (.pair (.pair (.pair (.pair (.one 68 2766) (.one 101 2839)) .empty) .empty) .empty) .empty) (.one 3810 2833)))))
                  (.pair (.pair (.pair (.pair (.one 709 2937) (.one 1203 2754)) .empty) (.pair (.pair (.pair .empty (.pair (.one 432 2816) (.one 963 2752))) (.pair (.pair (.one 80 2671) (.pair (.pair (.pair (.one 117 2737) (.one 42 2904)) .empty) .empty)) .empty)) (.pair (.pair (.one 1474 2711) (.one 992 2859)) .empty)))
                    (.pair (.pair (.one 1995 2780) (.one 5802 2813)) (.pair (.one 3163 2865) (.pair (.one 2599 2697) (.pair (.one 1752 2798) (.one 401 2888)))))))))))))
    (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 680 2870) (.one 1298 2844))) (.pair (.one 2852 2858) (.one 2307 2784))) (.pair (.one 2615 2804) (.pair (.one 2417 2785) (.one 514 2826))))
                    (.pair (.pair .empty (.pair (.one 629 2835) (.one 1833 2843))) (.pair (.one 3366 2708) (.pair (.one 3882 2852) (.one 11 2862)))))
                  (.pair (.pair (.one 434 2811) (.pair (.pair (.pair (.pair (.one 771 2792) (.one 765 2880)) .empty) (.one 2326 2814)) (.one 2883 2829))) (.pair (.one 9589 2860) (.pair (.pair (.one 3857 2806) (.one 3616 2793)) .empty))))
                (.pair (.pair (.pair (.one 11845 2698) (.pair (.one 3869 2808) (.one 3476 2812))) (.pair (.pair (.one 6222 2900) (.one 2819 2800)) (.pair .empty (.pair (.pair (.one 596 2736) (.one 461 2856)) (.pair (.one 1679 2967) (.one 279 2764))))))
                  (.pair (.pair (.pair (.one 1867 2819) (.one 2610 2728)) (.pair (.one 6930 2848) (.one 1137 2776))) (.pair (.pair (.pair (.one 253 2787) (.one 2668 2805)) (.one 2976 2992)) (.pair .empty (.pair .empty (.pair .empty (.pair (.one 891 2851) (.one 528 2877)))))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 2924 2867) (.one 4014 2913)) (.pair .empty (.pair (.one 570 2836) (.pair (.one 853 2778) (.one 601 2854))))) (.pair (.one 4847 2961) (.one 4799 2768)))
                    (.pair (.pair (.pair (.pair (.one 1726 2876) (.one 1105 2841)) .empty) .empty) (.pair (.pair (.pair (.pair (.one 218 2891) (.one 881 2895)) .empty) (.one 2323 2915)) (.pair .empty (.pair (.one 1969 2786) (.one 1857 2679))))))
                  (.pair (.pair (.pair (.one 4122 2928) (.one 864 3000)) (.pair (.pair (.one 150 2943) (.one 1058 2733)) .empty)) (.pair (.pair (.pair (.one 1653 3002) (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 38 2842) (.one 61 2723))))) .empty)) (.one 2599 2885)) (.pair (.one 366 2890) (.one 5827 2905)))))
                (.pair (.pair (.pair (.pair (.pair (.one 3329 2969) (.one 1712 2773)) (.one 2845 2809)) (.pair (.pair (.pair (.pair (.one 242 2822) (.one 545 2892)) .empty) .empty) (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 19 2926) (.one 211 2951)) .empty)) .empty))))
                    (.pair (.pair (.one 5850 2873) (.one 5711 2946)) (.pair (.pair (.one 2212 2955) (.pair (.pair (.pair (.one 337 3014) (.one 295 2743)) .empty) .empty)) (.pair (.one 680 2938) (.one 1788 2772)))))
                  (.pair (.pair (.pair .empty (.pair (.one 2823 2850) (.one 2465 2871))) (.pair .empty (.pair (.pair (.one 1025 2878) (.one 1620 2747)) .empty))) (.pair .empty (.pair (.pair (.one 2470 2795) (.one 2804 3027)) .empty))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 393 2801) (.one 545 2825))) .empty) (.pair (.one 3739 3040) (.one 3893 2883))) (.pair (.pair .empty (.pair (.one 1504 3102) (.pair (.one 944 2918) (.one 21 2797)))) .empty))
                    (.pair (.pair (.one 6869 2872) (.pair (.one 1365 2912) (.pair (.pair (.one 589 2909) (.one 666 2958)) .empty))) (.pair (.one 5677 2923) (.pair (.one 3978 2875) (.pair .empty (.pair (.pair (.one 421 2940) (.one 291 2956)) .empty))))))
                  (.pair (.pair .empty (.pair (.one 2763 2974) (.pair (.pair (.one 1179 2840) (.one 1473 2857)) (.one 2083 2868)))) (.pair (.one 8931 2983) (.pair (.pair (.one 2273 2906) (.one 2358 2847)) .empty))))
                (.pair (.pair (.pair (.pair (.one 1931 2950) (.pair (.pair .empty (.pair (.one 258 2834) (.one 240 3074))) .empty)) (.pair (.pair (.one 2729 3095) (.pair (.one 59 2830) (.one 1687 3022))) (.pair (.pair .empty (.pair (.one 105 2979) (.one 98 2831))) (.one 3790 2897))))
                    (.pair (.pair (.pair (.pair (.one 38 2789) (.one 310 2810)) .empty) (.one 7865 3004)) (.pair (.pair (.one 410 2994) (.pair (.pair .empty (.pair (.one 157 2976) (.one 72 3025))) .empty)) .empty)))
                  (.pair (.pair (.pair (.one 2004 2929) (.one 2545 2942)) (.pair (.one 1427 2931) (.pair (.pair (.one 434 2980) (.one 992 2953)) (.one 2811 2864)))) (.pair (.one 7810 2796) (.pair (.pair (.one 3603 2925) (.pair (.one 721 2916) (.one 380 2990))) .empty)))))
              (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.pair (.one 155 2945) (.one 248 2924)) .empty)))) .empty) (.pair (.pair (.one 329 2930) (.one 3712 3015)) .empty))
                    (.pair (.one 14242 3012) (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 213 2970) (.one 227 3020)))) (.pair .empty (.pair (.one 206 3087) (.one 402 2815)))) (.pair .empty (.pair .empty (.pair (.pair (.pair (.one 59 2894) (.one 34 2936)) .empty) .empty)))) (.pair (.pair .empty (.pair (.one 480 3031) (.pair .empty (.pair (.one 13 2866) (.one 111 2893))))) .empty))))
                  (.pair (.pair (.one 557 3046) (.pair (.one 2615 2985) (.pair (.one 3767 3008) (.pair (.one 1336 2882) (.one 1119 2968)))))
                    (.pair (.pair .empty (.pair .empty (.pair (.one 1539 2977) (.one 688 3054)))) (.pair (.pair (.pair .empty (.pair (.one 752 2934) (.one 213 2954))) (.pair (.one 505 2917) (.one 490 2879))) (.one 5579 2986)))))
                (.pair (.pair (.pair (.pair (.one 1669 2838) (.one 6696 2939)) (.pair (.pair (.pair (.one 1467 3017) (.pair (.one 577 3079) (.pair (.one 75 2991) (.one 401 2832)))) (.one 2536 2914)) (.one 7905 3101)))
                    (.pair (.one 13190 2908) (.pair .empty (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 46 2887) (.one 47 2889)) .empty) (.one 138 3009)) (.one 341 2886)) .empty) (.one 959 2907)) .empty))))
                  (.pair (.pair (.pair (.one 3546 2989) (.one 188 3026)) (.pair (.one 4605 2910) (.pair (.pair (.one 707 3032) (.one 1610 2941)) (.pair .empty (.pair .empty (.pair (.one 310 2981) (.pair (.one 16 2846) (.one 105 3098)))))))) (.one 14660 2901))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 1864 2790) (.one 94 2960)) (.pair (.pair (.one 628 3013) (.one 929 2947)) (.one 157 2927))) (.pair (.pair (.one 941 2998) (.pair .empty (.pair .empty (.pair (.one 117 2972) (.one 86 2821))))) (.one 2704 2898)))
                      (.pair (.one 2117 2932) (.pair (.pair (.one 983 3056) (.one 293 3057)) .empty)))
                    (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 56 2971) (.one 175 3003))) .empty) .empty) .empty) (.one 5667 2996)) (.pair (.one 3393 2948) (.pair (.one 2659 3075) (.one 733 3037)))))
                  (.pair (.pair (.pair (.one 7075 3038) (.one 7993 2999)) (.pair .empty (.pair .empty (.pair (.one 1599 3068) (.one 63 3094))))) (.pair (.pair .empty (.pair (.pair (.one 1793 2855) (.one 373 3039)) (.one 2727 2995))) (.pair (.one 2850 2962) (.one 954 2884)))))
                (.pair (.pair (.pair (.one 3253 2973) (.one 11666 3063)) (.pair (.one 9048 3148) (.pair (.pair (.one 1392 2957) (.pair .empty (.pair (.one 429 3108) (.one 441 2869)))) (.pair .empty (.pair (.one 222 2935) (.one 440 2988))))))
                  (.pair (.pair (.pair (.one 7534 2949) (.one 7616 3091)) .empty) (.pair (.pair (.one 5986 2902) (.pair .empty (.pair (.one 1811 3041) (.one 1269 3021)))) (.one 14709 2978)))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 2012 3117) (.one 1526 2922)) .empty) (.pair .empty (.pair .empty (.pair (.one 91 2959) (.one 467 3029))))) (.pair (.pair (.pair (.pair (.one 119 2903) (.pair (.pair (.one 47 3119) (.one 250 2933)) .empty)) .empty) (.one 264 3024)) (.pair (.one 321 2964) (.one 1644 3104))))
                    (.pair (.one 9612 3100) (.one 6141 3081)))
                  (.pair (.pair (.pair (.pair (.one 2738 3016) (.pair (.one 1838 3052) (.one 1171 3184))) .empty) (.pair (.pair (.pair .empty (.pair (.pair (.pair .empty (.pair (.one 44 3156) (.one 3 3139))) .empty) .empty)) .empty) (.one 7408 2921)))
                    (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 403 3136) (.one 209 3036)))) (.one 2846 3152)) (.pair (.one 6717 3061) (.one 3294 2899)))))
                (.pair (.pair (.pair (.pair (.one 3050 3045) (.one 4912 2965)) (.one 14048 3205)) (.pair .empty (.pair .empty (.pair (.one 3917 3168) (.pair (.pair (.pair (.one 4 3070) (.one 450 2997)) .empty) .empty)))))
                  (.pair (.pair (.pair (.one 1432 2987) (.pair .empty (.pair (.pair (.one 632 2963) (.one 759 3194)) .empty))) .empty)
                    (.pair (.pair (.pair (.pair .empty (.pair (.one 214 3140) (.one 915 2952))) (.one 1692 3072)) (.pair (.pair (.one 91 3030) (.one 599 3126)) (.one 2653 2920))) (.pair (.pair (.one 2422 3062) (.one 2645 3005)) .empty))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 958 3019) (.one 905 3010)))) .empty) (.pair (.one 4613 3199) (.one 3069 3176))) (.pair (.one 14756 3105) (.pair (.pair (.one 4013 3055) (.one 3342 2966)) .empty)))
                  (.pair (.pair (.pair (.pair (.one 1321 3244) (.one 2841 2975)) (.pair (.one 3814 3175) (.one 2461 3115))) (.one 3434 2911)) (.pair (.pair (.one 2602 3231) (.one 2910 3028)) (.pair (.one 4961 3043) (.one 538 2993)))))
                (.pair (.pair (.pair (.pair (.one 664 3107) (.pair (.one 3111 3144) (.pair .empty (.pair (.one 157 3001) (.one 995 3033))))) .empty)
                    (.pair .empty (.pair (.pair (.pair (.pair .empty (.pair (.one 356 3064) (.one 167 3042))) (.one 643 3180)) .empty) (.pair (.pair (.pair (.one 269 3174) (.one 451 3103)) (.one 59 3111)) (.one 2302 3069)))))
                  (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair .empty (.pair (.one 273 3066) (.one 355 3058)))) (.one 735 3065))) (.pair (.one 6979 3060) (.one 1336 3007))) (.pair (.one 13341 3125) (.pair (.one 3275 3092) (.one 1977 3097))))))
              (.pair (.pair (.pair (.pair (.one 5502 2919) (.pair .empty (.pair (.one 1832 3211) (.one 1020 3076)))) (.pair (.pair (.one 2224 3011) (.one 6605 3084)) (.one 5116 3006)))
                  (.pair (.pair (.pair .empty (.pair (.one 712 3177) (.one 1784 3023))) (.pair (.pair (.pair (.one 13 3363) (.one 258 3155)) .empty) (.pair .empty (.pair (.pair (.one 287 3196) (.one 580 3106)) (.one 702 3114))))) (.pair (.one 10030 3171) (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 50 3080) (.one 193 3083))) .empty)) .empty) .empty))))
                (.pair (.pair (.pair (.pair (.pair (.one 1136 3293) (.one 2761 3165)) (.pair (.one 164 2984) (.one 1241 3047))) (.pair (.pair .empty (.pair .empty (.pair (.pair .empty (.pair .empty (.pair .empty (.pair .empty (.pair (.one 13 3145) (.one 1 3173)))))) .empty))) .empty)) (.one 22817 3121))
                  (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 0 3215) (.one 506 3233))) (.one 644 3088))) (.pair (.one 2667 3044) (.one 4453 3122)))
                    (.pair (.pair (.pair (.one 2275 3197) (.pair (.one 1093 2982) (.one 1002 3073))) (.one 3546 3078)) (.pair (.pair (.one 242 3220) (.one 3232 3110)) .empty))))))))
        (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 5155 3167) (.pair (.pair (.one 1858 3112) (.one 1062 3181)) (.one 1512 3162))) (.pair (.pair (.one 3225 3249) (.pair (.one 1149 3163) (.pair .empty (.pair (.one 369 3113) (.one 281 3120))))) (.pair (.one 3032 3048) (.one 1959 3159))))
                    (.pair .empty (.pair (.one 5361 3188) (.pair (.pair (.pair (.one 52 3116) (.one 829 3077)) (.one 1816 3198)) (.pair (.one 1155 3071) (.one 904 3153))))))
                  (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.pair (.one 214 3090) (.one 212 3225)) .empty) .empty)) (.one 1362 3201)) .empty) (.pair (.one 1962 3218) (.pair (.one 1923 3241) (.pair (.one 612 3141) (.one 1566 3282)))))
                    (.pair (.pair (.one 5420 3109) (.pair (.pair (.one 1147 3314) (.pair (.one 706 3099) (.one 332 3123))) .empty)) (.pair (.pair (.pair (.one 1137 3127) (.one 383 3260)) (.one 96 3128)) .empty))))
                (.pair (.pair (.pair (.pair (.one 5961 3340) (.one 6207 3034)) (.pair (.one 3408 3086) (.one 3115 3157))) (.pair (.one 7356 3204) (.pair (.pair .empty (.pair (.one 1703 3096) (.one 1997 3050))) (.pair .empty (.pair (.pair (.pair (.one 85 3164) (.one 246 3270)) .empty) .empty)))))
                  (.pair (.pair (.pair (.pair (.one 1803 3217) (.one 1746 3067)) .empty) (.pair .empty (.pair (.pair (.one 1117 3151) (.one 347 3129)) .empty)))
                    (.pair (.pair (.pair (.pair (.one 1243 3275) (.one 1608 3206)) .empty) .empty) (.pair (.pair (.one 3582 3053) (.one 1300 3203)) (.pair (.pair (.pair (.pair (.pair (.one 148 3149) (.one 162 3170)) .empty) .empty) (.one 1343 3093)) .empty))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 565 3051) (.one 1080 3059)) .empty) (.one 1337 3223)) (.pair (.pair (.pair (.pair (.pair (.one 167 3049) (.one 154 3240)) .empty) (.one 682 3182)) (.pair (.one 231 3190) (.one 605 3134))) (.one 1004 3263)))
                    (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 767 3146) (.one 639 3331))) .empty)) (.pair (.pair (.one 2573 3187) (.one 577 3268)) (.pair .empty (.pair (.one 1599 3337) (.one 618 3179))))))
                  (.pair (.pair (.pair (.pair (.one 2497 3193) (.one 2475 3089)) (.one 6789 3410)) (.pair (.one 529 3150) (.pair .empty (.pair (.one 410 3130) (.one 1519 3124)))))
                    (.pair (.pair (.pair (.one 3078 3212) (.one 3771 3133)) .empty) (.pair (.pair (.one 3956 3227) (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 63 3154) (.one 42 3035)) .empty))) .empty)) (.pair (.one 3528 3178) (.pair (.one 1871 3138) (.one 525 3208)))))))
                (.pair (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 428 3135) (.one 388 3230)))) (.pair (.pair (.one 2761 3118) (.one 3061 3183)) (.pair .empty (.pair (.pair (.one 834 3132) (.one 589 3258)) (.one 316 3271))))) (.pair (.one 659 3232) (.pair (.one 7717 3209) (.one 7409 3137))))
                  (.pair (.pair .empty (.pair (.pair (.one 3764 3267) (.one 722 3191)) (.one 1135 3261))) (.pair (.one 8602 3166) (.pair (.pair (.one 3005 3250) (.one 2943 3355)) .empty))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 708 3265) (.one 641 3285)) .empty) .empty) .empty) (.pair (.pair .empty (.pair (.one 369 3269) (.one 758 3257))) (.pair (.one 3792 3186) (.one 520 3376)))) (.pair (.pair (.one 4814 3239) (.pair (.one 1460 3169) (.one 683 3373))) (.one 7412 3161)))
                  (.pair (.pair (.pair (.pair (.pair (.one 49 3298) (.one 960 3256)) .empty) (.one 5571 3018)) (.pair .empty (.pair .empty (.pair (.one 1343 3085) (.one 177 3319)))))
                    (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 183 3288) (.one 420 3332))) .empty) (.one 444 3221)) (.one 3577 3082)) (.pair (.pair (.pair (.pair (.one 749 3370) (.one 491 3237)) .empty) (.pair (.one 8 3299) (.one 1766 3306))) (.one 5336 3273)))))
                (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 1077 3142) (.one 986 3131)) .empty))) (.pair (.pair (.one 6598 3246) (.one 7579 3356)) (.pair (.pair (.pair .empty (.pair (.one 475 3160) (.one 747 3147))) (.one 2820 3412)) (.one 173 3351))))
                  (.pair (.pair (.pair (.pair (.one 253 3185) (.one 3108 3272)) .empty) (.pair (.pair (.one 1176 3259) (.one 35 3358)) (.one 1393 3202))) (.pair (.pair (.one 3339 3403) (.one 172 3349)) (.pair (.one 5308 3235) (.one 4065 3289))))))
              (.pair (.pair (.pair (.pair (.pair (.one 5735 3366) (.one 1028 3398)) (.pair (.one 5858 3280) (.pair .empty (.pair .empty (.pair .empty (.pair (.pair (.pair (.one 19 3300) (.one 49 3158)) .empty) .empty)))))) (.pair (.pair (.pair (.pair (.one 1442 3207) (.one 1301 3234)) (.pair (.pair (.pair (.one 55 3252) (.one 131 3264)) .empty) .empty)) .empty) (.one 1049 3242)))
                  (.pair (.pair (.one 5137 3316) (.pair (.pair .empty (.pair (.pair (.one 345 3393) (.one 351 3236)) .empty)) (.pair (.pair .empty (.pair .empty (.pair (.one 193 3243) (.one 310 3346)))) .empty))) (.pair (.one 8523 3224) (.one 10167 3281))))
                (.pair (.pair (.pair (.pair .empty (.pair (.one 1447 3251) (.one 2310 3352))) (.one 6983 3192)) (.one 12020 3297))
                  (.pair (.pair (.pair (.one 6492 3384) (.pair .empty (.pair (.one 806 3303) (.one 1436 3383)))) (.one 12380 3375))
                    (.pair (.pair (.pair (.one 2333 3277) (.one 601 3473)) (.pair .empty (.pair (.one 2008 3315) (.one 1432 3310)))) (.pair (.pair .empty (.pair .empty (.pair (.one 658 3305) (.one 655 3385)))) (.pair (.pair (.one 1337 3335) (.one 931 3413)) (.one 3605 3172)))))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.one 6074 3296) (.one 8016 3311)) (.pair (.pair (.pair (.pair (.one 1834 3374) (.one 1954 3350)) (.one 2184 3367)) (.one 2471 3402)) (.pair (.one 413 3421) (.pair .empty (.pair (.one 618 3287) (.one 1016 3245))))))
                  (.pair (.pair (.pair .empty (.pair (.one 3657 3279) (.pair (.one 1510 3214) (.one 1900 3320)))) (.pair (.one 698 3426) (.one 4155 3238)))
                    (.pair (.pair (.pair (.one 2412 3210) (.one 1806 3369)) (.one 4638 3312)) (.pair (.one 6349 3276) (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 57 3326) (.one 90 3468))) .empty)) .empty)))))
                (.pair (.pair (.pair (.pair (.pair (.one 2637 3226) (.one 1532 3247)) (.pair (.pair (.one 195 3283) (.one 1483 3396)) .empty)) (.pair (.pair (.pair (.one 805 3330) (.one 1165 3219)) (.pair (.one 84 3189) (.one 1218 3318))) (.one 7392 3255)))
                    (.pair (.one 12979 3437) (.one 5392 3323)))
                  (.pair (.pair (.one 7115 3400) (.pair (.one 7608 3143) (.one 1650 3338))) (.pair (.pair .empty (.pair .empty (.pair (.one 671 3353) (.one 1504 3368)))) .empty))))
              (.pair (.pair (.pair (.pair (.pair (.one 2646 3475) (.pair (.pair (.one 1424 3448) (.one 448 3195)) .empty)) (.pair (.pair (.one 3094 3200) (.one 3228 3266)) (.one 6827 3253)))
                    (.pair (.one 2767 3295) (.pair (.pair (.one 3215 3308) (.one 3749 3290)) (.pair .empty (.pair .empty (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 6 3284) (.one 59 3418)))) .empty) .empty))))))
                  (.pair (.pair (.one 8879 3336) (.pair (.pair (.pair (.pair (.pair (.one 131 3405) (.one 369 3262)) .empty) .empty) .empty) .empty)) (.pair (.pair (.pair (.one 2024 3480) (.one 279 3380)) (.pair (.one 769 3309) (.one 3514 3339))) .empty)))
                (.pair (.pair (.pair (.pair (.pair (.pair (.one 1576 3228) (.pair (.one 240 3345) (.pair (.pair (.one 218 3471) (.one 121 3341)) .empty))) (.pair (.one 774 3499) (.one 604 3539))) (.one 333 3292))
                      (.pair (.one 6353 3450) (.pair (.one 1300 3278) (.pair (.pair (.one 948 3286) (.one 940 3425)) .empty))))
                    (.one 11247 3347))
                  (.pair (.pair (.pair (.pair (.one 2952 3294) (.one 1847 3313)) (.one 6350 3533)) (.pair (.one 281 3307) (.one 3457 3422))) (.pair (.pair (.one 338 3395) (.one 3580 3213)) (.pair (.pair (.pair .empty (.pair (.one 702 3432) (.one 653 3216))) (.one 3900 3248)) .empty))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.pair (.pair .empty (.pair (.one 2 3321) (.one 107 3495))) .empty) .empty)) (.one 1129 3463)) .empty) (.pair (.pair .empty (.pair (.pair (.one 356 3598) (.one 543 3254)) .empty)) .empty))
                    (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair (.one 224 3381) (.one 215 3301)) .empty))) (.one 7522 3302)) (.pair (.pair .empty (.pair (.one 1447 3490) (.one 1497 3362))) (.pair (.pair (.one 526 3464) (.one 965 3342)) .empty))))
                  (.pair (.pair (.pair (.pair (.pair (.one 271 3229) (.one 1141 3365)) .empty) (.one 7944 3430)) (.one 11984 3461)) (.pair (.pair (.pair (.one 2068 3379) (.one 947 3439)) .empty) (.pair .empty (.pair (.one 1983 3343) (.one 1846 3377))))))
                (.pair (.pair (.pair (.one 13099 3414) (.pair (.one 1061 3333) (.pair (.one 159 3524) (.one 3416 3322))))
                    (.pair (.pair (.pair (.one 964 3486) (.one 1608 3625)) (.pair (.pair (.pair .empty (.pair (.one 173 3415) (.one 40 3482))) (.one 461 3433)) .empty)) (.pair .empty (.pair (.one 1220 3408) (.one 763 3487)))))
                  (.pair (.pair (.pair (.pair (.pair (.one 175 3360) (.one 1800 3222)) (.one 1830 3469)) (.one 3893 3459)) (.pair .empty (.pair (.one 1691 3382) (.one 1983 3391)))) (.pair (.one 10061 3445) (.pair .empty (.pair (.one 2041 3371) (.one 3664 3458)))))))
              (.pair (.pair (.pair (.pair (.pair (.pair .empty (.pair (.one 172 3399) (.one 1211 3359))) (.one 7795 3317)) (.pair (.pair (.pair .empty (.pair (.one 421 3453) (.one 127 3535))) (.pair (.one 2014 3387) (.one 1504 3416))) (.pair (.pair .empty (.pair (.pair (.one 267 3456) (.one 428 3394)) .empty)) (.one 2246 3361))))
                    (.pair (.pair (.pair (.one 593 3364) (.pair (.one 1297 3274) (.one 1652 3442))) (.pair (.pair (.one 741 3325) (.one 475 3344)) .empty)) (.pair (.one 6867 3446) (.one 2633 3291))))
                  (.pair (.pair (.one 13945 3564) (.pair (.one 3648 3324) (.one 7899 3567)))
                    (.pair (.pair (.pair .empty (.pair (.pair (.one 20 3427) (.one 781 3604)) (.one 39 3462))) (.one 7923 3348)) (.pair (.pair (.pair (.pair (.one 374 3354) (.one 851 3327)) .empty) (.pair (.pair .empty (.pair (.one 285 3483) (.one 215 3443))) .empty)) .empty))))
                (.pair (.pair (.pair (.pair (.pair (.one 2406 3441) (.one 1000 3474)) .empty) (.pair (.pair (.one 1384 3434) (.one 343 3401)) (.one 1532 3590))) (.pair (.pair (.one 7807 3455) (.one 6874 3357)) .empty))
                  (.pair (.pair (.pair (.pair (.one 3119 3457) (.one 212 3329)) .empty) (.pair (.pair .empty (.pair (.one 11 3506) (.one 1075 3444))) (.one 5053 3419))) (.pair (.pair (.pair (.one 3020 3577) (.one 768 3569)) .empty) (.one 14382 3478)))))))))
      (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 13831 3438) (.pair (.pair (.pair .empty (.pair (.one 669 3406) (.one 751 3536))) .empty) (.one 926 3304))) (.pair (.pair (.one 113 3534) (.pair .empty (.pair (.pair .empty (.pair (.one 499 3522) (.one 241 3509))) (.one 1732 3417)))) (.pair (.pair .empty (.pair (.one 864 3465) (.one 969 3451))) .empty)))
                  (.pair (.pair (.pair (.pair (.one 1308 3547) (.one 593 3511)) (.pair (.pair (.one 1845 3467) (.one 2009 3496)) .empty)) .empty) (.pair (.one 14104 3479) (.pair (.pair (.one 702 3372) (.one 3951 3527)) .empty))))
                (.pair (.pair (.pair (.pair (.pair (.one 1996 3588) (.one 1880 3477)) (.one 5042 3470)) (.pair (.one 4264 3664) (.one 6746 3447))) (.pair (.pair (.one 101 3466) (.one 1544 3682)) (.one 1355 3429)))
                  (.pair (.pair (.one 147 3449) (.pair (.one 4905 3493) (.one 1022 3378))) (.pair (.one 11654 3639) (.pair (.pair (.one 2226 3411) (.one 1646 3574)) (.pair .empty (.pair (.one 1621 3452) (.one 835 3514))))))))
              (.pair (.pair (.pair (.pair (.pair (.one 2934 3431) (.pair (.one 2691 3553) (.one 1900 3497))) (.pair (.pair (.one 3792 3334) (.one 3226 3540)) .empty))
                    (.pair (.pair .empty (.pair .empty (.pair (.one 1015 3510) (.pair (.one 679 3561) (.one 222 3599))))) (.pair (.pair (.pair (.one 774 3628) (.one 673 3545)) (.one 2848 3435)) (.one 5165 3424))))
                  (.pair (.pair (.pair (.pair (.one 1457 3719) (.one 1281 3515)) .empty) (.pair (.pair .empty (.pair (.one 169 3388) (.one 1942 3614))) .empty)) (.pair (.pair (.one 2318 3409) (.pair (.pair (.one 750 3476) (.one 739 3517)) .empty)) (.one 1156 3659))))
                (.pair (.pair (.pair (.one 12213 3404) (.pair (.pair (.one 636 3624) (.pair (.one 1636 3568) (.one 1244 3525))) (.pair (.pair .empty (.pair (.one 263 3637) (.pair .empty (.pair (.one 35 3541) (.one 189 3390))))) (.one 3756 3397)))) (.pair (.one 12159 3584) (.one 1317 3512)))
                  (.pair (.pair (.one 7251 3737) (.pair (.pair (.one 2954 3557) (.one 1852 3519)) (.pair (.pair (.one 680 3589) (.one 135 3488)) (.one 2584 3328)))) (.pair (.one 14036 3454) (.pair (.pair (.one 3974 3420) (.one 3973 3389)) (.one 6451 3560)))))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 1697 3407) (.one 812 3492)) (.one 3469 3611)) (.pair (.pair .empty (.pair (.pair (.one 19 3726) (.one 727 3428)) .empty)) (.pair (.one 3863 3606) (.one 3890 3436)))) (.pair (.pair .empty (.pair (.one 1441 3592) (.one 3758 3578))) (.one 1631 3500)))
                  (.pair (.pair (.pair (.pair (.one 2444 3440) (.one 2846 3508)) .empty) .empty) (.pair (.pair (.pair (.pair .empty (.pair (.pair .empty (.pair (.pair (.one 66 3579) (.one 81 3597)) .empty)) .empty)) .empty) .empty) (.one 24 3505))))
                (.pair (.pair (.one 31997 3556) (.pair (.pair (.pair (.pair (.one 1407 3501) (.one 542 3491)) .empty) .empty) (.pair (.one 6576 3663) (.one 3067 3484))))
                  (.pair (.pair (.one 14939 3648) (.pair (.pair (.one 1206 3555) (.one 776 3638)) .empty)) (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 343 3602) (.one 35 3571)))) (.pair (.one 3801 3617) (.one 819 3616))) (.pair .empty (.pair .empty (.pair (.pair (.one 862 3537) (.one 449 3502)) .empty)))))))
              (.pair (.pair (.pair (.pair (.pair (.one 4310 3386) (.one 2298 3595)) (.pair (.one 4048 3392) (.one 231 3543))) (.pair .empty (.pair (.one 6920 3610) (.one 5297 3494))))
                  (.pair (.pair (.pair .empty (.pair (.one 2090 3532) (.one 857 3550))) (.pair (.pair (.one 3336 3518) (.one 504 3507)) (.one 5933 3565))) (.pair (.one 6419 3549) (.pair (.pair (.one 1952 3489) (.one 3891 3626)) (.one 1728 3575)))))
                (.pair (.pair (.pair (.pair (.one 5095 3423) (.pair (.one 3587 3654) (.one 3279 3548))) (.pair .empty (.pair (.one 729 3528) (.one 2538 3520)))) (.pair (.pair (.pair (.one 1726 3542) (.one 115 3600)) .empty) (.one 12574 3526)))
                  (.pair (.pair .empty (.pair .empty (.pair .empty (.pair (.one 1419 3603) (.one 279 3660))))) (.pair .empty (.pair .empty (.pair (.one 2563 3601) (.one 1116 3689)))))))))
          (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 854 3699) (.one 3487 3675)) (.one 3525 3693)) (.pair (.one 2072 3460) (.pair (.pair .empty (.pair (.one 773 3581) (.one 345 3718))) .empty))) (.one 16215 3558))
                  (.pair (.pair (.pair (.one 5891 3544) (.pair (.one 1728 3485) (.one 3520 3733))) (.pair .empty (.pair .empty (.pair (.one 1203 3576) (.one 1602 3530))))) (.pair (.one 4346 3652) (.pair (.one 7854 3570) (.one 7851 3521)))))
                (.pair (.pair (.pair (.pair (.pair (.one 3357 3707) (.pair .empty (.pair .empty (.pair (.one 17 3608) (.one 248 3572))))) .empty) (.pair (.pair .empty (.pair (.one 265 3596) (.one 389 3580))) (.pair (.pair .empty (.pair (.pair .empty (.pair (.one 192 3554) (.one 130 3620))) .empty)) (.pair (.one 916 3813) (.pair (.one 234 3582) (.one 136 3651))))))
                    (.one 27229 3607))
                  (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 504 3504) (.one 426 3573)) (.one 1728 3771))) (.one 3831 3766)) (.pair (.one 7713 3612) (.pair (.one 1620 3665) (.pair (.pair .empty (.pair (.one 99 3516) (.one 91 3627))) .empty))))
                    (.pair (.one 14120 3566) (.pair (.pair (.pair (.one 914 3636) (.one 593 3684)) (.one 1153 3717)) (.one 2826 3669))))))
              (.pair (.pair (.pair (.pair (.pair (.pair (.one 1221 3650) (.one 1445 3591)) (.pair (.pair (.one 374 3672) (.pair (.one 923 3609) (.one 759 3472))) .empty)) .empty)
                    (.pair (.pair (.pair (.pair (.one 1477 3662) (.one 1688 3708)) .empty) (.pair .empty (.pair .empty (.pair (.pair (.one 211 3764) (.one 447 3538)) .empty)))) (.pair (.pair (.one 3610 3814) (.pair (.pair (.one 14 3634) (.one 247 3649)) .empty)) (.one 5942 3670))))
                  (.pair (.pair (.pair (.one 5418 3668) (.pair (.one 2971 3630) (.one 2178 3802))) (.one 16016 3605)) (.pair (.pair (.one 5070 3632) (.one 7457 3776)) (.pair (.pair (.one 927 3679) (.one 3587 3552)) (.one 5099 3551)))))
                (.pair (.pair (.pair (.pair (.one 4350 3715) (.pair .empty (.pair .empty (.pair (.one 579 3667) (.one 91 3563))))) (.one 8958 3820)) (.pair (.pair (.one 7096 3615) (.pair (.one 2718 3730) (.one 2282 3721))) (.pair (.one 2975 3683) (.one 1232 3768))))
                  (.pair (.pair (.pair (.pair (.one 2572 3613) (.pair (.one 1401 3704) (.one 420 3481))) (.one 1695 3646)) .empty) (.one 5554 3676)))))
            (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 1335 3678) (.one 1070 3559)) (.pair .empty (.pair (.pair (.pair (.one 132 3503) (.one 41 3513)) .empty) .empty))) (.pair (.one 2486 3666) (.one 2224 3701))) (.one 2623 3583))
                    (.pair (.pair (.pair (.one 1521 3762) (.one 3304 3623)) (.pair (.pair (.pair .empty (.pair .empty (.pair (.pair .empty (.pair (.pair (.pair (.one 10 3763) (.one 0 3687)) .empty) .empty)) .empty))) .empty) .empty)) (.pair (.pair (.one 2593 3585) (.one 1507 3746)) (.pair (.one 760 3750) (.one 2998 3594)))))
                  (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.one 46 3716) (.one 44 3742)) .empty) .empty) .empty) .empty) .empty) (.one 2900 3531)) .empty) (.one 10824 3631)) (.pair (.pair (.one 2398 3633) (.pair (.pair (.pair .empty (.pair (.one 256 3529) (.one 193 3498))) .empty) .empty)) (.pair (.one 4520 3700) (.one 1863 3523)))))
                (.pair (.pair (.pair (.pair (.pair (.one 1604 3797) (.one 1192 3799)) .empty) (.one 13747 3703)) (.pair (.pair (.one 4385 3647) (.pair (.one 326 3743) (.one 3805 3643))) (.pair (.pair (.pair (.one 1537 3727) (.one 1752 3593)) .empty) (.pair (.one 2810 3642) (.one 2403 3829)))))
                  (.pair (.pair (.one 1220 3546) (.pair (.pair (.one 398 3656) (.pair (.one 228 3752) (.one 896 3786))) .empty)) (.pair (.one 6781 3832) (.one 2959 3661)))))
              (.pair (.pair (.pair (.pair (.pair (.one 7772 3745) (.one 2019 3681)) .empty) (.pair (.pair (.pair .empty (.pair (.one 1543 3800) (.one 121 3749))) (.one 6120 3587)) (.pair (.one 7346 3586) (.pair (.one 3539 3655) (.one 2736 3677)))))
                  (.pair (.pair (.pair (.pair .empty (.pair (.pair (.one 959 3645) (.one 441 3773)) .empty)) (.pair (.pair .empty (.pair (.pair (.one 70 3658) (.one 357 3729)) .empty)) .empty)) (.pair (.pair (.one 3892 3690) (.one 3961 3714)) .empty)) (.pair (.one 1160 3709) (.pair (.pair .empty (.pair (.one 1127 3697) (.one 547 3767))) (.one 4140 3698)))))
                (.pair (.pair (.pair (.pair (.one 2451 3732) (.pair (.one 2643 3618) (.one 3991 3783))) .empty)
                    (.pair (.pair (.pair (.one 1613 3794) (.one 391 3756)) (.one 5485 3562)) (.pair (.pair (.pair (.one 781 3781) (.one 196 3635)) (.pair (.pair (.one 474 3674) (.one 82 3653)) .empty)) (.one 817 3798))))
                  (.pair (.pair (.pair (.pair (.pair (.one 658 3692) (.one 1294 3835)) (.pair (.pair (.one 467 3753) (.one 474 3685)) .empty)) (.one 1105 3811)) (.one 2661 3757)) (.pair (.pair .empty (.pair .empty (.pair (.one 925 3696) (.one 339 3657)))) .empty)))))))
        (.pair (.pair (.pair (.pair (.pair (.pair (.one 32246 3673) (.pair (.pair (.one 4612 3720) (.pair (.one 179 3825) (.one 361 3761))) (.pair (.one 515 3712) (.one 7852 3780))))
                  (.pair (.pair (.one 9902 3748) (.pair (.pair (.pair (.one 1511 3680) (.one 1835 3644)) .empty) .empty)) (.pair (.one 5939 3621) (.one 14646 3686))))
                (.pair (.pair (.one 20970 3694) (.pair (.pair (.pair (.one 2580 3837) (.one 2535 3782)) (.one 6753 3807)) .empty))
                  (.pair (.pair (.pair (.pair (.one 2296 3769) (.one 1876 3759)) (.pair .empty (.pair (.one 1407 3705) (.one 1975 3754)))) (.pair .empty (.pair (.pair .empty (.pair (.one 730 3827) (.one 473 3774))) .empty))) (.pair (.pair (.one 7032 3772) (.one 6345 3788)) (.one 2780 3787)))))
              (.pair (.pair (.pair (.pair (.pair (.one 5414 3706) (.one 2685 3779)) (.pair .empty (.pair (.one 3204 3695) (.one 1447 3691)))) (.one 25184 3640)) (.pair .empty (.pair (.pair (.one 4401 3760) (.pair (.pair (.one 1063 3834) (.one 508 3740)) .empty)) (.one 8784 3823))))
                (.pair (.pair (.pair (.pair (.pair (.one 3358 3736) (.one 3716 3784)) (.one 5914 3790)) .empty) (.pair (.one 1994 3641) (.pair (.pair (.pair (.pair (.one 57 3751) (.one 324 3809)) .empty) (.one 2450 3710)) .empty))) (.pair (.pair (.one 13024 3775) (.one 4972 3805)) (.one 18008 3688)))))
            (.pair (.pair (.pair (.pair (.one 16057 3818) (.pair (.pair (.one 743 3629) (.one 3140 3792)) (.pair .empty (.pair .empty (.pair (.one 845 3812) (.one 1437 3671)))))) (.pair (.pair (.one 1454 3731) (.one 496 3619)) (.pair .empty (.pair (.pair (.one 3158 3739) (.one 2592 3831)) (.one 4500 3793)))))
                (.pair (.pair (.pair .empty (.pair (.pair (.one 3473 3755) (.one 3117 3791)) (.pair (.one 2550 3821) (.pair (.one 578 3744) (.one 1243 3738))))) (.pair (.one 16052 3817) (.pair (.pair .empty (.pair (.one 1259 3747) (.one 1047 3724))) (.one 776 3810))))
                  (.pair (.pair (.pair (.pair (.one 2883 3741) (.pair (.one 2006 3713) (.one 950 3728))) (.one 39 3725)) (.one 15741 3758)) (.one 23434 3826))))
              (.pair (.pair (.pair .empty (.pair .empty (.pair (.one 3464 3789) (.pair (.one 1726 3778) (.pair (.pair (.one 98 3803) (.one 635 3830)) .empty))))) .empty) (.pair (.pair .empty (.pair (.pair .empty (.pair .empty (.pair (.one 1615 3836) (.one 1918 3796)))) .empty)) (.pair (.one 19395 3785) (.one 7512 3702))))))
          (.pair (.pair (.pair (.pair (.pair (.one 22242 3770) (.pair (.one 3554 3735) (.one 3872 3734))) (.pair (.one 13160 3722) (.one 26720 3765)))
                (.pair (.pair (.one 4582 3622) (.pair (.one 7687 3801) (.one 7016 3824))) (.pair (.pair (.one 7113 3819) (.one 5881 3822)) (.one 16955 3816))))
              (.pair (.pair (.pair (.one 7046 3838) (.one 14247 3815)) .empty) (.pair (.one 57700 3795) (.pair (.one 19966 3777) (.one 13437 3828)))))
            (.pair (.pair (.pair (.one 26243 3723) (.pair (.pair (.pair (.one 4631 3711) (.one 1447 3804)) (.one 15328 3833)) .empty)) (.one 116557 3808)) (.one 258031 3806)))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
theorem checked_data : checked 25 12 16514042 3838 requests := by
  unfold checked
  decide +kernel

theorem initial : ∀ k : ℕ, 0<k → k≤3838 → ∃ n<16514042, 4*n≤9*k^2 ∧ OeisA160324.a n=k :=
  coverage (by decide) (by decide) checked_data

end Counts

/- Passing the target and returning to a missed value. -/
namespace Counts

open OeisA160324

theorem surpass {k : ℕ} (hk : 0<k) : ∃ n<7*k^2, k<a n := by
  by_cases h : 3780≤k
  · obtain ⟨n,l,_,e⟩ := many h
    exact ⟨n,l,e⟩
  by_cases s : k=1
  · subst k
    exact ⟨1,by decide,by decide +kernel⟩
  obtain ⟨n,_,le,e⟩ := initial (k+1) (by omega) (by omega)
  have q : 2≤k := by omega
  exact ⟨n,by nlinarith,by omega⟩

theorem crossing {k : ℕ} (hk : 0<k) :
    ∃ v<7*k^2, k≤a v ∧ ∀ u<v, a u<k := by
  obtain ⟨n,l,e⟩ := surpass hk
  have f : ∃ v, k≤a v := ⟨n,e.le⟩
  exact ⟨Nat.find f,lt_of_le_of_lt (Nat.find_min' f e.le) l,Nat.find_spec f,
    fun _ hu => lt_of_not_ge (Nat.find_min f hu)⟩

theorem return_iff {k : ℕ} (hk : 0<k) :
    (∃ n, a n=k) ↔ (3838<k → ∀ v<7*k^2, (∀ u<v, a u<k) → k<a v →
      ∃ n, v<n ∧ a n=k) := by
  constructor
  · rintro ⟨n,hn⟩ _ v _ below jump
    refine ⟨n,?_,hn⟩
    rcases lt_trichotomy n v with hi|rfl|hi
    · exact False.elim ((below n hi).ne hn)
    · omega
    exact hi
  intro h
  by_cases small : k≤3838
  · obtain ⟨n,_,_,e⟩ := initial k hk small
    exact ⟨n,e⟩
  obtain ⟨v,hv,large,before⟩ := crossing hk
  rcases eq_or_lt_of_le large with hit|jump
  · exact ⟨v,hit.symm⟩
  obtain ⟨n,_,e⟩ := h (by omega) v hv before jump
  exact ⟨n,e⟩

end Counts

/-- When a first crossing jumps over a large prime, that prime occurs later. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3838<p → ∀ v<7*p^2, (∀ u<v, OeisA160324.a u<p) →
    p<OeisA160324.a v → ∃ n, v<n ∧ OeisA160324.a n=p

/-- The corresponding return problem for higher prime powers. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → 2≤e → 3838<p^e → ∀ v<7*(p^e)^2,
    (∀ u<v, OeisA160324.a u<p^e) → p^e<OeisA160324.a v →
      ∃ n, v<n ∧ OeisA160324.a n=p^e

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1.H1 := by
  intro primes powers p e hp he
  apply (Counts.return_iff (pow_pos hp.pos e)).mpr
  by_cases one : e=1
  · subst e
    rw [pow_one]
    exact primes p hp
  exact powers p e hp (by omega)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1
