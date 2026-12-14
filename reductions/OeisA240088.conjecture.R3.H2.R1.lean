import OMAReductions.R_OeisA240088_conjecture_R3

/-!
# Ordinary pentagonal numbers from lower bounds on three-square counts

The question is whether every n is a triangular number plus a square
and an ordinary pentagonal number. The parent reduction by @andrewleber
settles nonsquarefree arguments and supplies the final decoding.

This file reduces the composition step R3.H2 to two lower bounds on
the number r₃(N) of ordered, signed representations of N by three
squares. The same bounds also imply R3.H1 and the entire conjecture,
as shown by the theorem full. No composition hypothesis or assumption
about the angular distribution of the points is needed.

If n fails, normalize the points of norm N = 12n + 2 according to
their residues modulo three. The position of the even coordinate
forces each point into one of three open cones. A reversible walk
by denominator-three reflections gives a sequence of these positions.
Equal sequences of length 2k+1 force the middle points to be congruent
modulo 3^(k+1), then equal if N < 3·9^(k+1). Positive dependencies
between strict linear inequalities exclude 594 words. The resulting
counts and a concatenation bound imply

* r₃(N) ≤ 12·1907 if N < 3·9^15,
* 400(k+1) r₃(N) < 12·3^k if k ≥ 15 and N < 3·9^(k+1).

For n ≤ 10^9 the kernel checks a bitset computation from my PR #287155.
The projection at the start also builds on that work.

The two lower bounds remain hypotheses. The final section states
a second version using Gauss's three-square formula and the class
number estimates in Iwao Kimura, arXiv:2610.21511, Theorem 2 and
the proofs of Proposition 9 and Theorem 10. It verifies the passage
from those inputs, including the numerical constants. See the PR
for the mathematical argument and the status of these references.
-/

namespace OMA.R_OeisA240088_conjecture_R3_H2_R1

/-
# The directed three-square walk

At each point of the sphere there are two reflections with denominator
three. Put the residues in the order 1, -1, 0 and use the normal (1,1,1).
The reverse direction has normal (1,1,-1). After each reflection a cyclic
permutation and a sign on the last coordinate restore the convention.
-/

namespace TriCount

private structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

theorem V.ext {t u : V} (a : t.x=u.x) (b : t.y=u.y) (c : t.z=u.z) : t=u := by
  cases t
  cases u
  simp_all

private def Q (t : V) := t.x^2+t.y^2+t.z^2

private structure Point (N : ℕ) (t : V) : Prop where
  norm : Q t=N
  a : t.x%3=1
  b : t.y%3=2
  c : t.z%3=0

private def sum (t : V) := t.x+t.y+t.z

private def height (t : V) := sum t/3

private def digit (t : V) := (height t%3).toNat

private def rev (t : V) : V := ⟨t.x,t.y,-t.z⟩

private def rotate (i : ℕ) (t : V) : V :=
  if i=0 then t else if i=1 then ⟨t.z,t.x,t.y⟩ else ⟨t.y,t.z,t.x⟩

private def mirror (t : V) : V :=
  ⟨t.x-2*height t,t.y-2*height t,t.z-2*height t⟩

private def step (t : V) := rev (rotate (digit t) (mirror t))

/-- Location of the even coordinate, ordered cyclically as z, x, y. -/
private def Mark (e : ℕ) (t : V) : Prop :=
  if e=0 then t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=0
  else if e=1 then t.x%2=0 ∧ t.y%2=1 ∧ t.z%2=1
  else t.x%2=1 ∧ t.y%2=0 ∧ t.z%2=1

private def color (t : V) : ℕ := if t.z%2=0 then 0 else if t.x%2=0 then 1 else 2

private def after (e i : ℕ) : ℕ := (e+i)%3

variable {t u : V} {N e i : ℕ}

theorem height_eq (a : Point N t) : sum t=3*height t := by
  have := a.a
  have := a.b
  have := a.c
  unfold height sum
  omega

theorem digit_lt (t : V) : digit t<3 := by unfold digit; omega

theorem digit_cases (t : V) : digit t=0 ∨ digit t=1 ∨ digit t=2 := by
  have := digit_lt t
  omega

theorem rev_twice (t : V) : rev (rev t)=t := by simp [rev]

theorem rev_point (a : Point N t) : Point N (rev t) := by
  refine ⟨by simpa [Q,rev] using a.norm,a.a,a.b,?_⟩
  have := a.c
  simp only [rev]
  omega

theorem step_point (a : Point N t) : Point N (step t) := by
  have p : Q (mirror t)=N := by
    have q := height_eq a
    unfold sum at q
    simp only [Q,mirror]
    have w := a.norm
    unfold Q at w
    linear_combination w-4*height t*q
  apply rev_point
  have h := a.a
  have j := a.b
  have k := a.c
  rcases digit_cases t with d|d|d <;> rw [d] <;>
    unfold digit at d <;> constructor
  all_goals norm_num [rotate,mirror,Q] at p ⊢
  all_goals first | linarith only [p] | omega

theorem reverse_height (a : Point N t) : height (rev (step t))= -height t := by
  have s := height_eq a
  rw [step,rev_twice]
  unfold sum at s
  rcases digit_cases t with d|d|d <;> rw [d] <;>
    norm_num [height,sum,rotate,mirror] at s ⊢ <;> omega

theorem inverse (a : Point N t) : step (rev (step t))=rev t := by
  have k := reverse_height a
  have w : digit (rev (step t))=(3-digit t)%3 := by
    rw [digit,k,digit]
    omega
  rw [step,w,mirror,k,step,rev_twice]
  rcases digit_cases t with d|d|d <;> rw [d] <;> apply V.ext <;>
    norm_num [rev,rotate,mirror]

theorem injective (a : Point N t) (b : Point N u) (h : step t=step u) : t=u := by
  have w := inverse a
  rw [h,inverse b] at w
  exact (rev_twice t).symm.trans ((congrArg rev w.symm).trans (rev_twice u))

theorem square4 (x : ℤ) : x^2%4=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with k|k|k|k <;>
    rw [k] <;> omega

theorem marked (a : Point N t) (w : N%4=2) : color t<3 ∧ Mark (color t) t := by
  have h := a.norm
  unfold Q at h
  have i := square4 t.x
  have j := square4 t.y
  have k := square4 t.z
  have cases₂ (x : ℤ) : x%2=0 ∨ x%2=1 := by omega
  rcases cases₂ t.x with a|a <;> rcases cases₂ t.y with b|b <;> rcases cases₂ t.z with c|c <;>
    first | exact False.elim (by omega) | norm_num [color,Mark,a,b,c]

theorem next_mark (h : e<3) (w : Mark e t) : Mark (after e (digit t)) (step t) := by
  rw [step]
  interval_cases e <;> rcases digit_cases t with a|a|a <;> rw [a] <;>
    norm_num [Mark,after,rev,rotate,mirror] at w ⊢ <;> omega

end TriCount

/-
# The three cones forced by a missing ordinary representation

The first two lemmas reproduce the projection from my earlier A240088
sieve. At a normalized point only the parity mark is needed.
-/

namespace TriCount

private def radius (n : ℕ) := 12*n+2

private def Filled (n : ℕ) :=
  ∃ x y z : ℤ, x^2+3*y^2+24*z^2 = 4*(6*(n:ℤ)+1) ∧ x%6=5 ∧ -1≤x

private def Gap (n : ℕ) := ¬ Filled n

theorem mod4 (n : ℕ) : radius n%4=2 := by unfold radius; omega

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

private def Cone (e : ℕ) (t : V) :=
  if e=0 then 0<t.x+t.z ∧ 0<t.x-t.z ∧ 0< -t.y+t.z ∧ 0< -t.y-t.z
  else if e=1 then 0<t.y-t.x ∧ 0<t.x+t.z ∧ 0<t.x-t.z
  else 0<t.y-t.x ∧ 0< -t.y+t.z ∧ 0< -t.y-t.z

variable {n e : ℕ} {t : V}

theorem confined (g : Gap n) (h : Point (radius n) t) (w : Mark e t) : Cone e t := by
  have a := h.a
  have b := h.b
  have c := h.c
  have v : t.x^2+t.y^2+t.z^2=2*(6*(n:ℤ)+1) := by
    have r := h.norm
    unfold Q radius at r
    omega
  have use (x y z : ℤ) (q : x^2+y^2+z^2=t.x^2+t.y^2+t.z^2)
      (u : x%2=1) (j : y%2=1) (k : z%2=0) (l : (x-z)%3=1) : 0<x-z :=
    positive g u j k (q.trans v) l
  unfold Cone
  unfold Mark at w
  by_cases e₀ : e=0
  · rw [if_pos e₀] at w ⊢
    have p := use t.x t.y (-t.z) (by ring) (by omega) (by omega) (by omega) (by omega)
    have q := use t.x t.y t.z rfl (by omega) (by omega) (by omega) (by omega)
    have r := use (-t.y) t.x (-t.z) (by ring) (by omega) (by omega) (by omega) (by omega)
    have s := use (-t.y) t.x t.z (by ring) (by omega) (by omega) (by omega) (by omega)
    omega
  rw [if_neg e₀] at w ⊢
  by_cases e₁ : e=1
  · rw [if_pos e₁] at w ⊢
    have p := use t.y t.z t.x (by ring) (by omega) (by omega) (by omega) (by omega)
    have q := use t.z t.y (-t.x) (by ring) (by omega) (by omega) (by omega) (by omega)
    have r := use (-t.z) t.y (-t.x) (by ring) (by omega) (by omega) (by omega) (by omega)
    omega
  rw [if_neg e₁] at w ⊢
  have p := use (-t.x) t.z (-t.y) (by ring) (by omega) (by omega) (by omega) (by omega)
  have q := use t.z t.x t.y (by ring) (by omega) (by omega) (by omega) (by omega)
  have r := use (-t.z) t.x t.y (by ring) (by omega) (by omega) (by omega) (by omega)
  omega

theorem ordered (h : Cone e t) : |t.z| < |t.x| ∧ |t.z| < |t.y| := by
  simp only [abs_eq_max_neg]
  unfold Cone at h
  split_ifs at h <;> omega

end TriCount

/-
# Recovering one more base-three digit

Compare two walks with identical choices at three adjacent times.
The forward and backward normals give two congruences, and equality
of the two norms gives the third one. Together they improve the
middle congruence by one power of three.
-/

namespace TriCount

private def Near (q : ℤ) (t u : V) :=
  q∣t.x-u.x ∧ q∣t.y-u.y ∧ q∣t.z-u.z

variable {q : ℤ} {N : ℕ} {t u : V}

theorem near_rev (h : Near q (rev t) (rev u)) : Near q t u := by
  have w := h.2.2
  simp only [rev,neg_sub_neg] at w
  exact ⟨h.1,h.2.1,by rw [←neg_sub];exact dvd_neg.mpr w⟩

theorem near_rotate (i : ℕ) (h : Near q (rotate i t) (rotate i u)) : Near q t u := by
  unfold Near rotate at h
  split_ifs at h
  · exact h
  · exact ⟨h.2.1,h.2.2,h.1⟩
  exact ⟨h.2.2,h.1,h.2.1⟩

theorem deeper (a : Point N t) (b : Point N u) (e : digit t=digit u)
    (h : Near q t u) (w : Near q (step t) (step u)) :
    q*3 ∣ sum t-sum u := by
  unfold step at w
  rw [e] at w
  have m := (near_rotate _ (near_rev w)).1
  change q∣t.x-2*height t-(u.x-2*height u) at m
  have d : q∣sum t-sum u := by
    rw [sum,sum,show t.x+t.y+t.z-(u.x+u.y+u.z)=t.x-u.x+(t.y-u.y)+(t.z-u.z) by ring]
    exact dvd_add (dvd_add h.1 h.2.1) h.2.2
  rw [height_eq a,height_eq b] at d ⊢
  have k : q∣height t-height u := by
    rw [show height t-height u=3*height t-3*height u-
      ((t.x-u.x)-(t.x-2*height t-(u.x-2*height u))) by ring]
    exact dvd_sub d (dvd_sub h.1 m)
  rw [←mul_sub,mul_comm q]
  exact mul_dvd_mul_left 3 k

theorem back_digit (a : Point N t) : digit (rev (step t))=(3-digit t)%3 := by
  rw [digit,reverse_height a,digit]
  omega

theorem deepen (a : Point N t) (b : Point N u) (e : digit t=digit u)
    (h : Near q t u) (w : Near q (step t) (step u)) :
    q*3 ∣ sum (rev (step t))-sum (rev (step u)) := by
  have em := congrArg (fun i : ℕ => (3-i)%3) e
  refine deeper (rev_point (step_point a)) (rev_point (step_point b))
    (by rw [back_digit a,back_digit b];exact em) ?_ ?_
  · apply near_rev
    simpa only [rev_twice] using w
  rw [inverse a,inverse b]
  apply near_rev
  simpa only [rev_twice] using h

theorem orthogonal (a : Point N t) (b : Point N u) (p : q≠0)
    {i j k : ℤ} (x : t.x-u.x=q*i) (y : t.y-u.y=q*j) (z : t.z-u.z=q*k) :
    3 ∣ 2*i+j := by
  have same := a.norm.trans b.norm.symm
  unfold Q at same
  have l : (t.x+u.x)*i+(t.y+u.y)*j+(t.z+u.z)*k=0 := by
    apply mul_left_cancel₀ p
    linear_combination same-(t.x+u.x)*x-(t.y+u.y)*y-(t.z+u.z)*z
  obtain ⟨r,h⟩ : 3∣t.x+u.x-2 := by have := a.a; have := b.a; omega
  obtain ⟨s,f⟩ : 3∣t.y+u.y-1 := by have := a.b; have := b.b; omega
  obtain ⟨m,g⟩ : 3∣t.z+u.z := by have := a.c; have := b.c; omega
  refine ⟨-(r*i+s*j+m*k),?_⟩
  linear_combination l-i*h-j*f-k*g

theorem raise (a : Point N t) (b : Point N u) (p : q≠0)
    (h : Near q t u) (f : q*3∣sum t-sum u) (g : q*3∣sum (rev t)-sum (rev u)) :
    Near (q*3) t u := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,⟨k,z⟩⟩ := h
  obtain ⟨r,l⟩ := f
  obtain ⟨s,m⟩ := g
  have o := orthogonal a b p x y z
  have c : i+j+k=3*r := by
    apply mul_left_cancel₀ p
    unfold sum at l
    linear_combination l-x-y-z
  have d : i+j-k=3*s := by
    apply mul_left_cancel₀ p
    simp only [sum,rev] at m
    linear_combination m-x-y+z
  unfold Near
  rw [x,y,z]
  exact ⟨mul_dvd_mul_left _ (by omega : 3∣i),
    mul_dvd_mul_left _ (by omega : 3∣j), mul_dvd_mul_left _ (by omega : 3∣k)⟩

end TriCount

/-
# The middle point is unique in its box

The zero residue at three is always smallest in absolute value.
The other coordinates have prescribed signs. This allows N up to
three times the square of the odd modulus.
-/

namespace TriCount

variable {N e : ℕ} {t u : V} {q : ℤ}

theorem size_coord (a : Point N t) (g : Cone e t) (pos : 0<q) (w : (N:ℤ)<3*q^2) :
    |t.x|<2*q ∧ |t.y|<2*q ∧ |t.z|<q := by
  have h := a.norm
  unfold Q at h
  have r : t.z^2<t.x^2 := sq_lt_sq.mpr (ordered g).1
  have s : t.z^2<t.y^2 := sq_lt_sq.mpr (ordered g).2
  refine ⟨?_,?_,?_⟩
  · rw [←abs_of_pos (show 0<2*q by omega),←sq_lt_sq]
    nlinarith [sq_nonneg t.y,sq_nonneg t.z]
  · rw [←abs_of_pos (show 0<2*q by omega),←sq_lt_sq]
    nlinarith [sq_nonneg t.x,sq_nonneg t.z]
  rw [←abs_of_pos pos,←sq_lt_sq]
  nlinarith

theorem pin {x y : ℤ} (pos : 0<q) (odd : q%2=1) (m : q∣x-y)
    (a : x%2=y%2) (l : -(2*q)<x-y) (r : x-y<2*q) : x=y := by
  obtain ⟨z,e⟩ := m
  have b : z%2=0 := by
    have w := Int.mul_emod q z 2
    rw [odd] at w
    omega
  have h : -2<z := by nlinarith
  have k : z<2 := by nlinarith
  rw [show z=0 by omega,mul_zero] at e
  omega

theorem unique (a : Point N t) (b : Point N u) (at₁ : Mark e t) (at₂ : Mark e u)
    (g : Cone e t) (f : Cone e u) (pos : 0<q) (odd : q%2=1) (w : (N:ℤ)<3*q^2)
    (r : Near q t u) : t=u := by
  obtain ⟨x,y,z⟩ := size_coord a g pos w
  obtain ⟨i,j,k⟩ := size_coord b f pos w
  simp only [abs_lt] at x y z i j k
  have p : t.x%2=u.x%2 ∧ t.y%2=u.y%2 ∧ t.z%2=u.z%2 := by
    unfold Mark at at₁ at₂
    split_ifs at at₁ at₂ <;> omega
  apply V.ext
  · apply pin pos odd r.1 p.1 <;> unfold Cone at f g <;> split_ifs at f g <;> omega
  · apply pin pos odd r.2.1 p.2.1 <;> unfold Cone at f g <;> split_ifs at f g <;> omega
  exact pin pos odd r.2.2 p.2.2 (by omega) (by omega)

end TriCount

/-
# A finite word distinguishes normalized representations

The two ends of a word supply congruences on either side of
the middle point. We read the word in one direction, then use
injectivity to recover the starting point.
-/

namespace TriCount

private def walk : ℕ → V → V
  | 0, t => t
  | k+1, t => walk k (step t)

private def word : ℕ → V → List ℕ
  | 0, _ => []
  | k+1, t => digit t :: word k (step t)

private def finish : ℕ → List ℕ → ℕ
  | e, [] => e
  | e, i::w => finish (after e i) w

variable {N e k l n : ℕ} {t u : V}

theorem walk_step (k : ℕ) (t : V) : walk k (step t)=step (walk k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (step t)

theorem walk_pt (k : ℕ) (a : Point N t) : Point N (walk k t) := by
  induction k generalizing t with
  | zero => exact a
  | succ k ih => exact ih (step_point a)

theorem walk_inj (k : ℕ) (a : Point N t) (b : Point N u) (h : walk k t=walk k u) :
    t=u := by
  induction k generalizing t u with
  | zero => exact h
  | succ k ih => exact injective a b (ih (step_point a) (step_point b) h)

theorem final_mark (k : ℕ) (h : e<3) (w : Mark e t) :
    Mark (finish e (word k t)) (walk k t) := by
  induction k generalizing t e with
  | zero => exact w
  | succ k ih =>
    exact ih (t:=step t) (e:=after e (digit t))
      (Nat.mod_lt _ (by decide)) (next_mark h w)

theorem final_lt (w : List ℕ) (h : e<3) : finish e w < 3 := by
  induction w generalizing e with
  | nil => exact h
  | cons i w ih => exact ih (e:=after e i) (Nat.mod_lt _ (by decide))

theorem concat (k l : ℕ) (t : V) :
    word (k+l) t = word k t ++ word l (walk k t) := by
  induction k generalizing t with
  | zero => simp [walk,word]
  | succ k ih => rw [Nat.succ_add,word,word,walk,ih,List.cons_append]

theorem shorten (p : k≤l) (h : word l t=word l u) : word k t=word k u := by
  induction k generalizing t u l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [word,word,List.cons.injEq] at h ⊢
      exact ⟨h.1,ih (by omega : k≤l) h.2⟩

theorem take_digit (p : k<l) (h : word l t=word l u) :
    digit (walk k t)=digit (walk k u) := by
  induction k generalizing t u l with
  | zero =>
    cases l with
    | zero => omega
    | succ l => rw [word,word,List.cons.injEq] at h;exact h.1
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [word,word,List.cons.injEq] at h
      exact ih (by omega : k<l) h.2

theorem middle (a : Point N t) (b : Point N u) (h : word (2*k) t=word (2*k) u) :
    Near (3^(k+1)) (walk k t) (walk k u) := by
  induction k generalizing t u with
  | zero =>
    have := a.a
    have := a.b
    have := a.c
    have := b.a
    have := b.b
    have := b.c
    change Near 3 t u
    unfold Near
    omega
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega] at h
    have h₀ := ih a b (shorten (by omega : 2*k≤2*k+1+1) h)
    have f := take_digit (by omega : k<2*k+1+1) h
    have splitword {t u : V} {m : ℕ} (eq : word (m+1) t=word (m+1) u) :
        digit t=digit u ∧ word m (step t)=word m (step u) := by
      rw [word,word,List.cons.injEq] at eq
      exact eq
    have h := splitword h
    have h₁ := ih (step_point a) (step_point b) (shorten (by omega : 2*k≤2*k+1) h.2)
    have g := take_digit (by omega : k<2*k+1) h.2
    have j := splitword h.2
    have h₂ := ih (step_point (step_point a)) (step_point (step_point b)) j.2
    simp only [walk_step] at h₁ h₂ g
    have l := walk_pt k a
    have r := walk_pt k b
    rw [walk,walk,walk_step,walk_step,pow_succ]
    exact raise (step_point l) (step_point r) (by positivity) h₁
      (deeper (step_point l) (step_point r) g h₁ h₂) (deepen l r f h₀ h₁)

theorem separates (g : Gap n) (w : radius n<3*9^(k+1))
    (a : Point (radius n) t) (b : Point (radius n) u)
    (p : e<3) (i : Mark e t) (j : Mark e u) (h : word (2*k) t=word (2*k) u) : t=u := by
  have l := walk_pt k a
  have r := walk_pt k b
  have z := final_mark k p i
  have v := final_mark k p j
  rw [←shorten (by omega : k≤2*k) h] at v
  apply walk_inj k a b
  refine unique l r z v (confined g l z) (confined g r v) (by positivity)
    ?_ ?_ (middle a b h)
  · exact Int.odd_iff.mp ((by decide : Odd (3:ℤ)).pow)
  rw [←pow_mul,mul_comm (k+1),pow_mul,show (3:ℤ)^2=9 by decide]
  exact_mod_cast w

end TriCount

/-
# Reading only the even coordinate

Successive parity marks determine each digit. A string of 2k+1
marks therefore separates the points in the same range.
-/

namespace TriCount

private def marks : ℕ → V → List ℕ
  | 0, _ => []
  | k+1, t => color t :: marks k (step t)

private def diff (a b : ℕ) := (b+3-a)%3

variable {n k : ℕ} {t u : V}

theorem mark_unique {e : ℕ} (h : e<3) (a : Mark e t) : e=color t := by
  interval_cases e <;> norm_num [Mark,color] at a ⊢ <;> split_ifs <;> omega

theorem recover (a : Point (radius n) t) : diff (color t) (color (step t))=digit t := by
  obtain ⟨h,k⟩ := marked a (mod4 n)
  rw [←mark_unique (Nat.mod_lt _ (by decide : 0<3)) (next_mark h k)]
  have := digit_lt t
  unfold diff
  omega

theorem decode (a : Point (radius n) t) (b : Point (radius n) u)
    (h : marks (k+1) t=marks (k+1) u) : word k t=word k u := by
  induction k generalizing t u with
  | zero => rfl
  | succ k ih =>
    have un {x y : V} {l : ℕ} (e : marks (l+1) x=marks (l+1) y) :
        color x=color y ∧ marks l (step x)=marks l (step y) := by
      rw [marks,marks,List.cons.injEq] at e
      exact e
    have j := un h
    rw [word,word,List.cons.injEq]
    refine ⟨?_,ih (step_point a) (step_point b) j.2⟩
    rw [←recover a,←recover b,j.1,(un j.2).1]

theorem distinguishes (g : Gap n) (w : radius n<3*9^(k+1))
    (a : Point (radius n) t) (b : Point (radius n) u)
    (f : marks (2*k+1) t=marks (2*k+1) u) : t=u := by
  have h := marked a (mod4 n)
  have j := (marked b (mod4 n)).2
  have l := decode a b f
  rw [marks,marks,List.cons.injEq] at f
  rw [←f.1] at j
  exact separates g w a b h.1 h.2 j l

theorem concat_trace (k l : ℕ) (t : V) :
    marks (k+l) t=marks k t ++ marks l (walk k t) := by
  induction k generalizing t with
  | zero => simp [walk,marks]
  | succ k ih => rw [Nat.succ_add,marks,marks,walk,ih,List.cons_append]

end TriCount

/-
# Pulling the inequalities back to the first point

At any stage the matrix takes the starting triple to a positive
multiple of the current one. All rows used by the checker are integral.
-/

namespace TriCount

private def V.dot (r t : V) := r.x*t.x+r.y*t.y+r.z*t.z

private def V.add (r t : V) : V := ⟨r.x+t.x,r.y+t.y,r.z+t.z⟩

private def V.sub (r t : V) : V := ⟨r.x-t.x,r.y-t.y,r.z-t.z⟩

private def V.scale (r : V) (p : ℤ) : V := ⟨r.x*p,r.y*p,r.z*p⟩

private structure M where
  a : V
  b : V
  c : V

private def eye : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

private def M.act (A : M) (t : V) : V := ⟨A.a.dot t,A.b.dot t,A.c.dot t⟩

private def M.turn (A : M) (i : ℕ) : M :=
  let s := ((A.a.add A.b).add A.c).scale 2
  let a := (A.a.scale 3).sub s
  let b := (A.b.scale 3).sub s
  let c := (A.c.scale 3).sub s
  if i=0 then ⟨a,b,c.scale (-1)⟩
  else if i=1 then ⟨c,a,b.scale (-1)⟩
  else ⟨b,c,a.scale (-1)⟩

private def wall (e : ℕ) (A : M) :=
  if e=0 then [A.a.add A.c,A.a.sub A.c,(A.b.scale (-1)).add A.c,(A.b.scale (-1)).sub A.c]
  else if e=1 then [A.b.sub A.a,A.a.add A.c,A.a.sub A.c]
  else [A.b.sub A.a,(A.b.scale (-1)).add A.c,(A.b.scale (-1)).sub A.c]

private def Picture (A : M) (t v : V) := ∃ c : ℤ, 0<c ∧ A.act t=v.scale c

private def Light (L : List V) (t : V) := ∀ r ∈ L, 0<r.dot t

theorem dot_add (r s t : V) : (r.add s).dot t=r.dot t+s.dot t := by
  simp only [V.add,V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t=r.dot t-s.dot t := by
  simp only [V.sub,V.dot]; ring

theorem dot_scale (r t : V) (c : ℤ) : (r.scale c).dot t=c*r.dot t := by
  simp only [V.scale,V.dot]; ring

variable {t v : V} {A : M} {N e : ℕ} {L : List V}

theorem start (t : V) : Picture eye t t :=
  ⟨1,by decide,by simp [eye,V.dot,M.act,V.scale]⟩

theorem follow (a : Point N v) (p : Picture A t v) :
    Picture (A.turn (digit v)) t (step v) := by
  obtain ⟨c,h,k⟩ := p
  have q : c*v.x+c*v.y+c*v.z=3*c*height v := by
    have w := height_eq a
    unfold sum at w
    linear_combination c*w
  simp only [M.act,V.scale,V.mk.injEq] at k
  refine ⟨3*c,by positivity,?_⟩
  unfold step
  rcases digit_cases v with i|i|i <;> rw [i] <;> apply V.ext <;>
    norm_num [M.act,M.turn,rev,rotate,mirror,dot_scale,dot_add,dot_sub,k.1,k.2.1,k.2.2] <;>
    simp only [V.scale] <;> linarith only [q]

theorem append_light (l : Light L t) (f : Cone e v) (p : Picture A t v) :
    Light (wall e A ++ L) t := by
  obtain ⟨c,h,k⟩ := p
  simp only [M.act,V.scale,V.mk.injEq] at k
  intro r i
  rcases List.mem_append.mp i with j|j
  · unfold wall at j
    unfold Cone at f
    split_ifs at f j <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j <;>
      rcases j with rfl|rfl|rfl|rfl <;>
      simp only [dot_add,dot_sub,dot_scale,k.1,k.2.1,k.2.2] <;> nlinarith
  exact l r j

end TriCount

/-
# Short forbidden strings

A leaf contains a positive linear dependence between the strict
inequalities already encountered. Each natural number specifies
a position by its low byte and a positive weight in the remaining bits.
No proof of completeness of the search is required.
-/

namespace TriCount

private def zero : V := ⟨0,0,0⟩

private def mix (L : List V) : List ℕ → V
  | [] => zero
  | i::s => ((L.getD (i%256) zero).scale ((i/256:ℕ)+1:ℤ)).add (mix L s)

private def blocks (L : List V) (s : List ℕ) :=
  !s.isEmpty && s.all (fun i => decide (i%256<L.length)) && decide (mix L s=zero)

theorem mix_positive {L : List V} {t : V} (g : Light L t)
    {s : List ℕ} (f : ∀ i ∈ s, i%256<L.length) (a : s≠[]) : 0<(mix L s).dot t := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    have h := f i (by simp)
    have p : 0<(L.getD (i%256) zero).dot t := by
      apply g
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
      exact List.getElem_mem h
    rw [mix,dot_add,dot_scale]
    have k : 0<((i/256:ℕ)+1:ℤ)*(L.getD (i%256) zero).dot t :=
      mul_pos (by positivity) p
    by_cases e : s=[]
    · simpa [e,mix,zero,V.dot] using k
    exact add_pos k (ih (fun _ j => f _ (List.mem_cons_of_mem _ j)) e)

theorem refute {L : List V} {t : V} {s : List ℕ}
    (g : Light L t) (a : blocks L s=true) : False := by
  simp only [blocks,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq] at a
  have v := mix_positive g a.1.2 (by intro r;have := a.1.1;simp [r] at this)
  rw [a.2] at v
  simp [zero,V.dot] at v

private inductive Exclusions where
  | o
  | f (weights : List ℕ)
  | b (x y z : Exclusions)

open Exclusions

private def reject : Exclusions → List ℕ → Bool
  | o, _ => false
  | f _, _ => true
  | b _ _ _, [] => false
  | b x y z, i::w => if i=0 then reject x w else if i=1 then reject y w else reject z w

private def check : Exclusions → ℕ → M → List V → Bool
  | o, _, _, _ => true
  | f s, e, A, L => blocks (wall e A ++ L) s
  | b x y z, e, A, L =>
    let S := wall e A ++ L
    check x 0 (A.turn (diff e 0)) S &&
    check y 1 (A.turn (diff e 1)) S &&
    check z 2 (A.turn (diff e 2)) S

private def valid : Exclusions → Bool
  | b x y z => check x 0 eye [] && check y 1 eye [] && check z 2 eye []
  | _ => false

variable {n : ℕ} {t v : V} {A : M} {L : List V} {T : Exclusions}

theorem transfer (g : Gap n) (a : Point (radius n) v)
    (p : Picture A t v) (l : Light L t)
    (c : check T (color v) A L=true) (k : ℕ) :
    reject T (marks k (step v))=false := by
  induction T generalizing A L v k with
  | o => simp [reject]
  | f s =>
    have r := append_light l (confined g a (marked a (mod4 n)).2) p
    exact (refute r c).elim
  | b x y z ix iy iz =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have r := append_light l (confined g a (marked a (mod4 n)).2) p
      have w := follow a p
      simp only [check,Bool.and_eq_true] at c
      rw [marks,reject]
      rw [←recover a] at w
      have lo := (marked (step_point a) (mod4 n)).1
      split
      · rename_i i
        apply ix (step_point a) w r
        rw [i]
        exact c.1.1
      split
      · rename_i i
        apply iy (step_point a) w r
        rw [i]
        exact c.1.2
      apply iz (step_point a) w r
      rw [show color (step v)=2 by omega]
      exact c.2

theorem survives (h : valid T=true) (g : Gap n) (a : Point (radius n) t) (k : ℕ) :
    reject T (marks k t)=false := by
  cases T with
  | o | f => simp [valid] at h
  | b x y z =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have lo := (marked a (mod4 n)).1
      have l : Light [] t := by simp [Light]
      simp only [valid,Bool.and_eq_true] at h
      rw [marks,reject]
      split
      · apply transfer g a (start t) l
        rw [show color t=0 by assumption]
        exact h.1.1
      split
      · apply transfer g a (start t) l
        rw [show color t=1 by assumption]
        exact h.1.2
      apply transfer g a (start t) l
      rw [show color t=2 by omega]
      exact h.2

end TriCount

/-
# Counting admissible strings

Construct the lists backwards. Each time we prepend a symbol we
check whether the new prefix is forbidden. Tally computes just the
length, without materializing the lists. The growth estimate for
longer strings uses concatenation of two finite covers.
-/

namespace TriCount

private def keep (T : Exclusions) : ℕ → List ℕ → List (List ℕ)
  | 0, w => if reject T w then [] else [w]
  | k+1, w => if reject T w then [] else
      keep T k (0::w) ++ keep T k (1::w) ++ keep T k (2::w)

private def tally (T : Exclusions) : ℕ → List ℕ → ℕ
  | 0, w => if reject T w then 0 else 1
  | k+1, w => if reject T w then 0 else
      tally T k (0::w) + tally T k (1::w) + tally T k (2::w)

variable {T : Exclusions} {n l m a b : ℕ} {t : V}

theorem total (T : Exclusions) (k : ℕ) (w : List ℕ) : (keep T k w).length=tally T k w := by
  induction k generalizing w with
  | zero => rw [keep,tally];split <;> rfl
  | succ k ih =>
    rw [keep,tally]
    split
    · rfl
    simp only [List.length_append,ih]

theorem listed (j : valid T=true) (g : Gap n) (h : Point (radius n) t) (k l : ℕ) :
    marks (k+l) t ∈ keep T k (marks l (walk k t)) := by
  induction k generalizing l with
  | zero =>
    rw [walk,keep,survives j g h,if_neg (by decide : (false=true) → False),Nat.zero_add]
    exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have q := ih (l+1)
    rw [show marks (l+1) (walk k t)=color (walk k t)::marks l (step (walk k t)) by rfl] at q
    have w := walk_pt k h
    rw [keep,survives j g (walk_pt (k+1) h),if_neg (by decide : (false=true) → False),
      walk,walk_step,List.mem_append,List.mem_append,show k+1+l=k+(l+1) by omega]
    have r := (marked w (mod4 n)).1
    rcases (show color (walk k t)=0 ∨ color (walk k t)=1 ∨ color (walk k t)=2 by omega)
      with e|e|e <;> rw [e] at q
    · exact Or.inl (Or.inl q)
    · exact Or.inl (Or.inr q)
    exact Or.inr q

private def Bound (l a : ℕ) :=
  ∃ S : List (List ℕ), S.length≤a ∧
    ∀ n t, Gap n → Point (radius n) t → marks l t ∈ S

theorem finite (h : valid T=true) (s : tally T l []≤a) : Bound l a :=
  ⟨keep T l [],by rw [total];exact s,fun _ _ g p => listed h g p l 0⟩

theorem compose (x : Bound l a) (y : Bound m b) : Bound (l+m) (a*b) := by
  obtain ⟨S,s,h⟩ := x
  obtain ⟨U,u,k⟩ := y
  refine ⟨(S ×ˢ U).map (fun p => p.1++p.2),?_,?_⟩
  · rw [List.length_map,List.length_product]
    exact Nat.mul_le_mul s u
  intro n t g p
  rw [concat_trace]
  exact List.mem_map.mpr ⟨(_, _),List.mem_product.mpr ⟨h _ _ g p,k _ _ g (walk_pt l p)⟩,rfl⟩

end TriCount

/-
# From words back to ordered, signed representations

At norm 12n+2, exactly one coordinate is a multiple of 3. Rotate
it to the end and adjust the signs of the other two coordinates.
Each normalized point therefore accounts for at most twelve triples.
-/

namespace TriCount

private abbrev Triple := ℤ × ℤ × ℤ

private def cyclic (x y z : ℤ) : List Triple := [(x,y,z),(z,x,y),(y,z,x)]

private def orbit (t : V) : List Triple :=
  cyclic t.x t.y t.z ++ cyclic (-t.x) t.y t.z ++
    cyclic t.x (-t.y) t.z ++ cyclic (-t.x) (-t.y) t.z

private def On (N : ℕ) (u : Triple) := u.1^2+u.2.1^2+u.2.2^2=N

variable {n k a : ℕ}

theorem signs {x y z : ℤ} (s : x^2+y^2+z^2=radius n)
    (a : x%3≠0) (b : y%3≠0) (c : z%3=0) :
    ∃ t, Point (radius n) t ∧ ∀ u ∈ cyclic x y z, u ∈ orbit t := by
  rcases (show x%3=1 ∨ (-x)%3=1 by omega) with p|p <;>
    rcases (show y%3=2 ∨ (-y)%3=2 by omega) with r|r
  · refine ⟨⟨x,y,z⟩,⟨s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append]
    tauto
  · refine ⟨⟨x,-y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append,neg_neg]
    tauto
  · refine ⟨⟨-x,y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append,neg_neg]
    tauto
  refine ⟨⟨-x,-y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
  simp only [orbit,List.mem_append,neg_neg]
  tauto

theorem normalize {u : Triple} (s : On (radius n) u) :
    ∃ t, Point (radius n) t ∧ u ∈ orbit t := by
  obtain ⟨x,y,z⟩ := u
  change x^2+y^2+z^2=radius n at s
  have only_one : (x%3≠0 ∧ y%3≠0 ∧ z%3=0) ∨
      (y%3≠0 ∧ z%3≠0 ∧ x%3=0) ∨ (z%3≠0 ∧ x%3≠0 ∧ y%3=0) := by
    have f := OMA.R_OeisA240088_conjecture_R3.square_mod_three x
    have g := OMA.R_OeisA240088_conjecture_R3.square_mod_three y
    have h := OMA.R_OeisA240088_conjecture_R3.square_mod_three z
    unfold radius at s
    split_ifs at f g h <;> omega
  rcases only_one with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · obtain ⟨t,h,w⟩ := signs s a b c
    exact ⟨t,h,w _ (by simp [cyclic])⟩
  · obtain ⟨t,h,w⟩ := signs (n:=n) (by linear_combination s) a b c
    exact ⟨t,h,w _ (by simp [cyclic])⟩
  obtain ⟨t,h,w⟩ := signs (n:=n) (by linear_combination s) a b c
  exact ⟨t,h,w _ (by simp [cyclic])⟩

theorem orbit_size (L : List (List ℕ)) (f : List ℕ → V) :
    (L.flatMap fun w => orbit (f w)).length = 12*L.length := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 12+12*L.length=12*(L.length+1)
    omega

theorem few (g : Gap n) (w : radius n<3*9^(k+1)) (c : Bound (2*k+1) a)
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) : S.card≤12*a := by
  classical
  obtain ⟨L,l,r⟩ := c
  let f := fun v : List ℕ =>
    if h : ∃ t, Point (radius n) t ∧ marks (2*k+1) t=v then h.choose else (⟨0,0,0⟩ : V)
  have eq (t : V) (p : Point (radius n) t) : f (marks (2*k+1) t)=t := by
    have h : ∃ u, Point (radius n) u ∧ marks (2*k+1) u=marks (2*k+1) t := ⟨t,p,rfl⟩
    unfold f
    rw [dif_pos h]
    exact distinguishes g w h.choose_spec.1 p h.choose_spec.2
  let R := L.flatMap (fun v => orbit (f v))
  have sub : S ⊆ R.toFinset := by
    intro u h
    obtain ⟨t,p,q⟩ := normalize (s _ h)
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨_,r n t g p,by rwa [eq t p]⟩
  refine (Finset.card_le_card sub).trans ((List.toFinset_card_le R).trans ?_)
  rw [show R.length=12*L.length from orbit_size L f]
  exact Nat.mul_le_mul_left _ l

end TriCount

/-
# Simultaneous evaluation of the finite bounds

Use one base-2^64 digit for each length. The digit bound is independent
of the certificate, since a length-l word has at most 3^l possibilities.
-/

namespace TriCount

private def base : ℕ := 18446744073709551616

private def collect (T : Exclusions) : ℕ → List ℕ → ℕ
  | 0, w => if reject T w then 0 else 1
  | k+1, w => if reject T w then 0 else
      1 + base*(collect T k (0::w) + collect T k (1::w) + collect T k (2::w))

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | k+1, f => f 0 + base*pack k (fun i => f (i+1))

theorem pack_sum (k : ℕ) (f g : ℕ → ℕ) :
    pack k (fun i => f i + g i)=pack k f + pack k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,pack,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem pack_nothing (k : ℕ) : pack k (fun _ => 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,ih,mul_zero,add_zero]

theorem packed (T : Exclusions) (k : ℕ) (w : List ℕ) :
    collect T k w=pack k (fun i => tally T i w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases h : reject T w
    · have e : (fun i => tally T (i+1) w) = (fun i =>
          tally T i (0::w) + tally T i (1::w) + tally T i (2::w)) := by
        funext i
        simp only [tally,h,Bool.false_eq_true,↓reduceIte]
      rw [collect,pack,e,pack_sum,pack_sum,ih,ih,ih,tally,h]
      rfl
    · have e : (fun i => tally T i w) = (fun _ => 0) := by
        funext i
        cases i <;> simp only [tally,h,↓reduceIte]
      rw [e,pack_nothing,collect,h]
      rfl

theorem gross (T : Exclusions) (k : ℕ) (w : List ℕ) : tally T k w≤3^k := by
  induction k generalizing w with
  | zero => rw [tally,pow_zero]; split <;> omega
  | succ k ih =>
    rw [tally,pow_succ]
    split
    · exact Nat.zero_le _
    have a := ih (0::w)
    have b := ih (1::w)
    have c := ih (2::w)
    omega

theorem unpack {k l : ℕ} (f : ℕ → ℕ) (b : l ≤ k) (h : ∀ i, i ≤ k → f i < base) :
    (pack k f / base^l)%base=f l := by
  induction l generalizing k f with
  | zero =>
    rw [pow_zero,Nat.div_one]
    cases k with
    | zero => exact Nat.mod_eq_of_lt (h 0 (by omega))
    | succ k => rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (fun i => f (i+1)) (by omega) (fun i u => h _ (by omega))

theorem extract {T : Exclusions} {n l a x : ℕ} (h : valid T=true)
    (c : collect T n []=x) (u : 3^n<base) (v : l≤n)
    (b : (x / base^l)%base ≤ a) : Bound l a := by
  rw [← c,packed,unpack _ v] at b
  · exact finite h b
  intro i w
  exact lt_of_le_of_lt ((gross T i []).trans (Nat.pow_le_pow_right (by decide) w)) u

end TriCount

/-
# Certificates for the 594 forbidden prefixes

Generated by certify.py and checked by the kernel. At an internal
node the three subtrees are for the next mark 0, 1 and 2.
-/

namespace TriCount

open Exclusions

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 16384 in
private def rules : Exclusions :=
  (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b o (b o o (b o (b o o
    (b o (b (b o (b o o (b (b o o (b o (b (f [32456640265433856, 4024128021598105089,
    164079721723187973850911, 5862204773767876034606898067562237071]) o o) o)) o o)) o) o o) o)) o)) (b o
    (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b (f [16228320132716800, 12470984812117219330,
    535871178682704660607264, 20054911068153260118392019704818179730]) o o)) o) o o) o)) o o)) o)) o)) o o)
    o o) o o) o o) (b o o (b o (b o o (b o (b (b (f [3730058169088, 23037887304706, 57843179921113103,
    16540369636420283645266536814]) o o) o o) o)) o)) (b o (b o o (b o (b o o (b (b (f [932514542080,
    50765844946689, 109290219058888464, 31426702309198538926006420075]) o o) o o)) o)) o)) o o) o o) o o) o
    o) (b o o (b (f [1362418176, 41953624834, 295148118787, 345818039724285974602]) (b o o (b o (b (b (b (b
    (f [518088976384, 20500661724417, 104143661987650327, 120756547109363143820799583]) o o) o o) o o) o o)
    o)) o)) (b o (b (f [2350757632, 492878337, 6516405125284406, 1212359287734632269]) o (b o (b o o (b (b
    (b (b (f [1406706330055844864, 7768469479011821065474, 326287255209194916964882,
    19219711186549685056365848, 21835966500931211826074150979349858]) o o) o o) o o) o o)) o)) o)) o o) o
    o) o o) o o) (b o o (b (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b o (b o o (b (b o o (b o (b (b (b
    (b (f [331383650288764672, 24635033956002477825, 35455292922871487706535929421,
    3774867715910636326717857192238624395]) o o) o o) o o) o o) o)) o o)) o) o o) o o) o o) o o) o (f
    [180329175040, 5577383679489, 39804044642823, 252101350959004475617370])) o o) o o) o (f [284955136,
    124646872833, 356244059556632, 1712012764560971307086])) o o) (f [557187965743616, 12266332176187906,
    2006988658991233808, 34271421325709112978991, 4245446544664568393444934]) o) o o) o)) o o)) (b o (b (b
    o (b o o (b (b (b (b (b (b (b (b (b (b (b (b o o (b o (b (b o (b o o (b (b (b (b (f
    [337624880847712768, 18423420756790880002, 5831134668919068078870,
    3172394216303533454625325404983072904]) o o) o o) o o) o o)) o) o o) o)) o o) o o) o o) o o) (f
    [180329175040, 5577383679490, 39804044642826, 252101350959004475617367]) o) o o) o o) (f [284955136,
    124646872834, 356244059556629, 1712012764560971307083]) o) o o) o (f [333685119385088,
    5438795636332545, 895697951676775693, 13753461709059681473074, 2267989586847470577933891])) o o)) o) o
    o) o)) o o) o o) o o) o o) (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (f [34567538164480,
    6143731634061825, 44089561075105549, 18781136750713628802612, 2308791973943607320152896]) o (b o (b o o
    (b (b (b (b o (b o o (b o (b o o (b o (b (b o (f [7926345441280, 2345067506011906,
    54978669622510612748218184, 1298228674751747621910042289767]) o) o o) o)) o)) o) o o) o o) o o)) o))
    o)) o o)) o) o o) o)) o o)) (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b (f [345122304,
    58094140162, 627362696202, 28462390100764277571]) (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o
    (b (b o o (f [7926345441280, 2345067506011905, 54978669622510612748218181,
    1298228674751747621910042289770])) o o)) o)) o)) o o) o o) o o) o)) o)) o) o o) o)) o o)) o) o o) o)) o
    o) o o) (b o o (b (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b o (b o o (b (b o o (b o (b (b (b (b
    (b (b (b (b (b (b (b (b (f [337624880847712768, 11595144374271660802, 99191459717158030595139639573357,
    1571691890825840850019757182279906440]) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o))
    (f [101200905984, 8033418805762, 5760529419847299638, 243518728056638272579409]) o)) o) o o) o o) o o)
    o o) o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b (f [280020473344, 115556842361602,
    186629968762626424108, 112311670579296080316574300]) o o)) o) o o) o)) o o)) o) o o) o)) o o) o o) o o)
    o o) (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b (b (b (b (b (b (b o (b o o
    (b (b o o (b o (b (b (f [213431181216546304, 5055110438842800130, 1373924309871245447791229771351,
    628219603363295830239236362376998526]) o o) o o) o)) o o)) o) o o) o o) o o) o o) o o) o o)) o) o o)
    o)) o o)) o) o o) o)) o o)) o) o o) o)) (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b
    (f [22525607424, 7972822892289, 1035301423354204999493, 989297178241869804595807]) o (b o (b o o (b o
    (b o o (b (b (b (b (f [7247228603559172374432971676160, 134397938120992751707523236884226,
    5377097620848623050088942739793688, 9947506009149770382113196707793772464050823029,
    686753069135759172316313962981083681070418438266]) o o) o o) o o) o o)) o)) o)) o o) o o) o o) o o) (b
    o o (b (b o o (b o (b (b o (f [4671494474496, 96351088662274, 94436362232925794863,
    155718750925488455871461982]) o) o o) o)) o o)) o) o o) o o) o o) o o) o o) o o) o o) o (b o (b o o (b
    o (b o o (b (f [194563709558784, 42096344262143746, 402081596854208780, 402319694562306708639541,
    1234528117772893342444602]) (b o o (b o (b (b (b (b o o (b o (b (f [2434715311872, 4197972644097,
    373564357518862, 2268912158631040280557653]) o (b o (b o o (b (b (b (b (f [121473739274496,
    1471952118226690, 44380622070900313123, 924606662675893855770399415914]) (b o o (b o (b o o (b o (b (f
    [403110231844963188214641023367424, 20243302515414761747824269540421377,
    46150037829266092165342244532645524433970, 15493928285897140083388840226843536992865615701,
    1024771387443663601567874073505483200868296041454201]) o o) o)) o)) o) o o) o o) o o)) o)) o)) o o) o
    o) o (f [585149184, 116198065665, 2390715274502942, 69100358189077718594])) o)) o)) o)) o)) o o) (b o o
    (b (b o o (b o (b (b o (b o o (b (b (f [416189184, 31431812097, 125595130658678573,
    126088474908739357249]) o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b o (f
    [173183686539607420364544, 62573034716989842901121794, 510424758791485195617594397213,
    10895411851316533388709154699693562704, 15406233068154305039167112642632701128292]) o)) o) o o) o)) o
    o)) o) o o) o)) o o)) o) o (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b o (f
    [19603678373539840, 372141687539144962, 9200113354896963134770, 5774274466776630219101474059156091]) o)
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) (b o o (b o (b o o (b o (b (b (b (b o o (b
    o (b o o (b o (b o o (b o (b o o (b o (b o o (f [20760621445189632, 15564826026608989185,
    310108278271404892826654, 1152399229031291870050928679948131962])) o)) o)) o)) o)) o o) (b o o (b (b o
    o (b o (b (b o (b o o (b (b (f [148125155764621824, 11340450503423821569, 4531950186069337483050797,
    2102800406286895375690830975309423225]) o o) o o)) o) o (b o (b o o (b (b o o (f [2531194480979234560,
    4990331287536346881, 24999218148983342770716, 95813513321442268371892620987296887])) o o)) o)) o)) o
    o)) o) o (f [6273459875584, 455997656811009, 5360257041372525053747, 286665287666047318320571990])) o))
    o)) o) o o) o (f [20118560512, 40734674433, 209738003484444, 5745186149969085503])) o o)) o)) o)) o o))
    o) o (f [39424, 494337, 93816330, 73466403614])) o)) o)) (b o (b (b o (b o o (b (b (b (b (b (b (b (b (b
    (b (b (b o o (b o (b (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (f [337624880847712768,
    34836016542196454145, 316976693628708318977522375857774, 4573424023592635060770641268424587147]) o o) o
    o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o)) o) o (f [101200905984, 8033418805761,
    5760529419847299639, 243518728056638272579412])) o)) o o) o o) o o) o o) (b o o (b (b o o (b o (b (b o
    (b o o (b (b o o (b o (b (f [280020473344, 20837156384769, 33531288175209910831,
    20970060110840977224926815]) o o) o)) o o)) o) o o) o)) o o)) o) o o) o o) o o) o o) o (b o (b (b o (b
    o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (b (b (b (b (b (b o o (b o (b (b o (b o o (b (b (f
    [42686236243309056, 7546068028207232769, 2048320514176658912335098223700,
    885977287247501205435222525051641729]) o o) o o)) o) o o) o)) o o) o o) o o) o o) o o) o o) o)) o o))
    o) o o) o)) o o)) o) o o) o)) o o)) o) o (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b
    (f [518088976384, 80277630252034, 10460618015462731226694, 9479408984896077975465058]) (b o o (b o (b o
    o (b o (b (b (b (b (f [47270764056789504, 935412002705275905, 22421795440861008919,
    5198173392340111739736840576839293]) o o) o o) o o) o o) o)) o)) o) o o) o o) o o) o o) o (b o (b (b o
    (b o o (b (b o o (f [4671494474496, 96351088662273, 94436362232925794866,
    155718750925488455871461985])) o o)) o) o o) o)) o o) o o) o o) o o) o o) o o) o o) (b o o (b o (b o o
    (b o (b (f [1064196864, 6408428289, 105277701643, 790621947243451965]) o (b o (b o o (b (b (b (b o (b o
    o (b (f [4869430624000, 99452093965570, 5087668931732497, 79411925552086409819523672]) (b o o (b o (b
    (b (b (b (f [6073686963737344, 112575732117500673, 3885379867115320520230,
    65160786182677707420527522353773]) o (b o (b o o (b o (b o o (b (f [16831887689295616,
    6398058488612809474, 93780534341265631948180021, 199908010668430297369610504976575100]) o o)) o)) o)) o
    o) o o) o o) o)) o)) o) o o) o o) (f [585149184, 116198065666, 2390715274502939, 69100358189077718597])
    o)) o)) o)) o)) o) o o) o (b o (b (b o (b o o (b (b o o (b o (b (b (f [416189184, 8479204354,
    28662563186850606, 30602166646596007492]) (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b o o (f
    [40762122590268133398784, 17225433210525451686444801, 150232554981879026506180058656,
    2653016318524489960879450750409932625, 3893101991675166250448889276071893775463])) o)) o o)) o) o o)
    o)) o o)) o) o o) o)) (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b o o (f
    [19603678373539840, 372141687539144961, 9200113354896963134767, 5774274466776630219101474059156094])) o
    o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o (b o (b o o (b o (b o o (b (b (b (b o (b o
    o (b o (b o o (b o (b o o (b o (b o o (b o (f [20760621445189632, 15564826026608989186,
    310108278271404892826651, 1152399229031291870050928679948131965]) o)) o)) o)) o)) o) o o) o (b o (b (b
    o (b o o (b (b o o (b o (b (b (f [33803985520935375748339508224, 820727710827794990381472057346,
    60271286510401346279547826817808942, 18254175717138224339877800932396193153877,
    129094762614653516269191521327501171282861011068]) o o) o o) o)) (b o o (b o (b (b o (f
    [2531194480979234560, 4990331287536346882, 24999218148983342770715,
    95813513321442268371892620987296890]) o) o o) o)) o)) o) o o) o)) (f [6273459875584, 455997656811010,
    5360257041372525053746, 286665287666047318320571993]) o)) o)) o)) o o) (f [20118560512, 40734674434,
    209738003484443, 5745186149969085506]) o) o o) o)) o)) o) o o) o)) (f [39424, 494338, 93816331,
    73466403617]) o)) o)) o)) o o) (b o o (b (b (f [15616, 60417, 642574, 14183189]) o (b o (b (b (b (b (b
    (b (b o o (b o (b (b o (b o o (b (b (f [2017668352, 280202902785, 486378092182060593,
    243071891524079979079]) o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (b (b (b
    (f [177475831132748049311133834723584, 15412214573900348595326935055626497,
    18064024128502500126401261791135761, 1100987926392245157098370897103801485861,
    2894751543797570089613541779903765614358619550199681]) o o) o o) o o) o o) o)) o o)) o) o o) o)) (b o o
    (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b (f [120204691965994240, 36499126610244048129,
    7577560408054691236830273598249577, 4944999935491469327366523645241335423]) o o) o o)) o)) o)) o o) o
    o) o o) o)) o)) o) o o) o)) o o)) o) o o) o)) o o) o o) o o) o o) (b o o (b (b (f [3389952, 38726913,
    316359690, 3570467226409]) o (b o (b (b (f [1960315768576, 21248609394946, 117474820473353,
    1554015795779857, 61938704314513619507]) (b o o (b (b (f [351266304, 14123896833, 37815702034754095,
    1556647838379498045]) o (b o (b (b (f [94449946624, 166349186050, 240565453263251500,
    275419499819364068935]) (b o o (b (b o o (b o (b (b (f [53569378737664, 227103697620994,
    368476255824812169772, 146369214403502660257201755]) (b o o (b (b (f [382059191221504,
    16801691053628673, 1722445780171752850289976399, 286102641651375527312878966885]) o (b o (b (b (f
    [1776783890389504, 14973579939293698, 30600946675092145072684, 11112371667401693895678235080815]) (b o
    o (b (b (f [717404631480335104, 12388133471402855169, 979589638793000117340057915471,
    152046673981848661610683711122704505]) o (b o (b o o (f [7065389594997325312, 86179530866926518273,
    18876220179936760288642435091535, 13559554783662926648997416071488249470])) o)) (f
    [528541713294646680547887684096, 31846185101449425360497930011905, 1865239486131549697797074795184898,
    53047298811632745369557223349402661917, 14432240939904421238645664191644484792896624719220]) o)) o) o
    (f [4048891690464768, 71348083174308609, 1113714193284246728224, 8385967405665083808150134238570])) o))
    (f [223500882814346784512, 34468621331803070392834, 354699190677280992051959069,
    43832092933498262259564504365, 288455213569623421234867688055474272]) o)) o) o (f [3394149021696,
    219997210340097, 4229126788724999200, 15779677152619169029393750])) o)) (f [469643130624,
    6776462827522, 9910971421207492397, 85590360142734400484940]) o)) o) o (f [167288320, 33197853441,
    730952327224864, 5938449292628596034])) o)) (f [143093760, 566558722, 747810392605, 20365052443856440])
    o)) o) o (b o (b o o (b (b (b (b (f [104047104, 11572642306, 659073085970, 4269358515114641476]) (b o o
    (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b (f [26747879153664, 662054511739137,
    5536639071520628384821, 59466675069613811726566861671]) o (b o (b o o (b (b (b (b (f
    [148125155764621824, 5957784845855327746, 8146774765265654155036660810,
    796078569757709001400456868240898684]) o o) o o) o o) o o)) o)) o)) o o)) o) o o) o)) o)) o) o o) o o)
    o o)) o)) o)) (f [152832, 6981634, 129105363229, 38320438820]) o)) o) o (f [24064, 227073, 12738572,
    906992410])) o)) (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f
    [3730058169088, 2161390440417538, 66762350427878940110028889, 1739217958082909281531415662]) (b o o (b
    o (b o o (b o (b (b (f [158977110901978786945119669183744, 495405053672396156442995998291714,
    96655693581145954812846938343475742, 28062559119367783964032608443502970147,
    11830610288968385722443116174507133611825331164801]) o o) o o) o)) o)) o) o o) o o) o o) o o) o (b o (b
    (f [622129817344, 896524427265, 5253154436394383414, 644297432232980802797408]) o o) o)) o o) o o) o o)
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o (b o (b o o (b o (b o o (b (b (f [260445184,
    11085044481, 138976429204009522, 103703559399659321]) o (b o (b (b o (b o o (b (b o o (b o (b (b (b (b
    (b (b (b o o (b o (b (b o (b o o (b (b (f [150450753427287040, 39097358006248830465,
    58039999839492337172562993, 4053754101028724035655194757234025087]) o o) o o)) o) o o) o)) o o) o o) o
    o) o o) (f [652910435584, 8542568858626, 9642875480001455405, 3252649208966725783493206]) o) o o) o))
    (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b (f [36847541393242624, 1257189556797299457,
    14771613312093229396689970, 1729483103010286751660596126586737]) o o) (f [3430515092224,
    979171887443458, 27334038679083623821618, 1792302201676845328183566932588]) o)) o)) o)) o o) (f
    [2625958937344, 5704540388866, 55247567195017499, 3053227472725720871367765]) o) o o) o)) o)) o) o o)
    o)) (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o
    (b (b (f [22891802266091008, 5235850683512324865, 80033515521891570752027,
    425837836984187859430633871054653301]) o o) o o)) o)) o)) o o) o o) o o) o)) o)) o)) o)) o)) o)) o))
    o)) o o) (b o o (b (b o o (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b o (b o o (b o (b (b
    o (b o o (b (b o o (b o (b o o (b o (b o o (b (b (f [57647227014099712, 12819032986181686785,
    148193260912294084506692322291905134, 290650148416976924212149248569902965]) o o) o o)) o)) o)) o o))
    o) o (f [48470578730860097024, 68789718637536089603841, 62624151192178065853834002,
    15244669278775041346475287, 25129875476457116590775301765810259])) o)) o)) o) o o) o)) (f [59379456,
    4949974018, 1187063942165, 150966495276115766]) o)) o)) o)) o o)) o) o (b o (b o o (b o (b o o (b o (b
    o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o
    o (b o (b o o (b o (b (f [313613565319985920, 57356526104534856705,
    4951724610240501021520146443956559475, 14967329843799708843166755035418593146]) o o) o)) o)) o)) o)) o
    o) o o) o o) o)) o)) o) o o) o o) o o)) o)) o)) o)) o)) o)) o)) o)) (b o (b (b (f [7680, 16642, 142601,
    1679378]) (b o o (b (b (b (b (b (b (b o (b o o (b (b o o (b o (b (b (f [2017668352, 25662508546,
    3077207200273, 42693585151146416452]) (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o
    o (b (b (b (b (f [213431181216546304, 16410911618168060674, 1186148532270452910854182,
    3170147824044213197568695914378885502]) o o) o o) o o) o o)) o) o o) o)) o o)) o) o (b o (b o o (b (b
    (b (b o (b o o (b o (b o o (b o (b (b (f [150450753427287040, 3073158932521781506,
    43306143489105539297324548425, 689931945138743507935494784597374588]) o o) o o) o)) o)) o) o o) o o) o
    o)) o)) o)) o o)) o) o o) o)) o o)) o) o o) o o) o o) o o) o (b o (b (b (f [3389952, 14766850,
    147741449, 892616806438]) (b o o (b (b (f [20957184, 298530561, 2196099599390, 874764470522672]) o (b o
    (b (b (f [351266304, 4145820418, 10713998309100844, 377804526501185082]) (b o o (b (b (f [16914840064,
    107443328769, 365470045611038, 232442852489574934852]) o (b o (b (b o (b o o (b (b (f
    [13925254541598656768690944, 123882120817283908803956481, 88890008528715400438398474,
    124907544076759367545530852507439, 157129305345779707282105393109186445912]) o (b o (b (b (f
    [38205919121920, 21317715513346, 16201432113115153, 14886332672778255280739883106]) (b o o (b (b (f
    [739112845599815026442305024, 18581007146160243519751526145, 49451505711508929328214519562,
    29397390678781520100117811376946991, 19505236713138384012151129566038465078890604]) o (b o (b (b (f
    [1274546115730274304, 1111370205584529154, 1546872231723552809524012,
    56706432618750843949646033618138742]) (b o o (b o (f [476165176493753552789571453781140480,
    20110812270507059875470296910470913, 2839236073884817564108216182336952066,
    53373495916012369541885990578519278089, 1121579363988262657649862029624057764600293977259101051]) o))
    o) o (f [219546646911232, 94752217764180993, 2556280134748642217248,
    611337023872984609614144786002545])) o)) (f [4048891690464768, 71348083174308610,
    1113714193284246728221, 8385967405665083808150134238567]) o)) o) o (f [105951554997637977685772800,
    8462583273846492740034248961, 33782302989821319896562940580896,
    2822432987519794887080287031293662641487, 91251001969810445429300110113609339432797])) o)) (f
    [4197174146101232431104, 667848706889249716260609, 494053208412690087862786,
    105269861216718380716215270577032786, 487958054802693943651239761115478099]) o)) o) o (f
    [1029888434986342157824, 14481788738627066210049, 12258098861022443595788,
    20603829623473919163193334572, 191571351374362110281691029176137])) o)) (f [167288320, 33197853442,
    730952327224861, 5938449292628596031]) o)) o) o (f [143093760, 566558721, 747810392608,
    20365052443856437])) o)) (b o o (b o (b (b (b (b (f [548861697024, 343565406831873, 46537544332478225,
    3823076589242887316531, 40415239910633376701761]) o (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o
    o (b (f [26747879153664, 3569162030835970, 23947097196768890724660, 407660741669609146301812206180]) (b
    o o (b o (b (b (b (b (f [12081958474230784, 1053511676711786241, 4366187874088320091212085,
    113668091411176471086080352534838905]) o o) o o) o o) o o) o)) o)) o) o o) o)) o o)) o)) o)) o o) o o)
    o o) o)) o)) o) o (f [152832, 6981633, 129105363232, 38320438817])) o)) (f [24064, 227074, 12738569,
    906992407]) o)) o) o (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f
    [932514542080, 1054312314986241, 32499696118818670235698010, 905370511370893034044591723]) o (b o (b o
    o (b o (b o o (b (b (f [24494417164005376, 855270404866997505, 72536057668843221023815818074,
    12272036600381947558899151117024382]) o o) o o)) o)) o)) o o) o o) o o) o o) (b o o (b (f
    [311064908544, 100990383256066, 299318738307116495417, 88762576376644650355258205]) o o)) o) o o) o o)
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) (b o o (b o (b o o (b o (b (b (f [180702396127488,
    37842378884866, 2243801317289584677, 421995163846352882485, 7319421315819594613814]) (b o o (b (b o o
    (b o (b (b o (b o o (b (b (b (b (b (b (b o (b o o (b (b o o (b o (b (b (f [150450753427287040,
    5002076530623934210, 7432588748435132263882546, 542957711670197461238191064761215612]) o o) o o) o)) o
    o)) o) o o) o o) o o) o o) o (f [652910435584, 8542568858625, 9642875480001455404,
    3252649208966725783493203])) o o)) o) o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b (f
    [44896360057956769171645186560, 17293285078956960716151828226, 173151730467676060322306587645685557,
    141480498771467776110699960438379684803677, 214462677037804749089077493071529610357132142]) o o) o (f
    [3430515092224, 979171887443457, 27334038679083623821619, 1792302201676845328183566932585])) o)) o)) o)
    o o) o (f [2625958937344, 5704540388865, 55247567195017500, 3053227472725720871367762])) o o)) o)) o))
    o o)) o) o (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o
    (b o (b (b (f [22891802266091008, 91518166859439874, 1774824808841876791070,
    10645945924604696485765846776366194]) o o) o o) o)) o)) o) o o) o o) o o)) o)) o)) o)) o)) o)) o)) o))
    o) o o) o (b o (b (b o (b o o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b o o (b o (b o o (b (b o
    o (b o (b (b o (b o o (b o (b o o (b o (b (b (f [1011970744429056, 521946865219330,
    55974227767660700494650, 46202214505412778306323017690226]) o o) o o) o)) o)) o) o o) o)) (f
    [149643412224, 62813556541954, 58406809780027925, 29243756711244519171634000]) o)) o)) o)) o o)) o) o
    (f [59379456, 4949974017, 1187063942162, 150966495276115763])) o)) o)) o) o o) o)) (b o o (b o (b o o
    (b o (b o o (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o
    (b o (b o o (b o (b o o (b o (b o o (b (f [44801937902854912, 8911991878435980802,
    759575121855411330659397448748669046, 2366418162995840368250750314991711095]) o o)) o)) o)) o)) o) o o)
    o o) o o)) o)) o)) o o) o o) o o) o)) o)) o)) o)) o)) o)) o)) o)) (b (f [768, 513, 1795, 20487]) o (b
    (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f [1362418176, 114154567426, 14697670312163035974,
    17837180392359787594]) (b o o (b (f [163333449472, 2550956346370, 1428321761498209337,
    27057636450737585842000]) (b o o (b o (b (b (f [622129817344, 26886206127874, 935182823930097187,
    22424570785921324034868317]) o o) o o) o)) o)) o) o o) o o) o o) o o) o (b o (b (b o (b o o (b (b o o
    (f [14668787968, 146513881089, 163858599404877106, 293012302260247997001])) o o)) o) o o) o)) o o) o o)
    o o) o o) o o) o o) o o) (b o o (b (f [43565056, 196543234, 6929233681, 85565652248, 1118552032284]) (b
    o o (b o (b (f [2009344, 8623617, 104868619, 1487694677541]) o (b o (b o o (b (b (b (b o (b o o (b (f
    [2160774400, 37620021250, 2258315893777, 42693585151146416448]) (b o o (b o (b (b (b (b (f
    [9739064419584, 150530092484097, 6232589285083333414, 122611515074444213789540949]) o (b o (b o o (b o
    (b o o (b (f [216920724544512, 19699087465881346, 18772843479983537181591746130,
    1677173921639073804924605214564]) o o)) o)) o)) o o) o o) o o) o)) o)) o) o o) o o) (f [5522688,
    766663426, 16068730067483, 650122574180909]) o)) o)) o)) o)) o) o o) o (b o (b (b o (b o o (b (b o o (b
    o (b (b (b (b (b (b (b (f [345122304, 78926184705, 40689552249086769, 24108390089575287360]) o (b o (b
    (b o (b o o (b (b (b (b (f [56004094464, 5496689376514, 7759561802423053615,
    36579594787915797554727004]) o o) o o) o o) o o)) o) o o) o)) o o) o o) o o) o o) o o) o o) o)) (b o o
    (b o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f
    [4636662895061760, 3661715905786049025, 51081505064854218448712739551085,
    4135078867749492087162566210586435727]) o o) o o) o o) o o) o o) (f [544818880059904,
    100838224275778306, 3561540940250735763211587, 408057473817714682604095998356602]) o) o o) o o) o o) o
    o) o (f [52127553773824, 1729167659177985, 14571727402827906000409943, 36959001953102326286388773990]))
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o (b o (b o o (b o (b o o (b (b (b (b o (b
    o o (b o (b o o (b o (b o o (b o (b o o (b o (f [18404582094336, 5537313800509186,
    112255091033653103387, 570642752456499785761695524965]) o)) o)) o)) o)) o) o o) o (b o (b (b o (b o o
    (b (b o o (b o (b (b (f [1794656222677866415104, 214571948740427103098626,
    84255020628091418663648953134, 26386147017869430964689423965638485,
    50919016103848743253125103636719885924]) o o) o o) o)) (b o o (b o (b (b (b (b o o (b o (b o o (b o (b
    o o (b o (f [243872583585977344, 15016410705936025858, 169816709575897572276085042,
    1799172096015872676326494544789176953]) o)) o)) o)) o o) (f [3541103567061504, 7085105790109186,
    36044899777770114587, 180290029036981091733405252706]) o) o o) o)) o)) o) o o) o)) (f [1499329024,
    134254083586, 1640347517196538930, 107882262627854199361]) o)) o)) o)) o o) (f [27485184, 56440066,
    294634879259, 10810581324842]) o) o (f [1310637312, 44476582401, 30779938495250, 28382970824983,
    4515763662348838])) o)) o)) o) o o) o)) (b (f [1536, 8961, 42757, 559629]) o (b (f [397824, 300802,
    515843, 1112588, 159003408]) (b (b (b (b o o (b o (b (f [27645184, 36100097, 1590018, 8033551259685]) o
    (b o (b o o (b (b (b (b (f [763794432, 13932217090, 9893825450264, 2348440006256476218]) (b o o (b o (b
    o o (b o (b (f [21673569024, 310806355713, 3083394508777338418, 3227230941764744666697]) o (b o (b o o
    (b (b (b (b o (b o o (b (f [216920724544512, 9034715852431618, 2051521970753437969,
    4689194791925150413433063228004]) (b o o (b o (b (b (b (b (f [208737049571103744, 9926912971598498049,
    1630832408494163552830246, 3847679263300935945474729667476621945]) o o) o o) (f [124767962537219584,
    371467356528967426, 16261013355405193791188993949538, 6447211494745060262488529854787184]) o) o o) o))
    o)) o) o o) o o) (b o o (b o (b o o (b o (b o o (b o (b o o (b (f [4746695610120960,
    208712634337443586, 52006862823639432671817932371, 1068983000094452080049354236481130]) o o)) o)) o))
    o)) o)) o)) o)) o)) o) o o) o (b o (b (b o (b o o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b o o
    (b o (b o o (b (b o o (f [2049691010858752, 3762796295400705, 3409875806305176173560096340,
    11077429361955574319042561752171])) o o)) o)) o)) o o)) o) o o) o)) o)) o) o o) o)) o o)) o)) o)) o o)
    o o) o (b (f [97024000, 15676161, 149495554, 581237510, 411820007958]) (b (f [1337344, 825089, 388866,
    11019960345]) o (b (b (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b o (b o
    o (b o (b (b (b (b o o (b o (b (b o (b o o (b (b o o (f [404654926763386624, 17054319270186144513,
    135653681523204352550939, 5260953002099375928493370060632776826])) o o)) o) o o) o)) o o) o o) o (b o
    (b o o (b o (b o o (b o (b o o (b o (b (b (f [5028089061218724077833949336576,
    2898129147926109294200914390786, 2440656679135701352886383810894873,
    9557441305943300440183174482678595062140762, 2239483909633485660620067834263584350269975766391]) o o) o
    o) o)) o)) o)) o)) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o
    (b o (b o o (b o (b o o (f [3973622707146496, 474042962958307329, 472043279156422344330308394995558,
    14134711884135339823579599996139630])) o)) o)) o) o o) o (f [22232630048512, 28990033054209,
    13392157651244558006519631, 314888778484668311850272855])) o o)) o)) o)) o o)) o) o (f
    [225426828380160, 37290686378840577, 16775120728041592082, 156892271527344145229358,
    2884096401032047700457014])) o)) o)) o) o o) o (f [268288, 141057, 605221399, 3265173279])) (b (f
    [1813248, 15540225, 294873384733, 74055948831]) o (b (f [138874624, 4107290626, 3333850886,
    2703595200532, 150841220364066]) (b (f [1939147776, 27559977729, 86156420869, 456973044498205,
    13984664243081253]) o (b (f [4904704, 8396290, 5810538004, 7140934453032]) (b (f [2588416, 6080001,
    11116444949, 56234858819115]) o (b (f [1470188785844224, 875219962226433, 8745725916954370,
    40271207960966918, 125895283128115688639022]) (b (f [4604907520, 9988714241, 5467922178,
    474373168346071089]) o (b (b (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b
    (f [391406236591104, 16922897642194690, 38582397260151167158069, 80653599075458039768260511972970]) o
    o)) o)) o)) o o) o o) o o) o)) o)) o) o o) o o) (b (f [132008704, 1382120961, 26887091373853,
    44899517991603255]) o (b (f [1696855711727616, 6523305866649346, 7374943523727107,
    726090030978743315450678, 9496825920276495725239866]) (b (f [80306176, 3667553025, 133983572981533,
    11226831650857020477]) o (b (f [563905235712, 708009436930, 84833478080471330870,
    5364130881762635721792]) (b (f [112890150677442304, 39508886682834945, 4783704828549764875,
    4292662598865027604629301, 8905814622847974217511722563]) o (b (f [52011562455154233856,
    202519203543552007225090, 32262551239670168997635, 1336806071497987292116742,
    25926785084846032959152819084048454]) (b (f [18743163890042160584329216, 15867783833320029565667073,
    2613266650413283688828674, 20679105827690335740165891, 8866673596715307867677029712743141449]) o (b (f
    [235912649431359514368, 4008955885385590357762, 2167784332691388923989780,
    541884335185474947952040592950, 2877978765045433690087297035832908]) (b (f [41722137213696,
    542140290682881, 10912352440535230237, 137227168705351436227811919]) o (b (f
    [56552009408687459366419456, 607196045945318599645005057, 3097041230961567291466960642,
    296072963569862564770697457561592118, 8187963387397109941990148264132815451730]) (b o o (b (f
    [129579301404791792680173971200, 4257709465165585497813588225, 35865775499063949977878179586,
    125048113912994949970903061510, 10168919017888792207375882961531934061655640]) (b (f
    [51253767055499008, 5869167916639745, 2441176892456706, 10852136518455348099659374899291]) o (b (f
    [42253309502976, 1295214342881026, 39683849017605709598, 471400534637978083890096303198]) (b (f
    [63150149821155840, 460676864459906817, 8599169708143669886749, 72928143763940672620344688110177]) o (b
    (f [1022469450645100271483904, 89738799705630217468107778, 16548431473303097054157830,
    2023198969724060924721693988653270273622, 29122474126804207149419541893923154311524]) (b (f
    [4763671154117070822646556050176, 48844751232134158769127567441921, 78845370621977852920181327412997,
    713441724928365516731983054301681437, 307649055734619366599784650454609993058528715367]) o (b (f
    [234672749538197778634508682240, 11094339075044854337571918612226, 62013575073294671842487445720671006,
    181940227311732708776510639222523162587750230, 12207578977407502253287548832342404377664541290]) (b (f
    [5798635474335157802667264, 88687981426092642525963777, 88484430579436000844122721813,
    2080683086708818588163020816610160640343, 19428275166011185596201853077655601531154285]) o (b (f
    [3534858243144112427240400202321073920, 751932387164262612071660539420140801,
    7322610862528949397064185732984803074, 29417001095832059469836250699236716550,
    3725519163779673229793011699863404745382492116299812464]) (b (f [250704106827747276544,
    205338705357391121921, 100150879417976606466, 467148892963858720603917306331285483635]) o o) o)) o))
    o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) (b (f [768, 769, 1538, 20490]) (b (b (b
    (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f [1362418176, 249504131073, 31868362497089891909,
    42815355043293621325]) o (b o (b (f [163333449472, 52175409153, 813936111334615094,
    98201102306505228115]) o (b o (b o o (b (b (f [622129817344, 222882130458369, 7902597449947371046,
    182275501468075273019024480]) o o) o o)) o)) o)) o o) o o) o o) o o) (b o o (b (b o o (b o (b (b o (f
    [14668787968, 146513881090, 163858599404877103, 293012302260247997004]) o) o o) o)) o o)) o) o o) o o)
    o o) o o) o o) o o) o o) o (b o (b (f [411904, 287745, 36723214, 544195359]) o (b o (b o o (b (f
    [37308882176, 1213285941250, 106211570950, 15472412142833440, 161433421307391528]) (b o o (b o (b (b (b
    (b o o (b o (b (f [15125422336, 23475029505, 2321010609166, 17077434060458566467]) o (b o (b o o (b (b
    (b (b (f [4869532209664, 48370002664450, 1779957515149726243, 43495263946322068478457432]) (b o o (b o
    (b o o (b o (b (f [8465648592314744811702834432, 362082397778356982355199194369,
    557456100164792864897322394123, 329805998118828690717584797997365305962325,
    23646370294418000905425189807634932781892199]) o o) o)) o)) o) o o) o o) o o)) o)) o)) o o) o o) o (f
    [5522688, 766663425, 16068730067486, 650122574180912])) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b
    (b o (b o o (b (b (b (b (b (b (b (f [345122304, 22693382146, 11122470290011186, 7109620563053700675])
    (b o o (b (b o o (b o (b (b (b (b (f [280020473344, 31372066412289, 43949712343786686508,
    208453581257163997024198495]) o o) o o) o o) o o) o)) o o)) o) o o) o o) o o) o o) o o) o o)) o) o (b o
    (b o o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (f
    [32456640265433856, 13551602795474375170, 192563735842938397690216520561518,
    15911500041699779751906791528065633426]) o o) o o) o o) o o) o o) o (f [544818880059904,
    100838224275778305, 3561540940250735763211590, 408057473817714682604095998356605])) o o) o o) o o) o o)
    (f [52127553773824, 1729167659177986, 14571727402827906000409944, 36959001953102326286388773993]) o) o
    o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) (b o o (b o (b o o (b o (b (b (b (b o o (b o
    (b o o (b o (b o o (b o (b o o (b o (b o o (f [18404582094336, 5537313800509185, 112255091033653103390,
    570642752456499785761695524968])) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b (b o (b o o (b (b (f
    [26747879153664, 2032523560391169, 3007087491986508996653, 791357989423810122173799528039]) o o) o o))
    o) o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b o o (f [243872583585977344,
    15016410705936025857, 169816709575897572276085043, 1799172096015872676326494544789176956])) o)) o)) o)
    o o) o (f [3541103567061504, 7085105790109185, 36044899777770114588, 180290029036981091733405252709]))
    o o)) o)) o)) o o)) o) o (f [1499329024, 134254083585, 1640347517196538931, 107882262627854199364]))
    o)) o)) o) o o) o (f [27485184, 56440065, 294634879260, 10810581324845])) (f [3718912, 43051522,
    19440061973, 11504838841129]) o)) o)) o)) o o)) o) o (b (f [1536, 3586, 26630, 559632]) (b (f [29440,
    45825, 111109, 5038611]) o (b (b (b (b o (b o o (b (f [2485504, 781228546, 48107867921, 633514691864,
    94479563973672]) (b o o (b o (b (b (b (b (f [1064196864, 18557133825, 7877618681704493,
    2804095000166971197]) o (b o (b o o (b o (b o o (b (f [86694276864, 2506441500418,
    17451226292780433973, 43692316364280950818380]) (b o o (b o (b (b (b (b o o (b o (b (f
    [433841449089280, 1274250619056129, 275122993050056206, 535907976220017190106635797351]) o (b o (b o o
    (b (b (b (b (f [42059072041858877944499243966464, 154164008802873509776257798799619842,
    8168008854811894714418394255721516562, 8857453196282552896124126275524661326115,
    22726253357911556861460440285557513034462191164733308]) o o) o o) o (f
    [1711650712976245033526373349376, 26421721691441667537991926988545, 556209331025706624420230352043791,
    2575473345977097079208315413371526990479181, 426187884636973556346616811652435022709493407859])) o o))
    o)) o)) o o) o o) o (b o (b o o (b o (b o o (b o (b o o (b o (b (f [9493391220242176,
    261542325844260609, 145651988781531140184519300694, 1158445484055274121670330739950189]) o o) o)) o))
    o)) o)) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b
    o (b o o (b o (b (b o (f [2049691010858752, 3762796295400706, 3409875806305176173560096343,
    11077429361955574319042561752174]) o) o o) o)) o)) o) o o) o)) o o)) o)) o)) o o)) o) o o) o)) o)) o) o
    o) o o) (b (f [126976, 467457, 1581061, 408146457]) o (b (f [388864, 1581058, 1258778644, 3507037980])
    (b (b (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b (b
    (b (b o (b o o (b (b o o (b o (b (b o (f [404654926763386624, 17054319270186144514,
    135653681523204352550942, 5260953002099375928493370060632776829]) o) o o) o)) o o)) o) o o) o o) (b o o
    (b o (b o o (b o (b o o (b o (b o o (b (b (f [313613565319985920, 67272503433086450433,
    65933712619089312771, 51905432551539857844879700703476164730]) o o) o o)) o)) o)) o)) o)) o)) o)) o))
    o) o o) o (b o (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b o (f
    [3973622707146496, 474042962958307330, 472043279156422344330308394995559,
    14134711884135339823579599996139633]) o)) o)) o)) o o) (f [22232630048512, 28990033054210,
    13392157651244558006519632, 314888778484668311850272858]) o) o o) o)) o)) o) o o) o)) (f
    [19309861335952896, 708963606719836930, 44735138775747590165, 5458983299711139081113647,
    139863909075486884446816313]) o)) o)) o)) o o) (f [268288, 141058, 605221400, 3265173282]) o) o (b (f
    [1239612672, 1313936385, 10210605826, 163382867686430, 193180362393378]) (b (f [42718468864,
    44789633025, 31368508165, 36010064712725, 10235824261253925]) o (b (f [2219520, 9661954, 158375942,
    24100653779496]) (b (f [56406784, 357921537, 6601218404893, 53986786861611]) o (b (f [73976218105600,
    1467554181000706, 579555599062790, 1610892638016157204, 4827625223778559401774]) (b (f [191942656,
    2742485505, 56200866750493, 4372929735807537]) o (b (f [3287674624, 9853466626, 7343093221396,
    150966495276115764]) (b (b (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b
    (f [6653906022052864, 123580568602980609, 744677196729839759814706, 405095706222114640184104512199533])
    o o) o)) o)) o) o o) o o) o o)) o)) o)) o o) o o) o (b (f [26728944384, 10468637698, 50398724870,
    12808075545343924794]) (b (f [29993442304, 45486984705, 790840476815389, 28690791996634608189]) o (b (f
    [80306176, 3912187906, 160221524684318, 15021816997625590848]) (b (f [341194455808, 2701633600257,
    50833453415977501, 2323954151727403278915]) o (b (f [78797649664, 872010957826, 130817340786602612534,
    6896739705123388785222]) (b (f [185893441220303845888, 3190279758622762827777, 1292604950087932444165,
    66050901969102357225642781, 73640251185241732205545749438537]) o (b (f [15464123468800, 50802850156546,
    6351692551921922169398, 3910451412804961441326156]) (b (f [30676152644908537600, 143198589904928167425,
    148584919504848264656405, 19353049333393350022781598517, 204330903796996384019240156064591]) o (b (f
    [105161318578944, 127176419154946, 716762953779974, 551345654547342788175551058]) (b (f [3421557244416,
    11940145184769, 212570884421551645, 17394993216171308817609813]) o (b o (b (f [1849799709639424,
    17909583222113025, 344795510872652476957, 100038605986201197010075017819]) o (b (f [2441176892456704,
    52552280273228290, 1228368088578158755059519627094, 737880991624374508455938991198]) (b (f
    [42253309502976, 1359304686371841, 37150353901766870557, 352309873255752041644177237089]) o (b (f
    [37188635763291904, 181538396555436802, 4040140510189540047864605020246,
    59768360321574335184931058300004]) (b (f [3299613037183237232108131102464,
    62238381418061438583705591619329, 12026713409467689016266370755589,
    1435464984543417468306694693830225570353639255, 43459550849839711446884676761630397581146041447]) o (b
    (f [289074584151958272, 722215180615384066, 5568780304504918790, 23733622565861846293955052905110122])
    (b (f [1758811420705033216, 9046333681378409985, 164355888022380704436253,
    53164616803912750340231277632434797]) o (b (f [182418044341513984, 2977852823025910786,
    10952292533220297061396, 1835400145093316113399190757995194224]) (b (f [8776348884744915712,
    104476877418950839041, 2071913789428694854472221, 4306333961116932777558733488227230323]) o (b (f
    [228171415751372544, 3673870450324272130, 84488807390859174421684753790806,
    334351128185871434368578384779950710]) o o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o))
    o)) o)) o)) o)) (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b
    (b (b (b (b (b (b (b (b (b o (f [666951580114769305666732459763688192,
    426286136847914478035462571673496577, 51094299923309537348364950423005929730,
    1659275425236785463917414993908986383971802036570,
    3882345525406488060267958598305705825232114889153695896]) (f [93590006320450345984,
    124888089101474074881, 377116122505309703426, 467148892963858720603917306331285483672])) (f
    [3212332278065669015146083482108610304, 2313230782386007363355970859743904257,
    2960898653969069625825559381833159682, 1254363574091385818025787267390696458,
    1217584853978300336303943048348477240323459243358371988]) (f [492042997255300423334171904,
    2795158028964236041355388794625, 55404348035161016428277385682256949236567,
    8644069725428778084815112342583046035764334, 47022394747074758836018205641112647452022739604])) (f
    [8377144468793366016, 28511721307334420482, 98827957151654938115,
    1922423427834809549810359285313931920]) (f [26225614874208256, 83387415865681665,
    572606559327946565792374778734, 2690935234517128319280702101820560])) (f
    [135030960329614333699910609125888, 16702976396139212127407049073541890,
    81898891945314809496344299891807247, 551805007260590973265934393639004004878099290,
    101422272061007524427263753512678266176220541671308]) (f [9503907102444806656, 10630669736096247297,
    13934838178995365378, 640807809278269849936786428437977228])) (f [5826131585898038016,
    2282575007199288833, 3839348077982685442, 71200867697585538881865158715330696]) (f [143336812377318400,
    707000815254457089, 5960350523746057478, 23733622565861846293955052905110152])) (f [235666938418152192,
    1515449631079047425, 327997064458985986, 7911207521953948764651684301703300]) (f
    [207207316226641461538297344, 5775218379675499660464664065, 48739312337732505112264450,
    187053102480551323910894684370948591191, 2453929997416517447499390121609037663415428])) (f
    [141224889617116370764800, 9521460995605149183221506, 978017046312538489360856591,
    49771743950352213360125866401148965739, 17086659885248709074362301634090644662144]) (f
    [541593995299569664, 499482467433406209, 432261640479907586, 879023057994883196072409366855808])) (f
    [1264063604973312, 5221957113320962, 36048497469670620946977988459, 475242769612042219917819470460]) (f
    [27857467949273344, 100182617962521345, 375099839488434182, 32556409555366044298978124698236])) (f
    [33394205987506944, 58244867854463489, 38930944025740546, 10852136518455348099659374899320]) (f
    [234321610331056613632, 68867155923112704748545, 3912471938852363462150,
    2262588006117115616777472614918231, 982462378204263973713611473825235576])) (f [211500585049344,
    1160783265110530, 20417224645593347, 401930982165012892579976847988]) (f [1475564190022912,
    11640770906815233, 82079148419053248002757854830, 41070362805978957276848596084])) (f
    [493094729428514885763020544, 35921897516621972539111425, 4148116385125948873606025986,
    134018553795412233472038533852677038938, 14906131675153538254207681546308832563312]) (f
    [386927755036672, 562354925024001, 6031886038457090, 133976994055004297526658949232])) (f
    [2073112560043776, 1885660918369025, 2006620522256386, 14886332672778255280739883116]) o) (f
    [89095286999040, 340269087190018, 1404239052624899, 551345654547342788175551080]) (f [28916738740224,
    104168620142337, 7396837697675282, 40840418855358725050040680])) (f [535285593611137024,
    48394537018364155906, 2453095619548353539, 1583194721490597545304870852698,
    2888485550356844890721146429284]) (f [113423029063168, 137750771127297, 241233626081282,
    183781884849114262725183588])) (f [142478537857355981065984, 776209091964730048758273,
    2173349579653785582335746, 18456984727957316008580874, 224846145019116601896731708925727328]) (f
    [197082380800, 4929974353665, 455666211140882, 252101350959004475617376])) (f [7712112056064,
    23449198016002, 71311911659267, 756304052877013426852444]) (f [1249999200256, 389860017921,
    26731341349394, 112045044870668655829852])) (b o o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b (f
    [538157755776222982339072, 38392655006134832775556353, 301988814800651839485776110367,
    227266943715315629210508654866483, 215115121696292105513971109716469517059964]) o o) o)) o o)) o) o o)
    o)) o)) (f [7816399338496, 7920686620929, 8137838542082, 252101350959004475617368])) (f [129864064000,
    539974433026, 38574640730639, 691636079448571949396]) (f [270183811840, 1102957160193, 5176170464774,
    9337087072555721318996])) (f [367652386560, 990085381121, 465120961282, 3112362357518573772880]) (f
    [277921077459456, 3442204077582081, 732326243387654, 532336868434979811574086,
    4191077416530032815212112])) (f [492025344, 14536377346, 1435131447311, 4269358515114641484]) (f
    [38438419456, 250413385473, 18360127989266, 17077434060458566476])) (f [5996808192, 7580046082,
    524960849423, 1897492673384285000]) (f [27261555712, 86900321025, 278095940870, 12808075545343924808]))
    (f [28966773504, 34765099265, 30671991298, 4269358515114641476]) (b o (b o o (b o (b o o (b (b o o (b o
    (b (b o (b o o (b (f [26063776886784, 2092346897136898, 3055162502566410,
    49621108909260850935799610728]) (b o o (b o (b (b (b (b (f [40663305599436544, 2790412027460880129,
    8733357909571222469156, 47502213127172048709564563796007549]) o o) o o) o o) o o) o)) o)) o) o o) o)) o
    o)) o)) o)) (f [757062144, 3331334146, 18742776323, 158124389448690240]) (f [288246784, 1345289985,
    96640459538, 5856458868469824])) (f [441773114880, 1793585874946, 647933126147, 1311620376821586994,
    19115758656255485756]) (f [1110444544, 1463826945, 4026702338, 52708129816229948])) (f
    [322885777869568, 256756782437889, 376760700286210, 843532387536138, 1418665342709916414520]) (f
    [9878930944, 2516396832513, 222723577439762, 200601445710182191, 2968420114501406008])) (f [94162176,
    315587074, 1072421123, 216905884017204]) (f [28237312, 58754817, 4104504338, 32134205039412])) (b o o
    (b o (b o o (b o (b (b o (f [959985664, 5421464578, 518036208092706, 4688420683036273731]) o) o o) o))
    o)) (f [105195520, 116228865, 147081986, 72301961338928])) (f [1265664, 6505474, 469773839,
    99179644972]) (f [1852672, 8887041, 66452486, 2677850419756])) (f [2962176, 16225793, 4071682,
    892616806440]) (f [6153497088, 48700354305, 4906496770, 169536590479646, 2354862313978920])) (f [2560,
    145666, 21668879, 2448879908]) (f [5860864, 5325825, 4503554, 99179644964])) (f [130560, 365314,
    25733135, 544195360]) (f [315904, 1117953, 4085510, 3673319968])) (f [372480, 616193, 429058,
    1224439836]) (b o (b (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (f [10451930112, 4019468282625,
    1858583864182599730, 102908617648323322668889]) o (b o (b (b o (b o o (b (b (b (b (b (b (b o (f
    [3741392335156992, 1009188804140657410, 336800658480129865594826310,
    12892333589377832314538769250960000]) o) o o) o o) (f [57054757076736, 21704976572962306,
    157306058803484422377786, 13381928197085785391675737502836]) o) o o) o o) o o)) o) o o) o)) o o) o o) o
    o) o o) o o) o o) o o) o o) o o) o o) o o)) o) o (f [36864, 2306817, 3390957848, 97819156002])) o)) (f
    [3072, 17410, 229379, 45349400]) (f [10752, 61185, 4458002, 3359000])) (f [292608, 48129, 363010,
    6107658, 159563284]) (f [5632, 8193, 64514, 15116308])) (f [22272, 19457, 21250, 1679376]) (b o (b (b o
    (b o o (b (b (b (b (b (b (b (b (b (b (b (b (f [284955136, 797298907905, 421884775863481906,
    705820422828006328141]) o (b o (b (b o (b o o (b (b (b (b (b (b (b o (f [194319996989184,
    37751498714146306, 7348973806908913279555398, 17684956912726793298407090879092]) o) o o) o o) (f
    [5493655641600, 3262869799770370, 7089351909491176483, 73644350844846305426345851240]) o) o o) o o) o
    o)) o) o o) o)) o o) o o) o o) o o) o o) o o) o o) o o) o o) o (b o (b (b o (b o o (b o (f [10057984,
    754637314, 4189072649, 9760764780783156]) o)) o) o o) o)) o o)) o) o (b o (b o o (b (b (b (b (b (b (b
    (b (b (b (b (b (b (b (b (b (b o (b o o (b o (b o o (b o (b (b o (f [1148657797381632,
    22526816509961986, 1092477060915819349781525592, 10762142441580474834132799358834]) o) o o) o)) o)) o)
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o)) o)) o)) (f [768, 3586,
    15107, 61964]) (f [3328, 2817, 5126, 61964])) (b o o (b (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b
    (f [925459200, 30879044866, 14269474171825713, 3116142231755422277]) (b o o (b (f [8053936701336319744,
    1591701504923240767234, 51130890087573923340817, 491119838205337187186454,
    6462242820634527824509557639755]) (b o o (b o (b (b (b (b (f [4671494474496, 291492890015745,
    137232647038396189227, 1086363856167143138337650528]) o o) o o) o o) o o) o)) o)) o) o o) o o) o o) o
    o) o o) o o) o o) o (b o (b o o (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b
    (b (b (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b (f [404654926763386624, 41972694659892675586,
    1658157726587655381728016821315166, 26738670841257561564876050951246398332]) o o)) o)) o)) o)) o) o o)
    o o) o o)) o)) o)) o o) o o) o o) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b o o (b o (b o o (b (b
    (b (b o (b o o (b o (b o o (b o (b (b (f [1241759419395627264, 20511238150366419970,
    1043644353846741219468581, 237637448319653117083238197, 13969940703428240501338113516117]) o o) o o)
    o)) o)) o) o o) o o) o o)) o)) o)) o o)) o) o o) o)) (b o o (b o (b (b (b (b (b (b (b (b (b (b (b (b (b
    (b (b (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (f [3338534148800443742801285632,
    1072938300937326662416767048706, 526967008096675782035489017347, 328314339136334080266392743234327,
    688839861030866526531251952396025044055186034]) o) o o) o (f [313984527839232, 1405192571141889,
    130464430396037011308162647, 66432978034447375519338267498])) o o)) o)) o)) o o) o o) o o) o o) (f
    [959985664, 24567478786, 40775470481435, 3882832229795620419]) o) o o) o o) o o) o o) o o) o o) o o) o
    (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b (b o o (b o (b (b (b (b (b (b (b (f
    [7926345441280, 47473223428602369, 86651653911432286237, 3627303061266968203406951555177]) o o) o o) o
    o) o o) o o) o o) o o) o)) o o)) o) o o) o)) (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b
    (b (b o (b o o (b o (b o o (b o (b (f [124767962537219584, 775093462172690433, 17233133490946872331,
    13185345869923247941086140502838898]) o (b o (b o o (b o (f [482991342194075621828567266716160,
    31229210559756579346535864956799746, 181331280001331384920226558166323399963,
    19847309887363374732754507775872866178966099027, 4313679426542164620710037599372828421547436606459770])
    o)) o)) o)) o)) o) o o) o (f [1745491655537442776983552, 34800741478632033915782913,
    969197536752125952574107407, 453714387055151023190236948199219,
    119976116248544629586248623981257821274])) o o)) o)) o)) o o) o o) o (b o (b o o (b o (b o o (b o (b o
    o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b o (f [6382140744244992, 2388681072243123202,
    14359758662637184368697135, 53171434744276882781149856498969710]) o)) o)) o)) o o) (f [1464929336320,
    1240016003074, 4023273487027736, 6806736475893120841673303]) o) o (b o (b o o (b o (b o o (b o (b o o
    (b o (b o o (b o (b o o (b o (f [227057145297812224, 47176160406463119874,
    926135322820891252856817568454999, 3529261908628642918334994061566147700]) o)) o)) o)) o)) o)) o)) o))
    o)) o)) o)) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b (f [4196352, 69910017, 1288136141343,
    8165790786604]) o (b o (b o o (b (b (b (b (f [267394816, 1214856706, 4637963460980532,
    1247040128523637825]) (b o o (b o (b o o (b o (b (b (f [22700657722188230548224,
    96501705690621540700162, 1311785241667501432787170334, 1285260337466329048852158090805,
    177944135722923026693464495110178388]) (b o o (b (b o o (b o (b (f [1707913013844480, 8778552485494785,
    17899940654313671285020189271, 428539738199146889719341977700]) o (b o (b o o (b (b (b (b (f
    [184082249363628879211661988031232, 913789039714844663894282293908994,
    17034059181055259216971245405359634, 936043955115482247121873348053797850480896093,
    123147291982303412558682854195602741984707788566137]) o o) o o) o o) o o)) o)) o)) o o)) o) o (b o (b o
    o (b (f [22232630048512, 1086524618835970, 2131014569907974, 4962110890926085093579960921]) (b o o (b o
    (b o o (b o (b o o (b o (b o o (b o (f [36020161997913856, 7101562470599014402,
    1094040898157545577774677811, 122714108883330760881208306037562480]) o)) o)) o)) o)) o)) o)) o)) o)) o)
    o o) o (b o (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (f
    [2134500757003776, 278933919225024514, 31758933481469487825168791633,
    1490258387516231028183482549779053]) o o)) o)) o)) o o) o o) o o) o)) o)) o) o o) o)) o o)) o)) o)) o
    o)) o) o (b o (b o o (b (f [268288, 8626690, 20036102, 297538935329]) (b o o (b o (b o o (b o (b o o (b
    o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b o (f [11719434692352, 108487822476802,
    28210912540216288155452, 503480825972197822278597719]) o) o (f [32362440760320, 505156784397057,
    352035978435131673, 1287985802049553865929991251])) o)) o)) o) o o) o (f [16900816384, 7805079297,
    30478745836567, 1264995115589523260])) (f [648154624, 63026024962, 9040472243975860787,
    7358204227383587896]) o)) o)) o)) o)) o)) o)) o)) o)) (f [1024, 1281, 2306, 20488])) (f [768, 257, 514,
    2052]) (b o (b (b (b (b (b (b (b (b (b (b (b (b o (b o o (b (b o o (b o (b (b (b (b (f
    [5189436348239873024, 455704689770004664833, 7184417905207262559761, 35898942206021825951769,
    11828107036115344794599798280019]) o o) o o) o o) o o) o)) (f [3631457640802048, 158332901282106369,
    200162955473018626, 79198105086867916565, 8291095816945810946339900]) o)) o) o o) o o) o o) o o) o (f
    [36864, 1171713, 9653511, 11019960354])) o o) o o) o o) o o) (b o o (b (b (f [24064, 422145, 4508682,
    544195353]) o (b o (b (b (f [130862474752, 1244595201, 22833178114, 115930982921, 7801074171592483]) (b
    o o (b (b (b (b o (f [20116224, 927248386, 11881180320549, 14486278155220020]) o) o o) o (b o (b (b (f
    [73484767900413184, 1799893715961345, 218142482897181442, 318322107203837171827756,
    3064972300126074798888759]) (b o o (b (b (f [836442624, 29064302337, 1318628204519966,
    206615868879622164289]) o (b o (b (b (f [67091875584, 376655109634, 655460009640474412,
    3186997069338355656779]) (b o o (b (b (f [928135402752, 8161004052993, 1002412090876942,
    9075648634524161122231125]) o (b o (b (b (f [42467774018304, 455288699525122, 9571847198031113,
    14886332672778255280739883103]) (b o o (b (b (f [10223116933615104, 99304661503170561,
    6143930805104977236490213455, 23174313973761417712343196330089]) o (b o (b (b (f [4772753193472,
    151469064015106, 54721388603536435147748944, 7247248796707548820197480939891]) (b o o (b (b (f
    [8996566447610255104, 90314104058291140353, 110594408859328982930590255,
    18925203656582058381217478777784810109]) o o) (f [2066552519787169536, 37377229408244810753,
    13418870410723224322, 5767270283504428649431077855941795960]) o)) o) o (f [2440158239786496,
    47901112321995009, 12904429345135964435296378191, 82667610325638937046166231193198])) o)) (f
    [190249817295360, 33228867380399362, 716907725961027316765, 931774156185009312016681581924]) o)) o) o
    (f [151762899841536, 705329328939777, 43200754745683278856854351, 3888842332716093463158009434])) o))
    (b o o (b o (b (b (b (b (f [45131862188544, 12096919026430977, 620645624902713361,
    937838958385030082686612645478]) o o) o o) o o) o o) o)) o)) o) o (f [341380833280, 1906902255873,
    2195086841090, 28011261217667163957318])) o)) (f [660178944, 14529692674, 26534142287960621,
    2609064476230281788]) o)) o) o (f [14120448, 175678209, 134789722895, 22775117821827634])) o)) (f
    [23663104, 120412930, 1499758601, 53557008399144]) o)) o) o o) o)) (f [3723264, 18731265, 27051778,
    183423497, 17887910164]) o)) o) o (b o (b o o (b (b (b (b (f [39424, 1581826, 117842450, 4897760032])
    (b o o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b (f [2559376384, 32667692289,
    428747901464173621, 17054875848520756035]) o (b o (b o o (b (b (b (b (f [1269182113024, 42035722840066,
    2972601336743186, 20420209427679362525020248]) (b o o (b o (b o o (b o (b (b (f [3430515092224,
    101202751566850, 3085526356479902522677, 217291448519936096628742246507]) (b o o (b (b o o (b o (b (f
    [643871096726842624, 4102503435428868609, 6222722258685591607589398697870445,
    555224014174371350824138056619262843]) o o) o)) o o)) o) o (b o (b o o (b (f [15894490828586752,
    2530723111901504002, 6827396312730795782, 23733622565861846293955052905110128]) o o)) o)) o)) o)) o) o
    o) o o) o o)) o)) o)) o o)) o) o (b o (b o o (b (f [451291648, 18177892354, 55865507846,
    1423119505038213688]) (b o o (b o (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o
    (b (b o (f [6382140744244992, 201778274443086850, 73358278431596374035308348,
    2408133182719417045826043061769326]) o) o (f [45296684005176832, 1004394117909562113,
    3427332639217171720769318214, 5060665181889049041849624970431594])) o)) o)) o) o o) o (f
    [36162607492096, 17200266129153, 66971530584499735, 6050432423016107414820691])) (f [1394417929216,
    158842006777858, 20257188799364019267635, 35194062715244652971936847]) o)) o)) o)) o)) o)) o)) o)) o))
    o) o o) o (b o (b (b o (b o o (b (f [3631872, 104181250, 87063811, 72301961338920]) (b o o (b o (b (b
    (f [59379456, 27236098, 990283117596, 7880913785965621]) (b o o (b (b o o (b o (b o o (b o (b o o (b (b
    (f [299286824704, 101698469381889, 30596510032563691111481, 157431159317271827802186834]) o (b o (b (b
    o (b o o (b o (b o o (b o (b o o (f [1791371294212864, 525487146337017345, 397982379813761725970,
    1258847836140820379560487488336746])) o)) o)) o) o o) o)) (f [69841478314400185856,
    6068184887324648979970, 1007171119298768616138517, 3770252529868971056831000,
    1431664188756381383015616258573901]) o)) o)) o)) o o)) o) o o) o)) o)) o) o o) o)) (b o o (b o (b (b (b
    (b o o (b o (b (f [5522688, 13936641, 5745261070, 289207845356335]) o (b o (b o o (b (b (b (b (f
    [58514688, 1430130178, 520351321922851, 29463844567272650308]) (b o o (b o (b o o (b o (b (b o (b o o
    (b (b o o (b o (b (f [349687059796992, 1668768796523265, 103852627683705490905563718,
    5725652754914957393816105908071]) o (b o (b o o (b (b (b (b (f [103803107225949184,
    9424288095567781378, 442254683973970202197332905328219, 25819063320771380966216296287930174588]) o o) o
    o) o o) o o)) o)) o)) o o)) o) o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b o (f
    [4156735217130487717400465463950080, 67366955553791801272172164866406402,
    616191869837029658220393915260341774, 904680913705244166275831501655044909061682,
    7174386875995473448453625588183382860348378457619066]) o) o o) o)) o)) o) o o) o o) o o)) o)) o)) o))
    o) o o) o o) o o)) o)) o)) o o) o o) o (b o (b o o (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b
    o o (b o (b o o (b (b o o (b o (b (b o (b o o (b o (b o o (b o (b (b o (f [36020161997913856,
    32254847643954178, 13546200332560330444308279, 6144894529219899514740961352818800]) o) o o) o)) o)) o)
    o o) o)) (f [338357625195639076864, 56939332483417250545666, 33182850155819681120871189,
    103735131914429171245885974, 56670822114356584578369933710477391]) o)) o)) o)) o o) (f [1148825088,
    413619970, 1417514722328, 140555012843280184]) o) o (b o (b o o (b o (b o o (b o (b o o (b o (b o o (b
    o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b o (f [3949280567984582583277501696,
    72733627180579858174236816898, 841147438926193416576735537569565,
    324052365171386062973665822708794958115156, 29092697620690400546598466340003605447583751796]) o) o o)
    o)) o)) o) o o) o o) o o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) (b (b (b (b (b (b (b (b
    (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b o (f
    [93590006320450345984, 377116122505309703425, 124888089101474074882,
    467148892963858720603917306331285483673]) (f [14115078031082301184, 6988934176074255105,
    281682745029213559815, 51905432551539857844879700703476164761])) (f [296356871386772992,
    11924093280109135618, 1402937368738892672015, 2563231237113079399747145713751909269]) (f
    [10823625051224548608, 104849802191136945153, 746946074406616783758252857332078,
    1767944449077753305767421280896181397])) (f [21481728932579234457092564600081920,
    10828880471699301500117936969748225, 514638852525386192114575818408237826,
    16056903612149767272321536227287639974620922714, 4404790468195381533639945589865883018308916918556305])
    (f [8377144468793366016, 28511721307334420481, 98827957151654938118,
    1922423427834809549810359285313931921])) (f [169591999090067200, 2097961130386108162,
    15180209567349698156243956537963, 3118067811424609004880813546553997]) (f [12435854803896064,
    100484411203529217, 598807860790355265162031, 51968470200989671971913266532405901])) (f
    [143336812377318400, 707000815254457090, 5960350523746057475, 23733622565861846293955052905110153]) (f
    [339876405783346176, 2477033326341608961, 17405998234193082288147152921710,
    2425163853330251448240632758430857])) (f [27302789298023151227919291498240,
    160774998948922756277261105848066, 140314286047472244062448539205635,
    1939958658805507397454037156798218, 716285960863799252162082107545968373404383019141]) (f
    [235666938418152192, 327997064458985985, 1515449631079047426, 7911207521953948764651684301703301])) (f
    [39539697877146799938513063424, 3208999718716749136361277849345, 92989035463067846651635197468418,
    2885556141164000221934508137193774590730074, 4098253647897998320652804803524251498782264961]) (f
    [319720830236160, 19005413222519553, 3411033757159239698, 43408546073821392398637499597697])) (f
    [27857467949273344, 100182617962521346, 375099839488434179, 32556409555366044298978124698237]) (f
    [1264063604973312, 5221957113320961, 36048497469670620946977988462, 475242769612042219917819470461]))
    (f [101061573021696, 311555125938946, 12108846089616882971, 1096626506894664805681171400313]) (f
    [4746413400305664, 61195996234509825, 444151917824398888987975811182, 369633265253810615491637365881]))
    (f [3729910970474799791411697664, 5185515239267378182674632961, 141851164542924018929016578050,
    4345209059438705092142451154463866224218, 379542325906835671998248129811639719326325]) (f
    [211500585049344, 1160783265110529, 20417224645593350, 401930982165012892579976847989])) (f
    [386927755036672, 6031886038457089, 562354925024002, 133976994055004297526658949233]) (f
    [2397992175700087942819400704, 2249390810318945379064930305, 1936472283434870171274831878,
    26498780773691357316414700551, 85522626109683765404294754163566531879793])) o (f [66333569965056,
    513648145777665, 38184633596977682, 183781884849114262725183597])) (f [6134769386163865859229184,
    5020131284628908870983425, 199648047675233135023836418, 6190099619336681775167586396333887834,
    22273779921489462329743866441661723241]) (f [89095286999040, 340269087190017, 1404239052624902,
    551345654547342788175551081])) (f [113423029063168, 241233626081281, 137750771127298,
    183781884849114262725183589]) (f [685765188352, 912853472769, 218949678576903,
    20420209427679362525020261])) (f [197082380800, 4929974353666, 455666211140879,
    252101350959004475617377]) (f [9030455348736, 55259914343169, 4033794023905298,
    1008405403836017902469985])) (f [2331243928039404544, 127116394280059137, 7193580823040901634,
    225824761633594885768179479642, 231685574516089865777471576669]) (f [7712112056064, 23449198016001,
    71311911659270, 756304052877013426852445])) (f [544632513024, 4415192493826, 329582460964367,
    6224724715037147545945]) (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b (f
    [47403387510770287278682112, 24060943389269651352999551746, 274189116655524566905573778754080,
    192902690164920739462526399402581814, 130202954396904009136275659973910164429657469]) o o)) o) o o) o))
    o o)) o)) o)) (f [270183811840, 1102957160194, 5176170464771, 9337087072555721318997]) (f
    [129864064000, 539974433025, 38574640730642, 691636079448571949397])) (f [15010013184, 13298942722,
    877217172234, 345818039724285974609]) (f [367652386560, 465120961281, 990085381122,
    3112362357518573772881])) (f [2105190494252309248, 5822950088182933761, 39312746348226166018,
    4720495637428682584372473411, 6007342798293326966329065037]) (f [492025344, 14536377345, 1435131447314,
    4269358515114641485])) (f [27261555712, 86900321026, 278095940867, 12808075545343924809]) (f
    [5996808192, 7580046081, 524960849426, 1897492673384285001])) (b o o (b o (b o o (b o (b (b o (b o o (b
    (b o o (b o (b (f [8060058246400, 199797732059649, 2498742697448088351, 1681263909545600847893347433])
    o (b o (b o o (b (b (b (b (f [5994076551233536, 1279212198763526914, 497647238144217348,
    23733622565861846293955052905110142]) o o) o o) o o) o o)) o)) o)) o o)) o) o o) o)) o)) (f
    [2217424384, 18783680769, 1407986530322, 105416259632460101])) (f [1058186148077056, 1630625147633409,
    8946311930056450, 4486384256826080489266, 94032240838908948889153]) (f [757062144, 3331334145,
    18742776326, 158124389448690241])) (f [1110444544, 4026702337, 1463826946, 52708129816229949]) (f
    [127704832, 72940545, 3180441351, 5856458868469821])) (f [2041344, 75558658, 8403782159,
    144603922678073]) (f [162198528, 1118671617, 82372080146, 289207845356345])) (f [92853977088,
    52231850241, 394168572418, 215309508719811634, 248810177170646581]) (f [94162176, 315587073,
    1072421126, 216905884017205])) (f [4476160, 39567106, 2978415119, 892616806449]) (b o (b o o (b o (b o
    o (b (b o o (f [959985664, 5421464577, 518036208092709, 4688420683036273732])) o o)) o)) o)) (f
    [1852672, 8887042, 66452483, 2677850419757]) (f [1265664, 6505473, 469773842, 99179644973])) (f
    [1529668608, 21215850754, 18623581955, 257731702026, 895096297785385]) (f [2962176, 4071681, 16225794,
    892616806441])) (f [5860864, 4503553, 5325826, 99179644965]) (f [2560, 145665, 21668882, 2448879909]))
    (f [315904, 1117954, 4085507, 3673319969]) (f [130560, 365313, 25733138, 544195361])) (b o o (b (b o o
    (b o (b (b (b (b (b (b (b (b (b (b (b (b (f [52259651584, 7383855332866, 3445695312461491761,
    184005082642925941076570]) (b o o (b (b o o (b o (b (b (b (b (b (b (b o o (f
    [20521275083084956906556980992, 6859808787029829302350125629697, 16686999053502599060151608049159,
    92748595099354181899964969828035474743, 107823022891335797082897051256792787529757007489])) o o) o o) o
    (f [57054757076736, 21704976572962305, 157306058803484422377783, 13381928197085785391675737502837])) o
    o) o o) o o) o)) o o)) o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o)) (f [36864,
    2306818, 3390957845, 97819156003]) o)) (f [17664, 164865, 12482834, 15116317])) (f [358912, 4976385,
    15720706, 142548234, 3975650841]) (f [3072, 17409, 229382, 45349401])) (f [5632, 64513, 8194,
    15116309]) (f [223744, 359937, 310790, 4273671, 107495189])) (b o o (b (b o o (b o (b (b (b (b (b (b (b
    (b (b (b (b (b (f [284955136, 286194499330, 151537435896287025, 252407520772189219406]) (b o o (b (b o
    o (b o (b (b (b (b (b (b (b o o (f [194319996989184, 37751498714146305, 7348973806908913279555395,
    17684956912726793298407090879093])) o o) o o) o (f [11150060615424, 3243655426340865,
    1722712514006355938871, 73426217816657258664887448425])) o o) o o) o o) o)) o o)) o) o o) o o) o o) o
    o) o o) o o) o o) o o) o o) (b o o (b (b o o (b o (b o o (f [120131522048, 11136157654785,
    58467278286348, 24260902572215584, 127243660403953704757])) o)) o o)) o) o o) o)) (b o o (b o (b (b (b
    (b (b (b (b (b (b (b (b (b (b (b (b (b (b o o (b o (b o o (b o (b o o (b (b o o (f [1148657797381632,
    22526816509961985, 1092477060915819349781525591, 10762142441580474834132799358835])) o o)) o)) o)) o o)
    o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o o) o)) o)) (f [13824, 26625,
    58886, 559633])) (f [1024, 4353, 18946, 195594, 227853]) (f [768, 3585, 15110, 61965])) (f [1024, 2305,
    1282, 20489]) (b o (b (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (f [231364608, 19149895425,
    8459476681584178, 2178458095148167494]) o (b o (b (f [6809348908435200, 5434359751445505,
    6831610124700221721, 51466809685152056613, 25887547436872212238876236]) o (b o (b o o (b (b (b (b (f
    [2335747237120, 117124521430018, 53433541191389153838, 437952956775868589901801825]) o o) o o) o o) o
    o)) o)) o)) o o) o o) o o) o o) o o) o o) o o) (b o o (b o (b o o (b o (b o o (b o (b o o (b (b (b (b o
    (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b (f
    [101163731690846464, 9586054606747288065, 376906166538239460111233554918491,
    6005366639712834231407726737530643837]) o o) o)) o)) o)) o)) o o) o o) o o) o)) o)) o) o o) o o) o o))
    o)) o)) o)) o) o o) o (b o (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b
    (b (f [437750886144, 15515970252033, 3374499909231120, 43109331013989765330598486]) o o) o o)) o)) o))
    o o) o o) o o) o)) o)) o) o o) o)) o o)) o) o (b o (b o o (b (b (b (b (b (b (b (b (b (b (b (b (b (b (b
    (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (f [543113109526070911236719872,
    36884108078293009650688127745, 1791871795413696896369360390, 15772352746125071825221661855766,
    27213703371478572017600394669510608089429875])) o o) (f [313984527839232, 1288645268962306,
    112250499651157006, 74431663363891276403699416171]) o) o o) o)) o)) o) o o) o o) o o) o o) o (f
    [959985664, 24567478785, 40775470481438, 3882832229795620420])) o o) o o) o o) o o) o o) o o) o o) (b o
    o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b (b o (b o o (b (b (b (b (b (b (b (f [7926345441280,
    14370553842717442, 26248874116219826462, 1096626506894664805681171400298]) o o) o o) o o) o o) o o) o
    o) o o)) o) o o) o)) o o)) o) o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o
    (b o o (b o (b o o (b (f [10068100106249800714744553984, 416497530714085127854058563330,
    8299619134942536702849097921036, 1541048722098029634977976109264330549,
    4613559834473657512838254154299140707443706739]) (b o o (b o (b o o (f [111498705514774528,
    16001446682135327745, 317919584732254714084382, 1152399229031291870050928679948131963])) o)) o)) o))
    o)) o o) (f [36530951295229359491584, 884439447620986482437890, 175661542127789656988958478,
    52375687973900574724784756516, 21062102056557419266276042662425927259]) o) o o) o)) o)) o) o o) o o) (b
    o o (b o (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o (b o o (f
    [6382140744244992, 2388681072243123201, 14359758662637184368697134,
    53171434744276882781149856498969711])) o)) o)) o) o o) o (f [1464929336320, 1240016003073,
    4023273487027735, 6806736475893120841673304])) (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b o o
    (b o (b o o (f [227057145297812224, 47176160406463119873, 926135322820891252856817568454996,
    3529261908628642918334994061566147701])) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o) o o) o
    (b o (b (b o (b o o (b (f [322560, 11019010, 171628201504, 4297784624429]) (b o o (b o (b (b (b (b (f
    [835609344, 16447628289, 158348443613801269, 6815785392171451970]) o (b o (b o o (b o (b o o (b (b (f
    [441007833323477557504, 43123694643164324001537, 276478886494853031931741211,
    566292815645561455722636992050, 37216026950364699307276734613186389]) o (b o (b (b o (b o o (b (f
    [1707913013844480, 18060799150961410, 12971756785160225563106259288, 2942531467336769504339399673445])
    (b o o (b o (b (b (b (b (f [421928025676478464, 4190806536632523009,
    2504031381962339841034171564460397, 445041384503503744605700362912733306]) o o) o o) o o) o o) o)) o))
    o) o o) o)) (b o o (b o (b (f [22232630048512, 1153222508982273, 2331108240346885,
    4962110890926085093579960922]) o (b o (b o o (b o (b o o (b o (b o o (b o (b o o (f [36020161997913856,
    7101562470599014401, 1094040898157545577774677814, 122714108883330760881208306037562481])) o)) o)) o))
    o)) o)) o)) o)) o)) o o) (b o o (b (b o o (b o (b o o (b o (b o o (b (b (b (b o (b o o (b o (b o o (b o
    (b (f [8538003028015872, 501360355775750145, 54051505987148206593363007312,
    2686486637999641787363002949957230]) o o) o)) o)) o) o o) o o) o o)) o)) o)) o o)) o) o o) o)) o)) o) o
    o) o)) (b o o (b o (b (f [268288, 9432321, 22452997, 297538935330]) o (b o (b o o (b o (b o o (b o (b o
    o (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b o o (f [11719434692352, 108487822476801,
    28210912540216288155451, 503480825972197822278597720])) (f [687279057869258556664576,
    1836082899734279502348033, 48514582247499014041095682, 19014337079529228901999814165,
    66427663570627327008103789874164601684]) o)) o)) o)) o o) (f [16900816384, 7805079298, 30478745836568,
    1264995115589523261]) o) o (f [648154624, 63026024961, 9040472243975860790, 7358204227383587897])) o))
    o)) o)) o)) o)) o)) o)) o)) (b o o (b (b (b (b (b (b (b (b (b (b (b (b o o (b o (b (b o (b o o (b (b (b
    (b (f [101200905984, 4260536794882, 408304494454806, 138673033929438675888212]) o o) o o) o o) o o)) o)
    o (f [301563648, 11187961857, 14006772732876855, 458223449181824829])) o)) o o) o o) o o) o o) (f
    [36864, 1171714, 9653514, 11019960355]) o) o o) o o) o o) o o) o (b o (b (b (f [24064, 141826, 1619465,
    136048666]) (b o o (b (b (f [205824, 2120961, 11859768350, 66663958820]) o (b o (b (b (b (b o o (f
    [9307439625984, 750415748785665, 663527572539142, 15811696552910708516, 9622169604839246918197])) o o)
    (b o o (b (b (f [459817984, 1668928257, 631329023006, 70855922112353080]) o (b o (b (b (f [167288320,
    674748418, 42902124118045, 7010181265558608962]) (b o o (b (b (f [24718059264, 363613928961,
    549644555609468719, 4837815695182683766860]) o (b o (b (b (f [2284659797753723825493504,
    8396996321386859684929282, 14691463938633975634390793, 713285686252649391108074565416577616,
    2623759179522304253600270181110077270]) (b o o (b (b (f [10616943504384, 391587038497281,
    8711874774155274, 14886332672778255280739883104]) o (b o (b (b (f [16789118505167104,
    33003995309988610, 48160730517461924320300, 8642955741312428585527516173930]) (b o o (b (b (f
    [2195466469114624, 404222395782076929, 131975511162241687684061718351,
    16894074886872073512298190124744820]) o (b o (b (b (f [1285223778230036224, 5758025525699628802,
    9454411563978624518469676, 656174434588402622845904103295606910]) o o) o (f [2066552519787169536,
    13418870410723224321, 37377229408244810754, 5767270283504428649431077855941795961])) o)) (f
    [2440158239786496, 47901112321995010, 12904429345135964435296378194, 82667610325638937046166231193199])
    o)) o) o (f [190249817295360, 33228867380399361, 716907725961027316768,
    931774156185009312016681581925])) o)) (f [151762899841536, 705329328939778, 43200754745683278856854354,
    3888842332716093463158009435]) o)) o) o (b o (b o o (b (b (b (b (f [45131862188544, 6370942811694850,
    312353193112876562, 535907976220017190106635797351]) o o) o o) o o) o o)) o)) o)) (f [341380833280,
    2195086841089, 1906902255874, 28011261217667163957319]) o)) o) o (f [660178944, 14529692673,
    26534142287960620, 2609064476230281789])) o)) (f [14120448, 175678210, 134789722894,
    22775117821827635]) o)) o) o (f [23663104, 120412929, 1499758604, 53557008399145])) o)) o o)) o) o (f
    [37632, 207873, 8439311, 117572885])) o)) (b o o (b o (b (b (b (b (f [39424, 3601665, 271309585,
    8571080225]) o (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b (f [2559376384, 131188239874,
    1598817429290771508, 116915958885411207748]) (b o o (b o (b (b (b (b (f [14235990517504,
    463110781704705, 3762539096018384955469641, 399034216193633495583406681]) o (b o (b o o (b o (b o o (b
    (b (f [122518395904, 43952976514305, 1230192769380077866546, 80741508077044199423930724716]) o (b o (b
    (b o (b o o (b (f [321935548363421184, 8425852166497751554, 10252412669777853275220853329101420,
    1909976736477448934284659438669546108]) o o)) o) o o) o)) (b o o (b o (b (f [15894490828586752,
    2578406584387265025, 6970446730188078853, 23733622565861846293955052905110129]) o o) o)) o)) o)) o)) o
    o) o o) o o) o)) o)) o) o o) o)) (b o o (b o (b (f [451291648, 19531768065, 59927134981,
    1423119505038213689]) o (b o (b o o (b o (b o o (b o (b o o (b o (b (b (b (b o o (b o (b o o (b o (b o
    o (b (b o o (f [37320933651281105410822598919168, 2098661289089186292533537318624001,
    1443608172876336431508665312145453372467, 724009474742832137553237001667126031190075,
    24561965093880094490787264760541898712693449943151])) (f [67259424814362112, 1128514059215028994,
    522379612744577308454191, 5907937193808542531238872944329835]) o)) o)) o)) o o) (f [36162607492096,
    17200266129154, 66971530584499736, 6050432423016107414820692]) o) o (f [1394417929216, 158842006777857,
    20257188799364019267638, 35194062715244652971936848])) o)) o)) o)) o)) o)) o)) o)) o)) o o) (b o o (b
    (b o o (b o (b (f [1404160, 4946433, 71491175199, 907310087209]) o (b o (b o o (b (b (f [7422208,
    646901505, 2020106075677, 39404568929828918]) o (b o (b (b o (b o o (b o (b o o (b o (b (b (f
    [299286824704, 1220911705858, 387627008626274330682, 1762338539617637664985171]) (b o o (b (b o o (b o
    (b o o (b o (b o o (b o (f [1791371294212864, 525487146337017346, 397982379813761725973,
    1258847836140820379560487488336747]) o)) o)) o)) o o)) o) o (f [65214738432, 4368080789505,
    14212029858592437298, 1164195719172056215003214])) o)) o)) o) o o) o)) o o)) o)) o)) o o)) o) o (b o (b
    o o (b (b (b (b o (b o o (b (f [788736, 27149314, 13069008913, 723019613391152]) (b o o (b o (b (b (b
    (b (f [2566679104870144, 5459306150860052481, 315913039819490188561, 591678524365425812721958,
    34844957519563804701083777093]) o (b o (b o o (b o (b o o (b (b o o (b o (b (b o (b o o (b (f
    [18404582094336, 1305165303863554, 83740093761283327638802761, 4797854769248534718056028061288]) (b o o
    (b o (b (b (b (b (f [103803107225949184, 13510201620496631553, 630563911313582953661275119107934,
    36719754117369277461794030759905324669]) o o) o o) o o) o o) o)) o)) o) o o) o)) (b o o (b o (b (b (b
    (b o o (b o (b o o (b o (b o o (b (b o o (f [78908586040748800, 1547789549676116481,
    265342703013193846799, 1281615618556539699873572856875954555])) o o)) o)) o)) o o) o o) o o) o)) o))
    o)) o)) o o) o o) o o) o)) o)) o) o o) o o) (b o o (b o (b o o (b o (b o o (b o (b o o (b (b (b (b o (b
    o o (b o (b o o (b o (b (b o (b o o (b (b o o (b o (b o o (b o (b o o (b (b o o (f [36020161997913856,
    32254847643954177, 13546200332560330444308282, 6144894529219899514740961352818801])) o o)) o)) o)) o
    o)) o) o (f [8654868708139276288, 924666825437786365953, 467429551267363185353490,
    2478297729133699601074713, 1197380673976901065568473354299472])) o)) o)) o) o o) o (f [1148825088,
    413619969, 1417514722327, 140555012843280185])) (b o o (b o (b o o (b o (b o o (b o (b o o (b o (b o o
    (b o (b (b (b (b o o (b o (b o o (b o (b o o (b (b o o (f [1614120176294539215482351544576,
    31618166498372373749654863041537, 365306398508052729562687019982819098,
    142544823850864913395924554173167786514892115, 12329854010150388518114357644854115308413957700725])) o
    o)) o)) o)) o o) o o) o o) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) o)) (f [768, 513, 258,
    2053])))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 16384 in
theorem approved : valid rules=true := by decide +kernel

end TriCount

/-
# Verified numbers of words for the reflection walk

One traversal counts admissible words for all lengths up to 39.
Split at short suffixes to limit the memory needed for each check.
The inequality in each conclusion is all the argument needs.
-/

namespace TriCount

theorem branch {T : Exclusions} {k x y z u : ℕ} {w : List ℕ}
    (a : collect T k (0::w)=x) (b : collect T k (1::w)=y) (c : collect T k (2::w)=z)
    (e : reject T w=false) (h : 1+base*(x+y+z)=u) : collect T (k+1) w=u := by
  rw [collect,e]
  simp only [Bool.false_eq_true,↓reduceIte,a,b,c,h]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 32768 in
theorem packed_count : collect rules 39 []=
    0xe9f0000000000000dcf0000000000000d090000000000000c470000000000000b890000000000000acb0000000000000a17000000000000096700000000000008bf0000000000000819000000000000077300000000000006d7000000000000064300000000000005bb000000000000053b00000000000004c3000000000000045500000000000003f1000000000000038f000000000000033300000000000002db0000000000000283000000000000023100000000000001e50000000000000199000000000000015b000000000000012300000000000000f300000000000000c9000000000000009f000000000000007d000000000000005f0000000000000045000000000000003100000000000000230000000000000015000000000000000d000000000000000700000000000000030000000000000001 := by
  have suffix000 : collect rules 36 [0,0,0]=
      0x2b50000000000000297000000000000027f00000000000002630000000000000235000000000000021b00000000000001ff00000000000001e300000000000001c700000000000001a7000000000000018d000000000000016b000000000000014b00000000000001370000000000000121000000000000010d00000000000000fd00000000000000e700000000000000d500000000000000bf00000000000000ab000000000000009900000000000000870000000000000071000000000000005f000000000000004d000000000000004100000000000000350000000000000027000000000000001f00000000000000170000000000000011000000000000000d0000000000000009000000000000000500000000000000030000000000000001 :=
    by decide +kernel
  have suffix100 : collect rules 36 [1,0,0]=
      0x6e0000000000000066000000000000005f000000000000005b00000000000000560000000000000049000000000000004600000000000000420000000000000040000000000000003d00000000000000360000000000000034000000000000002c00000000000000260000000000000023000000000000001f000000000000001c000000000000001b000000000000001800000000000000170000000000000013000000000000000f000000000000000d000000000000000d000000000000000b000000000000000b00000000000000080000000000000008000000000000000800000000000000050000000000000005000000000000000300000000000000020000000000000002000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix200 : collect rules 36 [2,0,0]=
      0x6e0000000000000066000000000000005f000000000000005b00000000000000560000000000000049000000000000004600000000000000420000000000000040000000000000003d00000000000000360000000000000034000000000000002c00000000000000260000000000000023000000000000001f000000000000001c000000000000001b000000000000001800000000000000170000000000000013000000000000000f000000000000000d000000000000000d000000000000000b000000000000000b00000000000000080000000000000008000000000000000800000000000000050000000000000005000000000000000300000000000000020000000000000002000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix00 : collect rules 37 [0,0]=
      0x3910000000000000363000000000000033d000000000000031900000000000002e100000000000002ad000000000000028b00000000000002670000000000000247000000000000022100000000000001f900000000000001d300000000000001a300000000000001830000000000000167000000000000014b0000000000000135000000000000011d000000000000010500000000000000ed00000000000000d100000000000000b700000000000000a1000000000000008b000000000000007500000000000000630000000000000051000000000000004500000000000000370000000000000029000000000000002100000000000000170000000000000011000000000000000d0000000000000009000000000000000500000000000000030000000000000001 :=
    branch suffix000 suffix100 suffix200 (by decide +kernel) (by decide +kernel)
  have suffix010 : collect rules 36 [0,1,0]=
      0x0 :=
    by decide +kernel
  have suffix110 : collect rules 36 [1,1,0]=
      0x0 :=
    by decide +kernel
  have suffix210 : collect rules 36 [2,1,0]=
      0x10400000000000000f600000000000000e900000000000000d900000000000000cb00000000000000bf00000000000000ad00000000000000a2000000000000009a00000000000000900000000000000088000000000000007d00000000000000720000000000000066000000000000005b000000000000005100000000000000490000000000000044000000000000003e00000000000000370000000000000034000000000000002a0000000000000024000000000000002000000000000000190000000000000016000000000000001500000000000000100000000000000010000000000000000e0000000000000008000000000000000800000000000000060000000000000003000000000000000300000000000000020000000000000001 :=
    by decide +kernel
  have suffix10 : collect rules 37 [1,0]=
      0x10400000000000000f600000000000000e900000000000000d900000000000000cb00000000000000bf00000000000000ad00000000000000a2000000000000009a00000000000000900000000000000088000000000000007d00000000000000720000000000000066000000000000005b000000000000005100000000000000490000000000000044000000000000003e00000000000000370000000000000034000000000000002a0000000000000024000000000000002000000000000000190000000000000016000000000000001500000000000000100000000000000010000000000000000e00000000000000080000000000000008000000000000000600000000000000030000000000000003000000000000000200000000000000010000000000000001 :=
    branch suffix010 suffix110 suffix210 (by decide +kernel) (by decide +kernel)
  have suffix020 : collect rules 36 [0,2,0]=
      0x0 :=
    by decide +kernel
  have suffix120 : collect rules 36 [1,2,0]=
      0x10400000000000000f600000000000000e900000000000000d900000000000000cb00000000000000bf00000000000000ad00000000000000a2000000000000009a00000000000000900000000000000088000000000000007d00000000000000720000000000000066000000000000005b000000000000005100000000000000490000000000000044000000000000003e00000000000000370000000000000034000000000000002a0000000000000024000000000000002000000000000000190000000000000016000000000000001500000000000000100000000000000010000000000000000e0000000000000008000000000000000800000000000000060000000000000003000000000000000300000000000000020000000000000001 :=
    by decide +kernel
  have suffix220 : collect rules 36 [2,2,0]=
      0x0 :=
    by decide +kernel
  have suffix20 : collect rules 37 [2,0]=
      0x10400000000000000f600000000000000e900000000000000d900000000000000cb00000000000000bf00000000000000ad00000000000000a2000000000000009a00000000000000900000000000000088000000000000007d00000000000000720000000000000066000000000000005b000000000000005100000000000000490000000000000044000000000000003e00000000000000370000000000000034000000000000002a0000000000000024000000000000002000000000000000190000000000000016000000000000001500000000000000100000000000000010000000000000000e00000000000000080000000000000008000000000000000600000000000000030000000000000003000000000000000200000000000000010000000000000001 :=
    branch suffix020 suffix120 suffix220 (by decide +kernel) (by decide +kernel)
  have suffix0 : collect rules 38 [0]=
      0x599000000000000054f000000000000050f00000000000004cb0000000000000477000000000000042b00000000000003e500000000000003ab000000000000037b0000000000000341000000000000030900000000000002cd0000000000000287000000000000024f000000000000021d00000000000001ed00000000000001c700000000000001a50000000000000181000000000000015b0000000000000139000000000000010b00000000000000e900000000000000cb00000000000000a7000000000000008f000000000000007b00000000000000650000000000000057000000000000004500000000000000310000000000000027000000000000001d0000000000000013000000000000000f0000000000000009000000000000000500000000000000030000000000000001 :=
    branch suffix00 suffix10 suffix20 (by decide +kernel) (by decide +kernel)
  have suffix001 : collect rules 36 [0,0,1]=
      0x780000000000000073000000000000006c000000000000005e000000000000005b00000000000000570000000000000053000000000000004f000000000000004a0000000000000046000000000000003e00000000000000350000000000000032000000000000002e000000000000002a000000000000002900000000000000240000000000000022000000000000001e00000000000000190000000000000016000000000000001300000000000000100000000000000010000000000000000d000000000000000c000000000000000b0000000000000007000000000000000700000000000000050000000000000004000000000000000400000000000000030000000000000002000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix101 : collect rules 36 [1,0,1]=
      0xaa00000000000000a30000000000000099000000000000008f0000000000000088000000000000007f00000000000000770000000000000072000000000000006a0000000000000065000000000000005f0000000000000056000000000000004f00000000000000480000000000000040000000000000003a00000000000000350000000000000030000000000000002b000000000000002900000000000000230000000000000020000000000000001d000000000000001600000000000000140000000000000013000000000000000f000000000000000f000000000000000d00000000000000080000000000000008000000000000000600000000000000030000000000000003000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix201 : collect rules 36 [2,0,1]=
      0x0 :=
    by decide +kernel
  have suffix01 : collect rules 37 [0,1]=
      0x1220000000000000116000000000000010500000000000000ed00000000000000e300000000000000d600000000000000ca00000000000000c100000000000000b400000000000000ab000000000000009d000000000000008b00000000000000810000000000000076000000000000006a0000000000000063000000000000005900000000000000520000000000000049000000000000004200000000000000390000000000000033000000000000002d00000000000000260000000000000021000000000000001f000000000000001a00000000000000160000000000000014000000000000000d000000000000000c000000000000000a000000000000000600000000000000050000000000000004000000000000000200000000000000020000000000000001 :=
    branch suffix001 suffix101 suffix201 (by decide +kernel) (by decide +kernel)
  have suffix11 : collect rules 37 [1,1]=
      0x0 :=
    by decide +kernel
  have suffix021 : collect rules 36 [0,2,1]=
      0x116000000000000010500000000000000ed00000000000000e300000000000000d600000000000000ca00000000000000c100000000000000b400000000000000ab000000000000009d000000000000008b00000000000000810000000000000076000000000000006a0000000000000063000000000000005900000000000000520000000000000049000000000000004200000000000000390000000000000033000000000000002d00000000000000260000000000000021000000000000001f000000000000001a00000000000000160000000000000014000000000000000d000000000000000c000000000000000a000000000000000600000000000000050000000000000004000000000000000200000000000000020000000000000001 :=
    by decide +kernel
  have suffix121 : collect rules 36 [1,2,1]=
      0x24b0000000000000225000000000000020b00000000000001ee00000000000001d000000000000001b0000000000000018e000000000000016900000000000001430000000000000124000000000000010d00000000000000f900000000000000e700000000000000d600000000000000c200000000000000af000000000000009c000000000000008b000000000000007c00000000000000710000000000000065000000000000005c000000000000005100000000000000460000000000000039000000000000002d0000000000000024000000000000001d000000000000001800000000000000140000000000000010000000000000000c00000000000000090000000000000006000000000000000400000000000000020000000000000001 :=
    by decide +kernel
  have suffix221 : collect rules 36 [2,2,1]=
      0x0 :=
    by decide +kernel
  have suffix21 : collect rules 37 [2,1]=
      0x361000000000000032a00000000000002f800000000000002d100000000000002a6000000000000027a000000000000024f000000000000021d00000000000001ee00000000000001c10000000000000198000000000000017a000000000000015d00000000000001400000000000000125000000000000010800000000000000ee00000000000000d400000000000000be00000000000000aa000000000000009800000000000000890000000000000077000000000000006700000000000000580000000000000047000000000000003a000000000000003100000000000000250000000000000020000000000000001a0000000000000012000000000000000e000000000000000a0000000000000006000000000000000400000000000000020000000000000001 :=
    branch suffix021 suffix121 suffix221 (by decide +kernel) (by decide +kernel)
  have suffix1 : collect rules 38 [1]=
      0x483000000000000044000000000000003fd00000000000003be00000000000003890000000000000350000000000000031900000000000002de00000000000002a2000000000000026c0000000000000235000000000000020500000000000001de00000000000001b6000000000000018f000000000000016b00000000000001470000000000000126000000000000010700000000000000ec00000000000000d100000000000000bc00000000000000a4000000000000008d00000000000000790000000000000066000000000000005400000000000000470000000000000039000000000000002d0000000000000026000000000000001c0000000000000014000000000000000f000000000000000a0000000000000006000000000000000400000000000000020000000000000001 :=
    branch suffix01 suffix11 suffix21 (by decide +kernel) (by decide +kernel)
  have suffix002 : collect rules 36 [0,0,2]=
      0x780000000000000073000000000000006c000000000000005e000000000000005b00000000000000570000000000000053000000000000004f000000000000004a0000000000000046000000000000003e00000000000000350000000000000032000000000000002e000000000000002a000000000000002900000000000000240000000000000022000000000000001e00000000000000190000000000000016000000000000001300000000000000100000000000000010000000000000000d000000000000000c000000000000000b0000000000000007000000000000000700000000000000050000000000000004000000000000000400000000000000030000000000000002000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix102 : collect rules 36 [1,0,2]=
      0x0 :=
    by decide +kernel
  have suffix202 : collect rules 36 [2,0,2]=
      0xaa00000000000000a30000000000000099000000000000008f0000000000000088000000000000007f00000000000000770000000000000072000000000000006a0000000000000065000000000000005f0000000000000056000000000000004f00000000000000480000000000000040000000000000003a00000000000000350000000000000030000000000000002b000000000000002900000000000000230000000000000020000000000000001d000000000000001600000000000000140000000000000013000000000000000f000000000000000f000000000000000d00000000000000080000000000000008000000000000000600000000000000030000000000000003000000000000000200000000000000010000000000000001 :=
    by decide +kernel
  have suffix02 : collect rules 37 [0,2]=
      0x1220000000000000116000000000000010500000000000000ed00000000000000e300000000000000d600000000000000ca00000000000000c100000000000000b400000000000000ab000000000000009d000000000000008b00000000000000810000000000000076000000000000006a0000000000000063000000000000005900000000000000520000000000000049000000000000004200000000000000390000000000000033000000000000002d00000000000000260000000000000021000000000000001f000000000000001a00000000000000160000000000000014000000000000000d000000000000000c000000000000000a000000000000000600000000000000050000000000000004000000000000000200000000000000020000000000000001 :=
    branch suffix002 suffix102 suffix202 (by decide +kernel) (by decide +kernel)
  have suffix012 : collect rules 36 [0,1,2]=
      0x116000000000000010500000000000000ed00000000000000e300000000000000d600000000000000ca00000000000000c100000000000000b400000000000000ab000000000000009d000000000000008b00000000000000810000000000000076000000000000006a0000000000000063000000000000005900000000000000520000000000000049000000000000004200000000000000390000000000000033000000000000002d00000000000000260000000000000021000000000000001f000000000000001a00000000000000160000000000000014000000000000000d000000000000000c000000000000000a000000000000000600000000000000050000000000000004000000000000000200000000000000020000000000000001 :=
    by decide +kernel
  have suffix112 : collect rules 36 [1,1,2]=
      0x0 :=
    by decide +kernel
  have suffix212 : collect rules 36 [2,1,2]=
      0x24b0000000000000225000000000000020b00000000000001ee00000000000001d000000000000001b0000000000000018e000000000000016900000000000001430000000000000124000000000000010d00000000000000f900000000000000e700000000000000d600000000000000c200000000000000af000000000000009c000000000000008b000000000000007c00000000000000710000000000000065000000000000005c000000000000005100000000000000460000000000000039000000000000002d0000000000000024000000000000001d000000000000001800000000000000140000000000000010000000000000000c00000000000000090000000000000006000000000000000400000000000000020000000000000001 :=
    by decide +kernel
  have suffix12 : collect rules 37 [1,2]=
      0x361000000000000032a00000000000002f800000000000002d100000000000002a6000000000000027a000000000000024f000000000000021d00000000000001ee00000000000001c10000000000000198000000000000017a000000000000015d00000000000001400000000000000125000000000000010800000000000000ee00000000000000d400000000000000be00000000000000aa000000000000009800000000000000890000000000000077000000000000006700000000000000580000000000000047000000000000003a000000000000003100000000000000250000000000000020000000000000001a0000000000000012000000000000000e000000000000000a0000000000000006000000000000000400000000000000020000000000000001 :=
    branch suffix012 suffix112 suffix212 (by decide +kernel) (by decide +kernel)
  have suffix22 : collect rules 37 [2,2]=
      0x0 :=
    by decide +kernel
  have suffix2 : collect rules 38 [2]=
      0x483000000000000044000000000000003fd00000000000003be00000000000003890000000000000350000000000000031900000000000002de00000000000002a2000000000000026c0000000000000235000000000000020500000000000001de00000000000001b6000000000000018f000000000000016b00000000000001470000000000000126000000000000010700000000000000ec00000000000000d100000000000000bc00000000000000a4000000000000008d00000000000000790000000000000066000000000000005400000000000000470000000000000039000000000000002d0000000000000026000000000000001c0000000000000014000000000000000f000000000000000a0000000000000006000000000000000400000000000000020000000000000001 :=
    branch suffix02 suffix12 suffix22 (by decide +kernel) (by decide +kernel)
  exact branch suffix0 suffix1 suffix2 (by decide +kernel) (by decide +kernel)

theorem count10 : Bound 10 159 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count21 : Bound 21 911 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count23 : Bound 23 1109 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count25 : Bound 25 1339 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count27 : Bound 27 1603 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count29 : Bound 29 1907 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count31 : Bound 31 2239 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count33 : Bound 33 2583 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count35 : Bound 35 2953 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count37 : Bound 37 3337 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

theorem count39 : Bound 39 3743 :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)

end TriCount

/-
# The growth bound

At every five steps in k, concatenation costs 159 choices while
the lower bound has an exponential factor 3^5 = 243.
-/

namespace TriCount

theorem sparse (k : ℕ) (lo : 15≤k) :
    ∃ a, Bound (2*k+1) a ∧ 400*(k+1)*a < 3^k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k<20
    · interval_cases k
      · exact ⟨_,count31,by decide⟩
      · exact ⟨_,count33,by decide⟩
      · exact ⟨_,count35,by decide⟩
      · exact ⟨_,count37,by decide⟩
      exact ⟨_,count39,by decide⟩
    obtain ⟨a,c,r⟩ := ih (k-5) (by omega) (by omega)
    let i := k-5
    have e : k=i+5 := by unfold i; omega
    refine ⟨a*159,?_,?_⟩
    · rw [show 2*k+1=2*(k-5)+1+10 by omega]
      exact compose c count10
    have u : 400*(k+1)*159≤400*(i+1)*243 := by omega
    calc
      400*(k+1)*(a*159) = 400*(k+1)*159*a := by ring
      _ ≤ 400*(i+1)*243*a := Nat.mul_le_mul_right _ u
      _ = 400*(i+1)*a*243 := by ring
      _ < 3^i*243 := Nat.mul_lt_mul_of_pos_right r (by decide)
      _ = 3^k := by rw [e,pow_add]; rfl

theorem band_index {N j : ℕ} (lo : 3*9^j ≤ N) :
    ∃ k, j≤k ∧ 3*9^k≤N ∧ N<3*9^(k+1) := by
  have p : 0 < 9^j := by positivity
  have k := Nat.le_log_of_pow_le (b:=9) (by decide) (show 9^j≤N/3 by omega)
  have a := Nat.pow_log_le_self 9 (show N/3≠0 by omega)
  have b := Nat.lt_pow_succ_log_self (b:=9) (by decide) (N/3)
  exact ⟨_,k,by omega,by omega⟩

theorem upper_low {n : ℕ} (g : Gap n) (lo : radius n < 3*9^15)
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) :
    S.card ≤ 22884 :=
  few (k:=14) g lo count29 S s

theorem upper_high {n k : ℕ} (g : Gap n) (h : 15≤k) (hi : radius n<3*9^(k+1))
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) :
    400*(k+1)*S.card < 12*3^k := by
  obtain ⟨a,c,r⟩ := sparse k h
  calc
    400*(k+1)*S.card ≤ 400*(k+1)*(12*a) := Nat.mul_le_mul_left _ (few g hi c S s)
    _ = 12*(400*(k+1)*a) := by ring
    _ < 12*3^k := Nat.mul_lt_mul_of_pos_left r (by decide)

end TriCount

/-
# Finite range

This is the bitset lemma and finite computation from PR #287155,
with names adjusted for this namespace.
-/

namespace TriCount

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

end TriCount

/-- In the finite middle range it suffices that r₃(N) exceeds 12·2000. -/
def H1 : Prop := ∀ N : ℕ, N%12=2 → Squarefree N →
    12000000002<N → N<3*9^15 →
    ∃ S : Finset (ℤ × ℤ × ℤ), 24000 < S.card ∧
      ∀ t ∈ S, t.1^2+t.2.1^2+t.2.2^2=(N:ℤ)

/-- On each subsequent geometric interval a lower
bound of order √N / log N suffices. -/
def H2 : Prop := ∀ N k : ℕ, N%12=2 → Squarefree N →
    15≤k → 3*9^k≤N → N<3*9^(k+1) →
    ∃ S : Finset (ℤ × ℤ × ℤ), 12*3^k < 400*(k+1)*S.card ∧
      ∀ t ∈ S, t.1^2+t.2.1^2+t.2.2^2=(N:ℤ)

open TriCount

theorem all_indices (a : H1) (b : H2) (n : ℕ) (sq : Squarefree (6*n+1)) :
    Filled n := by
  by_contra g
  have lo : 1000000000<n := by
    by_contra! h
    exact small h g
  have s : Squarefree (radius n) := by
    rw [show radius n=2*(6*n+1) by unfold radius; omega]
    have h : Nat.Coprime 2 (6*n+1) := Nat.coprime_two_left.mpr ⟨3*n,by omega⟩
    exact (Nat.squarefree_mul h).mpr ⟨Nat.prime_two.squarefree,sq⟩
  have r : radius n%12=2 := by unfold radius; omega
  by_cases h : radius n<3*9^15
  · obtain ⟨S,u,v⟩ := a _ r s (by unfold radius; omega) h
    exact (show ¬ (24000 < S.card) from not_lt.mpr
      ((upper_low g h S v).trans (by decide))) u
  obtain ⟨k,j,x,y⟩ := band_index (le_of_not_gt h)
  obtain ⟨S,u,v⟩ := b _ k r s j x y
  exact (not_lt_of_ge (upper_high g j y S v).le) u

theorem all_squarefree (a : H1) (b : H2) (m : ℕ) (hm : m%6=1) (s : Squarefree m) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x := by
  let n := m/6
  have e : m=6*n+1 := by unfold n; omega
  rw [e] at s ⊢
  push_cast
  exact all_indices a b n s

theorem primitive (a : H1) (b : H2) : OMA.R_OeisA240088_conjecture_R3.H1 :=
  fun m hm s _ => all_squarefree a b m hm s

theorem product (a : H1) (b : H2) : OMA.R_OeisA240088_conjecture_R3.H2 := by
  intro u v _ _ i j s t p _ _
  have r := all_squarefree a b (u*v) (by rw [Nat.mul_mod,i,j]) ((Nat.squarefree_mul p).mpr ⟨s,t⟩)
  rw [Nat.cast_mul,←mul_assoc] at r
  exact r

theorem full (a : H1) (b : H2) : type_of% @OeisA240088.conjecture :=
  OMA.R_OeisA240088_conjecture_R3.main (primitive a b) (product a b)

/-
# Constants in the class number comparison

This module checks the numerical and logarithmic estimates in the proof.
Gauss's formula and the class number results are explicit parameters.
-/

namespace TriCount.Analytic

open Real

theorem log_three : log 3 < 1.1 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (1.1:ℝ)=1+↑(5:ℕ)*0.02 by norm_num,Real.exp_add,Real.exp_nat_mul]
  have a : (2.718:ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
  have b : (1.02:ℝ) ≤ exp 0.02 := by linarith only [Real.add_one_le_exp 0.02]
  exact lt_of_lt_of_le (by norm_num : (3:ℝ)<2.718*1.02^5)
    (mul_le_mul a (pow_le_pow_left₀ (by norm_num) b _) (by positivity) (exp_pos _).le)

theorem upper_exp : exp (35.0131/2) < 42000000 := by
  apply lt_trans (Real.exp_strictMono (show (35.0131:ℝ)/2 < 17.51 by norm_num))
  rw [show (17.51:ℝ)=↑(17:ℕ)*1+↑(8:ℕ)*(0.51/8) by norm_num,
      Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  have a : exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have b := Real.exp_bound_div_one_sub_of_interval
    (show (0:ℝ)≤0.51/8 by norm_num) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul
    (pow_le_pow_left₀ (exp_pos _).le a 17) (pow_le_pow_left₀ (exp_pos _).le b 8)
    (by positivity) (by positivity)) (by norm_num)

theorem coeff {C : ℝ} (h : 2000*35.0131<C*exp (35.0131/2)) :
    1/600 < C := by
  by_contra! e
  linarith only [h,upper_exp,mul_le_mul_of_nonneg_right e (exp_pos (35.0131/2)).le]

theorem threshold {D : ℝ} {k : ℕ} (a : 15≤k) (b : 12*9^k ≤ D) :
    35.0131 < log D := by
  have c : (12:ℝ)*9^15≤D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤9) a)
      (by norm_num : (0:ℝ)≤12)).trans b
  apply (Real.lt_log_iff_exp_lt (by linarith only [c])).mpr
  rw [show (35.0131:ℝ)=↑(2:ℕ)*(35.0131/2) by norm_num,Real.exp_nat_mul]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ upper_exp (exp_pos _).le (by decide))
    (by linarith only [c])

theorem log_bound {D : ℝ} {k : ℕ} (a : 15≤k) (b : 12*9^k ≤ D) :
    600*log D*3^k ≤ 400*((k:ℝ)+1)*√D := by
  have d : 0<D := lt_of_lt_of_le (by positivity) b
  let y : ℝ := 27/8*3^k
  have pos : 0<y := by unfold y; positivity
  have yy : y ≤ √D := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ b
    unfold y
    rw [mul_pow,←pow_mul,mul_comm k,pow_mul,show (3:ℝ)^2=9 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num : ((27:ℝ)/8)^2≤12) (by positivity : (0:ℝ)≤9^k)
  have k' : (15:ℝ)≤k := by exact_mod_cast a
  have hy : log y ≤ 9/8*((k:ℝ)+1) := by
    unfold y
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (27:ℝ)/8 = 3*(9/8) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log_three,mul_le_mul_of_nonneg_left log_three.le
      (by positivity : (0:ℝ)≤k),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8),k']
  let x := √D/y
  have ax : 1 ≤ x := (one_le_div pos).mpr yy
  have xp : 0 < x := by linarith only [ax]
  have t : x*y=√D := div_mul_cancel₀ _ pos.ne'
  have u : log D ≤ (9/4*((k:ℝ)+1))*x := by
    have e : log x+log y=log D/2 := by
      rw [←Real.log_mul xp.ne' pos.ne',t,Real.log_sqrt d.le]
    linarith only [e,hy,Real.log_le_sub_one_of_pos xp,
      mul_nonneg (sub_nonneg.mpr ax) (show 0≤9/8*((k:ℝ)+1)-1 by linarith only [k'])]
  rw [←t]
  unfold y
  linear_combination 600*3^k*u

theorem enough {D C : ℝ} {k h : ℕ} (a : 15≤k) (b : 12*9^k ≤ D)
    (m : 2000*35.0131<C*exp (35.0131/2)) (c : C*√D ≤ (h:ℝ)*log D) :
    3^k < 400*(k+1)*h := by
  have t := threshold a b
  have l : 0<log D := by linarith only [t]
  have d : 0<D := lt_of_lt_of_le (by positivity) b
  have u : √D < 600*log D*(h:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right (coeff m) (Real.sqrt_pos_of_pos d),c]
  have v : (3:ℝ)^k < 400*((k:ℝ)+1)*h := by
    apply lt_of_mul_lt_mul_left _ (show 0≤600*log D by positivity)
    calc
      600*log D*3^k ≤ 400*((k:ℝ)+1)*√D := log_bound a b
      _ < 400*((k:ℝ)+1)*(600*log D*(h:ℝ)) := mul_lt_mul_of_pos_left u (by positivity)
      _ = 600*log D*(400*((k:ℝ)+1)*h) := by ring
  exact_mod_cast v

end TriCount.Analytic

/-
# A version with just the literature inputs

Here h(-D) is written as the number of reduced positive binary forms.
The only discriminants needed are fundamental, of the shape -4N where
N is squarefree and 2 mod 4. Each of the three literature inputs
remains a hypothesis in the Lean theorem.
-/

namespace TriCount.Analytic

open OMA.R_OeisA240088_conjecture_R3_H2_R1 Real

private def reduced (D : ℕ) (u : Triple) : Prop :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  0<a ∧ -a<b ∧ b≤a ∧ a≤c ∧ (a=c → 0≤b) ∧ 4*a*c-b^2=D

theorem box {D : ℕ} {a b c : ℤ} (p : reduced D (a,b,c)) :
    1≤a ∧ a≤D ∧ -(D:ℤ)≤b ∧ b≤D ∧ 1≤c ∧ c≤D := by
  obtain ⟨h,j,k,l,_,e⟩ := p
  change 0<a at h
  change -a<b at j
  change b≤a at k
  change a≤c at l
  change 4*a*c-b^2=(D:ℤ) at e
  have g : (3:ℤ)*c≤D := by
    have h₁ := mul_nonneg (show (0:ℤ)≤a-1 by omega) (show 0≤c by omega)
    have h₂ := mul_nonneg h.le (show (0:ℤ)≤c-a by omega)
    have h₃ := mul_nonneg (show (0:ℤ)≤a+b by omega) (show 0≤a-b by omega)
    linarith only [e,h₁,h₂,h₃]
  omega

private def h (D : ℕ) : ℕ :=
  let I := Finset.Icc (1:ℤ) D
  let J := Finset.Icc (-(D:ℤ)) D
  ((I ×ˢ J ×ˢ I).filter (fun u => decide (
    -u.1<u.2.1 ∧ u.2.1≤u.1 ∧ u.1≤u.2.2 ∧ (u.1=u.2.2 → 0≤u.2.1) ∧
      4*u.1*u.2.2-u.2.1^2=(D:ℤ)))).card

theorem counts_reduced (D : ℕ) :
    ∃ S : Finset Triple, S.card=h D ∧ ∀ u : Triple, u∈S ↔ reduced D u := by
  unfold h
  refine ⟨_,rfl,?_⟩
  rintro ⟨a,b,c⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,_⟩,w⟩
    exact ⟨by change 0<a;omega,w⟩
  intro p
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := box p
  exact ⟨⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩⟩,p.2⟩

/-- All ordered signed representations in Gauss's three-square formula. -/
private def Gauss : Prop := ∀ N : ℕ, N%4=2 → Squarefree N →
  ∃ S : Finset Triple, S.card=12*h (4*N) ∧ ∀ u, u∈S ↔ On N u

/-- Kimura, Theorem 2, restricted to the discriminants in this problem. -/
private def Table : Prop := ∀ N : ℕ, N%4=2 → Squarefree N → 1062350083<4*N → 2000<h (4*N)

/-- Pointwise inequality in the proof of Proposition 9, constant in
the proof of Theorem 10 (last row), and the class number formula.
The factor of π has been absorbed into C. -/
private def Estimate : Prop := ∃ C : ℝ, 2000*35.0131 < C*exp (35.0131/2) ∧
  ∀ N : ℕ, N%4=2 → Squarefree N → 35.0131≤log (4*(N:ℝ)) →
    C*√(4*(N:ℝ)) ≤ (h (4*N):ℝ)*log (4*(N:ℝ))

theorem middle_range (a : Gauss) (b : Table) : H1 := by
  intro N r s lo _
  obtain ⟨S,t,u⟩ := a N (by omega) s
  have c := b N (by omega) s (by omega)
  exact ⟨S,by omega,fun v p => (u v).mp p⟩

theorem large_range (a : Gauss) (b : Estimate) : H2 := by
  intro N k r s j lo _
  obtain ⟨S,t,u⟩ := a N (by omega) s
  obtain ⟨C,m,v⟩ := b
  have d : (12:ℝ)*9^k≤4*(N:ℝ) := by
    exact_mod_cast (show 12*9^k≤4*N by omega)
  have c := enough j d m (v N (by omega) s (threshold j d).le)
  refine ⟨S,?_,fun w p => (u w).mp p⟩
  rw [t]
  calc
    12*3^k < 12*(400*(k+1)*h (4*N)) := Nat.mul_lt_mul_of_pos_left c (by decide)
    _ = _ := by ring

theorem from_literature (a : Gauss) (b : Table) (c : Estimate) :
    type_of% @OeisA240088.conjecture :=
  OMA.R_OeisA240088_conjecture_R3_H2_R1.full (middle_range a b) (large_range a c)

end TriCount.Analytic

theorem main : H1 → H2 → OMA.R_OeisA240088_conjecture_R3.H2 := product

end OMA.R_OeisA240088_conjecture_R3_H2_R1
