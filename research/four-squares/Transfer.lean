import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# From three squares to four squares of prescribed height

The height t is the value of x + 3y + 4z. Use a triple on the sphere of
norm N = 26n − t². The final theorem transfer constructs a point of norm n
with nonnegative x, y, z under any one of the three bounds in Range.
The third bound uses a second choice of reflection at 3. See README.md
for the geometric argument and a guide to the residue classes.
-/

namespace FourWindows

/-! ## A table for the mod 13 obstruction -/

def Ball (n t a b c : ℤ) := a^2 + b^2 + c^2 = 26*n-t^2

def Gate (t a b c : ℤ) := 13 ∣ a+4*c+3*t ∧ 13 ∣ b-3*c+4*t

def Face (t a b c : ℤ) := 13 ∣ a+b+c-6*t ∨ 13 ∣ a+b+c+6*t

def Signs (t a b c : ℤ) :=
  Face t a b c ∨ Face t (-a) b c ∨ Face t a (-b) c ∨ Face t a b (-c)

def check13 (t a b c : ℤ) :=
  (a*a+b*b+c*c+t*t)%13 = 0 →
   let d := 18*(a+b+c)
   Signs t a b c ∨ Signs t (a-d) (b-d) (c-d)

instance (t a b c : ℤ) : Decidable (check13 t a b c) := by
  unfold check13 Signs Face
  exact inferInstance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem table13 : ∀ t a b c : Fin 13, check13 t.val a.val b.val c.val := by
  decide +kernel

/-! ## An integral reflection reaches a triple satisfying the cyclic congruences -/

theorem Ball.cycle {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t b c a := by
  unfold Ball at *
  linarith

theorem Ball.swap {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t b a c := by
  unfold Ball at *
  linarith

theorem Ball.rev {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t a c b := by
  unfold Ball at *
  linarith

theorem Ball.sign {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t (-a) b c := by
  simpa only [Ball, neg_sq] using h

theorem Ball.reflect {n t a b c : ℤ} (h : Ball n t a b c) {u : ℤ}
    (hu : a+b+c=3*u) : Ball n t (a-2*u) (b-2*u) (c-2*u) := by
  unfold Ball at *
  linear_combination h - 4*u*hu

theorem Gate.cycle {t a b c : ℤ} (h : Gate t a b c) : Gate t b c a := by
  unfold Gate at *
  omega

def Ready (n t : ℤ) := ∃ a b c, Ball n t a b c ∧ Gate t a b c

theorem align_sum {n t a b c : ℤ} (h : Ball n t a b c) (hs : 13 ∣ a+b+c-6*t) :
    Ready n t := by
  have h1 : 13 ∣ 2*((a+4*c+3*t)*(b+4*c+3*t)) := by
    obtain ⟨i,hi⟩ := hs
    refine ⟨i*(a+b+12*t+7*c)+7*t^2+6*t*c+2*c^2-2*n,?_⟩
    unfold Ball at h
    linear_combination -h + (a+b+12*t+7*c)*hi
  have hp : Prime (13 : ℤ) := by norm_num; decide
  have h2 : 13 ∣ (a+4*c+3*t)*(b+4*c+3*t) := by omega
  rcases hp.dvd_or_dvd h2 with h3 | h3
  · exact ⟨a,b,c,h,h3,by omega⟩
  · exact ⟨b,a,c,h.swap,h3,by omega⟩

theorem align_face {n t a b c : ℤ} (h : Ball n t a b c) (hs : Face t a b c) :
    Ready n t := by
  rcases hs with hf|hf
  · exact align_sum h hf
  · have hh : Ball n t (-a) (-b) (-c) := by simpa only [Ball, neg_sq] using h
    exact align_sum hh (by omega)

theorem align_sign {n t a b c : ℤ} (h : Ball n t a b c) (hs : Signs t a b c) :
    Ready n t := by
  rcases hs with hf|hf|hf|hf
  · exact align_face h hf
  · exact align_face h.sign hf
  · exact align_face h.swap.sign.swap hf
  · exact align_face h.rev.swap.sign.swap.rev hf

theorem prod_residue (x : ℤ) : 13 ∣ (x%13)*(x%13) - x^2 := by
  have hs : x ≡ x%13 [ZMOD 13] := by
    unfold Int.ModEq
    omega
  rw [sq]
  exact Int.modEq_iff_dvd.mp (hs.mul hs)

theorem align_sum3 {n t a b c : ℤ} (h : Ball n t a b c) (hs : 3 ∣ a+b+c) :
    Ready n t := by
  let f : ℤ → Fin 13 := fun x => ⟨(x%13).toNat, by omega⟩
  have hf (x : ℤ) : ((f x).val : ℤ) = x%13 := by unfold f; dsimp;omega
  have k := table13 (f t) (f a) (f b) (f c)
  rw [hf,hf,hf,hf] at k
  have hb := h
  unfold Ball at hb
  have p := k (by
    have pa := prod_residue a
    have pb := prod_residue b
    have pc := prod_residue c
    have pt := prod_residue t
    omega)
  obtain ⟨u,hu⟩ := hs
  rcases p with p|p
  · apply align_sign h
    unfold Signs Face at *
    omega
  · have hu' : a+b+c=3*u := hu
    apply align_sign (h.reflect hu')
    unfold Signs Face at *
    omega

theorem sq3 (x : ℤ) : (x%3=0 ∧ x^2%3=0) ∨ (x%3=1 ∧ x^2%3=1) ∨ (x%3=2 ∧ x^2%3=1) := by
  have h : x^2 % 3 = x%3 * (x%3) % 3 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with hx|hx|hx <;> rw [hx] <;> decide

theorem align {n t a b c : ℤ} (h : Ball n t a b c) (hn : (26*n-t^2)%3 ≠ 1) :
    Ready n t := by
  have h3 : 3 ∣ a+b+c ∨ 3 ∣ a-b-c ∨ 3 ∣ a-b+c ∨ 3 ∣ a+b-c := by
    unfold Ball at h
    have ha := sq3 a
    have hb := sq3 b
    have hc := sq3 c
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
      rcases hc with hc|hc|hc <;> omega
  rcases h3 with h3|h3|h3|h3
  · exact align_sum3 h h3
  · exact align_sum3 h.sign (by omega)
  · exact align_sum3 h.swap.sign (by omega)
  · exact align_sum3 h.cycle.cycle.sign (by omega)

theorem Ball.two {n t a b c : ℤ} (h : Ball n t a b c) (hn : (26*n-t^2)%3 = 2) :
    3 ∣ a+b+c ∨ 3 ∣ a-b-c ∨ 3 ∣ a-b+c := by
  unfold Ball at h
  rcases sq3 a with ha|ha|ha <;> rcases sq3 b with hb|hb|hb <;>
    rcases sq3 c with hc|hc|hc <;> omega

/-! ## Inverse transformation, parity and the first two height bounds -/

def Landing (n t : ℤ) :=
  ∃ x y z w : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+3*y+4*z=t ∧ x^2+y^2+z^2+w^2=n

def Range (t N : ℤ) :=
  0 ≤ t ∧ N%3 ≠ 1 ∧
  (25*N ≤ t^2 ∨
    ((N%4=0 ∨ N%8=3) ∧ (49*N ≤ 3*t^2 ∨ (N%3=2 ∧ 9*N ≤ t^2))))

structure Miss (n t : ℤ) : Prop where
  ht : Range t (26*n-t^2)
  out : ¬Landing n t

theorem sq4 (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  have h : x^2%4 = x%4 * (x%4) % 4 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with he|he|he|he <;>
    rw [he] <;> norm_num <;> omega

theorem matched {n t a b c : ℤ} (h : Ball n t a b c) :
    a%2 = t%2 ∨ b%2 = t%2 ∨ c%2 = t%2 := by
  unfold Ball at h
  rcases sq4 a with ha|ha <;> rcases sq4 b with hb|hb <;>
    rcases sq4 c with hc|hc <;> rcases sq4 t with ht|ht <;> omega

theorem uniform {n t a b c : ℤ} (h : Ball n t a b c)
    (hp : (26*n-t^2)%4=0 ∨ (26*n-t^2)%8=3) : a%2 = t%2 := by
  unfold Ball at h
  rcases sq4 a with ha|ha <;> rcases sq4 b with hb|hb <;>
    rcases sq4 c with hc|hc <;> rcases sq4 t with ht|ht <;> omega

theorem bound {x t : ℤ} (ht : 0 ≤ t) (hx : x^2 ≤ t^2) : x ≤ t := by
  nlinarith

theorem ends {n t a b c : ℤ} (h : Ball n t a b c) (hp : a%2 = t%2) : b%2 = c%2 := by
  unfold Ball at h
  rcases sq4 a with ha|ha <;> rcases sq4 b with hb|hb <;>
    rcases sq4 c with hc|hc <;> rcases sq4 t with ht|ht <;> omega

theorem combine {x : ℤ} (h : 13 ∣ x) (g : 2 ∣ x) : 26 ∣ x := by
  obtain ⟨p, rfl⟩ := h
  omega

set_option maxHeartbeats 1000000 in
theorem land {n t a b c : ℤ} (h : Ball n t a b c)
    (ht : 0 ≤ t) (hs : 9*(26*n-t^2) ≤ t^2) (g : Gate t a b c)
    (hp : a%2 = t%2) (hx : 3*a+4*b ≤ t) : Landing n t := by
  have hp' := ends h hp
  unfold Ball at h
  unfold Gate at g
  have hy : -(a+4*c) ≤ 3*t := by
    apply bound (by omega)
    linarith only [h,hs,sq_nonneg (4*a-c), sq_nonneg b, sq_nonneg a, sq_nonneg c]
  have hz : -(b-3*c) ≤ 4*t := by
    apply bound (by omega)
    linarith only [h,hs,sq_nonneg (3*b+c), sq_nonneg a, sq_nonneg b, sq_nonneg c]
  obtain ⟨x,hx'⟩ := (show (26:ℤ) ∣ t-3*a-4*b by apply combine <;> omega)
  obtain ⟨y,hy'⟩ := (show (26:ℤ) ∣ 3*t+a+4*c by apply combine <;> omega)
  obtain ⟨z,hz'⟩ := (show (26:ℤ) ∣ 4*t+b-3*c by apply combine <;> omega)
  obtain ⟨w,hw'⟩ := (show (26:ℤ) ∣ c+3*b-4*a by apply combine <;> omega)
  refine ⟨x,y,z,w,by omega,by omega,by omega,by omega,?_⟩
  have e : (26*x)^2+(26*y)^2+(26*z)^2+(26*w)^2=26*26*n := by
    rw [← hx', ← hy', ← hz', ← hw']
    linear_combination 26*h
  linarith

theorem wide {n t a b c : ℤ} (h : Ball n t a b c) (ht : 0 ≤ t)
    (hw : 25*(26*n-t^2) ≤ t^2) (g : Gate t a b c) (hp : a%2 = t%2) : Landing n t := by
  have ht2 := sq_nonneg t
  refine land h ht (by omega) g hp (bound ht ?_)
  unfold Ball at h
  nlinarith [sq_nonneg (4*a-3*b), sq_nonneg c]

theorem strong {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c) (g : Gate t a b c) :
    (26*n-t^2)%3=2 ∧ 9*(26*n-t^2) ≤ t^2 ∧ t < 3*a+4*b := by
  obtain ⟨ht,_,hs⟩ := f.ht
  rcases hs with hw|⟨hp,hq⟩
  · exfalso
    apply f.out
    rcases matched h with ha|hb|hc
    · exact wide h ht hw g ha
    · exact wide h.cycle ht hw g.cycle hb
    · exact wide h.cycle.cycle ht hw g.cycle.cycle hc
  have ht2 := sq_nonneg t
  have hk : 9*(26*n-t^2) ≤ t^2 := by omega
  have hit {p q r : ℤ} (hr : Ball n t p q r) (ge : Gate t p q r) :
      t < 3*p+4*q := lt_of_not_ge fun hr' => f.out (land hr ht hk ge (uniform hr hp) hr')
  have ha := hit h g
  have hb := hit h.cycle g.cycle
  have hc := hit h.cycle.cycle g.cycle.cycle
  rcases hq with hw|hw
  · have u : 3*t < 7*(a+b+c) := by omega
    have v : (7*(a+b+c))^2 ≤ (3*t)^2 := by
      unfold Ball at h
      linarith only [h, hw, sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    exact False.elim ((not_le.mpr u) (bound (by omega) v))
  · exact ⟨hw.1, hk, ha⟩

/-! ## Two incompatible inequalities and the first three cyclic classes -/

theorem Ball.mid {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t a (-b) c :=
  h.swap.sign.swap

theorem Ball.last {n t a b c : ℤ} (h : Ball n t a b c) : Ball n t a b (-c) :=
  h.rev.mid.rev

theorem Ball.reflectM {n t a b c : ℤ} (h : Ball n t a b c) {u : ℤ}
    (hu : a-b+c=3*u) : Ball n t (a-2*u) (b+2*u) (c-2*u) := by
  unfold Ball at *
  linear_combination h - 4*u*hu

theorem Ball.reflectMM {n t a b c : ℤ} (h : Ball n t a b c) {u : ℤ}
    (hu : a-b-c=3*u) : Ball n t (a-2*u) (b+2*u) (c+2*u) := by
  unfold Ball at *
  linear_combination h - 4*u*hu

theorem blocked {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) : t < 3*a+4*b := (strong f h g).2.2

theorem clash {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (p q r : ℤ) (hs : p^2+q^2+r^2 ≤ 324)
    (ht : 6*t < p*a+q*b+r*c) : False := by
  have hk := (strong f h g).2.1
  have ht' := f.ht.1
  have hu := sq_nonneg a
  have hv := sq_nonneg b
  have hw := sq_nonneg c
  have hm := mul_le_mul_of_nonneg_right hs (add_nonneg (add_nonneg hu hv) hw)
  have he : (p*a+q*b+r*c)^2 ≤ (6*t)^2 := by
    unfold Ball at h
    linarith only [hm,h,hk,sq_nonneg (p*b-q*a),sq_nonneg (p*c-r*a),sq_nonneg (q*c-r*b)]
  exact (not_le.mpr ht) (bound (by omega) he)

theorem zeroLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (he : 13 ∣ c) : False := by
  have u := blocked f h.cycle g.cycle
  have v := blocked f h.cycle.mid (by unfold Gate at *; omega)
  exact clash f h g 0 18 0 (by decide) (by omega)

theorem oneLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (he : 13 ∣ c-t) : False := by
  have u := blocked f h.cycle g.cycle
  have v := blocked f h.cycle.swap.sign.mid (by unfold Gate at *; omega)
  exact clash f h g 0 (-3) 3 (by decide) (by omega)

theorem crossLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (hn : (26*n-t^2)%3=2)
    (ha : 13 ∣ a+t) (hb : 13 ∣ b-5*t) (hc : 13 ∣ c-5*t) : False := by
  have hh := h.mid.two hn
  rcases hh with ⟨u,hu⟩ | ⟨u,hu⟩ | ⟨u,hu⟩
  · have h' := h.reflectM (u := u) (by omega)
    exact zeroLine f h'.cycle.cycle.mid (by unfold Gate; omega) (by omega)
  · have h' := h.rev.reflectM (u := u) (by omega)
    exact zeroLine f h'.cycle.cycle.mid (by unfold Gate; omega) (by omega)
  · have h' := h.reflect (u := u) (by omega)
    exact oneLine f h'.last (by unfold Gate; omega) (by omega)

theorem doubleLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (hn : (26*n-t^2)%3=2)
    (ha : 13 ∣ a-2*t) (hb : 13 ∣ b-2*t) (hc : 13 ∣ c-2*t)
    (hu : 3 ∣ a-b-c) : False := by
  obtain ⟨u,hu⟩ := hu
  have h' := h.reflectMM hu
  exact crossLine f h' hn (by omega) (by omega) (by omega)

theorem twoLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (he : 13 ∣ c-2*t) : False := by
  have hn := (strong f h g).1
  have ha : 13 ∣ a-2*t := by unfold Gate at *; omega
  have hb : 13 ∣ b-2*t := by unfold Gate at *; omega
  rcases h.last.two hn with ht|ht|ht
  · exact doubleLine f h.cycle.cycle hn he ha hb (by omega)
  · exact doubleLine f h.cycle hn hb he ha (by omega)
  · exact doubleLine f h hn ha hb he (by omega)

/-! ## The two remaining classes and the transfer theorem -/

theorem threeLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (he : 13 ∣ c-3*t) : False := by
  have hn := (strong f h g).1
  have hg := g
  unfold Gate at hg
  rcases h.two hn with ⟨u,hu⟩|⟨u,hu⟩|⟨u,hu⟩
  · have h' := h.reflect hu
    exact oneLine f h'.rev.sign (by unfold Gate; omega) (by omega)
  · have h' := h.reflectMM hu
    have h0 := blocked f h.cycle.cycle g.cycle.cycle
    have h1 := blocked f h'.cycle.cycle.sign.mid (by unfold Gate; omega)
    exact clash f h g 2 (-2) (-2) (by decide) (by omega)
  · have h' := h.reflectM hu
    have h0 := blocked f h.cycle g.cycle
    have h1 := blocked f h'.rev.mid (by unfold Gate; omega)
    exact clash f h g 11 7 2 (by decide) (by omega)

theorem fourLine {n t a b c : ℤ} (f : Miss n t) (h : Ball n t a b c)
    (g : Gate t a b c) (he : 13 ∣ c-4*t) : False := by
  have hn := (strong f h g).1
  have hg := g
  unfold Gate at hg
  rcases h.two hn with ⟨u,hu⟩|⟨u,hu⟩|⟨u,hu⟩
  · have h' := h.reflect hu
    exact zeroLine f h'.sign.mid (by unfold Gate; omega) (by omega)
  · have h' := h.reflectMM hu
    have h0 := blocked f h g
    have h1 := blocked f h'.swap.sign.mid.last (by unfold Gate; omega)
    exact clash f h g (-1) 1 (-2) (by decide) (by omega)
  · have h' := h.reflectM hu
    have h0 := blocked f h.cycle g.cycle
    have h1 := blocked f h'.cycle.sign.mid (by unfold Gate; omega)
    exact clash f h g 2 (-2) 2 (by decide) (by omega)

theorem parameter {t : ℤ} (ht : ¬ 13 ∣ t) (c : ℤ) :
    ∃ k : ℤ, 0 ≤ k ∧ k < 13 ∧ 13 ∣ c-k*t := by
  have h0 : Int.gcd 13 t ∣ (13 : ℕ) :=
    Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left 13 t)
  have h1 : Int.gcd 13 t = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h0 with h|h
    · exact h
    · have hd := Int.gcd_dvd_right 13 t
      rw [h] at hd
      exact False.elim (ht hd)
  have hb := Int.gcd_eq_gcd_ab 13 t
  rw [h1, Nat.cast_one] at hb
  let j := c*Int.gcdB 13 t
  refine ⟨j%13,by omega,by omega,c*Int.gcdA 13 t + (j/13)*t,?_⟩
  have he := Int.emod_add_mul_ediv j 13
  unfold j at *
  linear_combination c*hb - t*he

theorem descent {n t : ℤ} (f : Miss n t) (r : Ready n t) : False := by
  obtain ⟨a,b,c,h,g⟩ := r
  have hg := g
  unfold Gate at hg
  by_cases ht : 13 ∣ t
  · have u := blocked f h g
    have v := blocked f h.sign.mid.last (by unfold Gate; omega)
    have hw := f.ht.1
    omega
  obtain ⟨k,hl,hu,hk⟩ := parameter ht c
  have g1 := g.cycle
  have g2 := g.cycle.cycle
  interval_cases k
  · exact zeroLine f h g (by omega)
  · exact oneLine f h g (by omega)
  · exact twoLine f h g (by omega)
  · exact threeLine f h g (by omega)
  · exact fourLine f h g (by omega)
  · exact threeLine f h.cycle g1 (by omega)
  · exact oneLine f h.cycle.cycle g2 (by omega)
  · exact fourLine f h.cycle.cycle g2 (by omega)
  · exact fourLine f h.cycle g1 (by omega)
  · exact zeroLine f h.cycle g1 (by omega)
  · exact zeroLine f h.cycle.cycle g2 (by omega)
  · exact threeLine f h.cycle.cycle g2 (by omega)
  · exact oneLine f h.cycle g1 (by omega)

theorem transfer {n t a b c : ℤ} (h : Ball n t a b c) (ht : Range t (26*n-t^2)) :
    Landing n t := by
  by_contra hbad
  exact descent ⟨ht,hbad⟩ (align h ht.2.1)

end FourWindows
