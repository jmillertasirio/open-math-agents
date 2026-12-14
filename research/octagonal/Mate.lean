import Conic

/-!
# At most two binary points in each fibre

For distinct primes p and q, consider odd points on X² + 35Y² = 4pq
with X = Y modulo 4 and one prescribed nonzero value of X modulo 5.
There are at most two such points. At each prime they lie on one or
the other of two lines. A pair cannot lie on the same line at both
primes, nor on opposite lines at both primes.
-/

namespace Oct.Shift.Pairing

structure End (m : ℕ) (t : V) : Prop extends Base m t where
  zero : t.z=0

variable {m p q : ℕ} {t u v : V}

theorem End.eqn (a : End m t) : t.x^2+35*t.y^2=4*(m:ℤ) := by
  simpa [norm,a.zero] using a.value

theorem End.five (a : End m t) (b : Bad m) : t.x%5≠0 := by
  have h := a.eqn
  have e := b.unit.2.1
  intro f
  obtain ⟨k,v⟩ : 5 ∣ t.x := Int.dvd_of_emod_eq_zero f
  rw [v,show (5*k)^2=25*k^2 by ring] at h
  omega

def det (t u : V) := t.x*u.y-t.y*u.x
def sum (t u : V) := t.x*u.y+t.y*u.x

theorem exchanged {a : ℤ} (d : a ∣ det t u) : a ∣ det u t := by
  rw [show det u t= -det t u by unfold det;ring]
  exact dvd_neg.mpr d

theorem small_area {x y X Y : ℤ} (a : x^2+35*y^2=4*(m:ℤ))
    (c : X^2+35*Y^2=4*(m:ℤ)) (w : (m:ℤ) ∣ x*Y-y*X) :
    (x=X ∧ y=Y) ∨ (x= -X ∧ y= -Y) := by
  have g : (x*X+35*y*Y)^2+35*(x*Y-y*X)^2=(4*(m:ℤ))^2 := by
    linear_combination (X^2+35*Y^2)*a+4*(m:ℤ)*c
  obtain ⟨k,e⟩ := w
  rw [e,mul_pow] at g
  have z : x*Y-y*X=0 := by
    rw [e]
    by_cases h : m=0
    · simp [h]
    have o : 0<(m:ℤ)^2 := by positivity
    have : k=0 := by
      by_contra j
      have l : 1≤k^2 := by
        have : 0 < k^2 := by positivity
        omega
      nlinarith [mul_le_mul_of_nonneg_left l o.le,sq_nonneg (x*X+35*y*Y)]
    rw [this,mul_zero]
  rw [←mul_pow,←e,z] at g
  have j : (x*X+35*y*Y)^2=(4*(m:ℤ))^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with h|h
  · left
    constructor <;> nlinarith [sq_nonneg (x-X),sq_nonneg (y-Y)]
  right
  constructor <;> nlinarith [sq_nonneg (x+X),sq_nonneg (y+Y)]

theorem by_det (b : Bad m) (a : End m t) (c : End m u) (h : u.x%5=t.x%5)
    (d : (m:ℤ) ∣ det t u) : u=t := by
  rcases small_area a.eqn c.eqn d with e|e
  · exact V.ext e.1.symm e.2.symm (c.zero.trans a.zero.symm)
  have f := a.five b
  omega

theorem no_sum (b : Bad m) (a : End m t) (c : End m u) (h : u.x%5=t.x%5) :
    ¬ (m:ℤ) ∣ sum t u := by
  intro d
  have e := small_area a.eqn (X:=u.x) (Y:= -u.y) (by simpa using c.eqn)
    (by rw [show t.x*(-u.y)-t.y*u.x= -sum t u by unfold sum;ring];exact dvd_neg.mpr d)
  have f := a.five b
  have x := a.same
  have y := c.same
  have o := a.odd
  omega

theorem choice (a : End m t) (c : End m u) (pr : p.Prime) (d : p∣m) :
    (p:ℤ) ∣ det t u ∨ (p:ℤ) ∣ sum t u := by
  have k : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using pr)
  apply k.dvd_or_dvd
  apply dvd_trans (show (p:ℤ)∣m by exact_mod_cast d)
  refine ⟨4*(u.y^2-t.y^2),?_⟩
  unfold det sum
  linear_combination u.y^2*a.eqn-t.y^2*c.eqn

theorem together {x : ℤ} (co : p.Coprime q) (e : (p:ℤ)∣x) (f : (q:ℤ)∣x) :
    ((p*q:ℕ):ℤ) ∣ x := by
  rw [Nat.cast_mul]
  exact co.isCoprime.mul_dvd e f

theorem separate (b : Bad (p*q)) (a : End (p*q) t) (c : End (p*q) u)
    (h : u.x%5=t.x%5) (hp : p.Prime) (hq : q.Prime) (n : p≠q) (j : u≠t) :
    ((p:ℤ)∣det t u ∧ (q:ℤ)∣sum t u ∧ ¬(p:ℤ)∣sum t u ∧ ¬(q:ℤ)∣det t u) ∨
    ((q:ℤ)∣det t u ∧ (p:ℤ)∣sum t u ∧ ¬(q:ℤ)∣sum t u ∧ ¬(p:ℤ)∣det t u) := by
  have co := (Nat.coprime_primes hp hq).mpr n
  have x := choice a c hp (dvd_mul_right _ _)
  have y := choice a c hq (dvd_mul_left _ _)
  have g : (p:ℤ)∣det t u → (q:ℤ)∣det t u → False :=
    fun r s => j (by_det b a c h (together co r s))
  have l : (p:ℤ)∣sum t u → (q:ℤ)∣sum t u → False :=
    fun r s => no_sum b a c h (together co r s)
  tauto

theorem same_line (pr : p.Prime) (a : (p:ℤ)∣det t u) (c : (p:ℤ)∣det t v)
    (f : ¬(p:ℤ)∣sum t u) : (p:ℤ) ∣ det u v := by
  have k : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using pr)
  have g : ¬(p:ℤ)∣t.y := by
    intro z
    apply f
    rw [show sum t u=det t u+t.y*(2*u.x) by unfold det sum;ring]
    exact dvd_add a (dvd_mul_of_dvd_left z _)
  apply Or.resolve_left (k.dvd_or_dvd (b:=det u v) (a:=t.y) ?_) g
  rw [show t.y*det u v=u.y*det t v-v.y*det t u by unfold det;ring]
  exact dvd_sub (dvd_mul_of_dvd_right c _) (dvd_mul_of_dvd_right a _)

theorem other_line (pr : p.Prime) (a : (p:ℤ)∣sum t u) (c : (p:ℤ)∣sum t v)
    (f : ¬(p:ℤ)∣det t u) : (p:ℤ) ∣ det u v := by
  let r : V := ⟨t.x,-t.y,t.z⟩
  exact same_line (t:=r) pr (by simpa [r,sum,det] using a) (by simpa [r,sum,det] using c)
    (by simpa [r,sum,det,sub_eq_add_neg] using f)

theorem single_line (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (e : End (p*q) v)
    (h : u.x%5=t.x%5) (l : v.x%5=t.x%5) (i : u≠t) (j : v≠t)
    (d : (p:ℤ)∣det t u ↔ (p:ℤ)∣det t v) : v=u := by
  apply by_det b c e (l.trans h.symm)
  apply together ((Nat.coprime_primes hp hq).mpr n)
  · rcases separate b a c h hp hq n i with r|r
    · exact same_line hp r.1 (d.mp r.1) r.2.2.1
    obtain s|s := separate b a e l hp hq n j
    · exact (r.2.2.2 (d.mpr s.1)).elim
    exact other_line hp r.2.1 s.2.1 r.2.2.2
  rcases separate b a c h hp hq n i with r|r <;>
    rcases separate b a e l hp hq n j with s|s
  · exact other_line hq r.2.1 s.2.1 r.2.2.2
  · exact (s.2.2.2 (d.mp r.1)).elim
  · exact (r.2.2.2 (d.mpr s.1)).elim
  exact same_line hq r.1 s.1 r.2.2.1

/-- The two lines at p distinguish the other endpoint from this one,
irrespective of the sizes of the primes. -/
theorem unique (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (e : End (p*q) v)
    (h : u.x%5=t.x%5) (l : v.x%5=t.x%5) (i : u≠t) (j : v≠t) : v=u := by
  by_contra z
  have x := mt (single_line b hp hq n a c e h l i j) z
  have y := mt (single_line b hp hq n c a e h.symm (l.trans h.symm) (Ne.symm i) z) j
  have w := mt (single_line b hp hq n e a c l.symm (h.trans l.symm) (Ne.symm j) (Ne.symm z)) i
  have r : ∀ (k s : V), (p:ℤ)∣det s k ↔ (p:ℤ)∣det k s :=
    fun _ _ => ⟨exchanged,exchanged⟩
  rw [r t u] at y
  rw [r t v,r u v] at w
  tauto

theorem point (b : Bad m) (a : End m t) : Point m t := by
  have h := b.residue a.toBase
  have z := a.zero
  exact ⟨a.toBase,by omega⟩

theorem forced (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (h : u.x%5=t.x%5) (i : u≠t) :
    Linked t u := by
  obtain ⟨v,g,z,r,w⟩ := companion b (point b a) a.zero
  exact unique b hp hq n a c ⟨g.toBase,z⟩ h r.1 i w ▸ r

theorem solve_unlinked (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (f : u.x%5=t.x%5) (i : u≠t)
    (z : ¬Linked t u) : Equation (p*q) :=
  by_contradiction fun g => z (forced ⟨h,g⟩ hp hq n a c f i)

end Oct.Shift.Pairing
