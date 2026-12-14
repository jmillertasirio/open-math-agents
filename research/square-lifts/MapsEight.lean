import ScaleEight

/-!
# Returning the removed square while orienting both coordinates

An input t has norm F. A checked matrix A of denominator d sends it to
the diagonal form Q with multiplier 4 p². Congruences are tested on
a cell of the normalized pair (t.x/t.z,t.y/t.z) modulo q. The last
coordinate of the output must be 1 modulo 3, even when 3 divides d.
-/

namespace Lifts.Eight

def pair (v w : V) := 21*v.x*w.x+15*v.y*w.y+280*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

def scales (A : M) (h : ℤ) : Bool :=
  decide (Q A.c₁=84*h^2) && decide (Q A.c₂=36*h^2) && decide (Q A.c₃=280*h^2) &&
    decide (pair A.c₁ A.c₂=42*h^2) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {h : ℤ} (e : scales A h=true) (t : V) :
    Q (A.ev t)=4*h^2*F t := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,F]
  ring

structure Region where
  q : ℤ
  i : ℤ
  j : ℤ
  k : ℤ

def Region.dir (r : Region) : V := ⟨r.i,r.j,1⟩

structure At (t : V) (r : Region) : Prop where
  x : r.q ∣ t.x-r.i*t.z
  y : r.q ∣ t.y-r.j*t.z
  k : t.y%2=r.k

theorem divide {d : ℤ} {r : Region} {t u : V} (h : At t r) (l : d ∣ r.q)
    (e : d ∣ u.dot r.dir) : d ∣ u.dot t := by
  rw [show u.dot t = u.dot r.dir*t.z+u.x*(t.x-r.i*t.z)+u.y*(t.y-r.j*t.z) by
    simp only [Region.dir,V.dot]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right (l.trans h.x) _))
    (dvd_mul_of_dvd_right (l.trans h.y) _)

def checkB (b : V) (k h : ℤ) : Bool :=
  decide (b.x%7=0) && decide (b.z%7=0) && decide ((b.y-h)%7=0) &&
    decide (b.z%2=0) && decide ((b.x*(1-k)+b.y*k)%2=1)

def checkC (c : V) (r : Region) (d h : ℤ) : Bool :=
  decide (c.x%3=0) && decide (c.y%3=0) && decide ((c.dot r.dir-h)%(3*d)=0)

def legal (p : ℕ) (r : Region) (d : ℤ) (A : M) : Bool :=
  decide (0<d) && decide (d%2=1) && decide (d%7≠0) && decide (r.q%d=0) &&
    scales A (d*p) && checkB A.v r.k (d*p) && checkC A.w r d (d*p) &&
    decide (A.u.dot r.dir%d=0) && decide (A.v.dot r.dir%d=0)

theorem middle {d : ℤ} {p n : ℕ} {t b : V} {r : Region} {y : ℤ} (h : At t r)
    (s : Seed n p t) (odd : d%2=1) (nz : d%7≠0)
    (l : checkB b r.k (d*p)=true) (e : b.dot t=y*d) : y%14=5 := by
  simp only [checkB,Bool.and_eq_true,decide_eq_true_eq] at l
  rcases l with ⟨⟨⟨⟨a,c⟩,f⟩,g⟩,w⟩
  have v := s.second
  have s7 : (7:ℤ) ∣ (y-5)*d := by
    rw [show (y-5)*d=b.x*t.x+(b.y-d*p)*t.y+b.z*t.z+d*((p:ℤ)*t.y-5) by
      unfold V.dot at e;linear_combination -e]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (by omega) _)
      (dvd_mul_of_dvd_left (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_right (by omega) _)
  have pr : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have uy : 7 ∣ y-5 := (pr.dvd_or_dvd s7).resolve_right (by omega)
  have k := h.k
  have m := s.parity
  have z : (2:ℤ) ∣ y*d-(b.x*(1-r.k)+b.y*r.k) := by
    rw [← e,show b.dot t-(b.x*(1-r.k)+b.y*r.k) =
      b.x*(t.x-(1-r.k))+b.y*(t.y-r.k)+b.z*t.z by unfold V.dot;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _)
  have : y*d%2=y%2 := by rw [Int.mul_emod,odd]; simp
  omega

theorem last {d : ℤ} {p n : ℕ} {t c : V} {r : Region} (h : At t r)
    (s : Seed n p t) (l : d ∣ r.q) (e : checkC c r d (d*p)=true) :
    ∃ z : ℤ, c.dot t=z*d ∧ z%3=1 := by
  simp only [checkC,Bool.and_eq_true,decide_eq_true_eq] at e
  have v := s.third
  have u : 3*d ∣ c.dot t-d := by
    rw [show c.dot t-d=(c.dot r.dir-d*p)*t.z+
      c.x*(t.x-r.i*t.z)+c.y*(t.y-r.j*t.z)+((p:ℤ)*t.z-1)*d by
        simp only [V.dot,Region.dir]; ring]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr e.2) _)
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.1) (l.trans h.x)))
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.2) (l.trans h.y)))
      (mul_dvd_mul (by omega) (dvd_refl _))
  obtain ⟨k,hk⟩ := u
  exact ⟨3*k+1,by linear_combination hk,by omega⟩

theorem inequality {n p : ℕ} {t : V} {r : Region} {d : ℤ} {A : M}
    (s : Seed n p t) (h : At t r) (fail : ¬ Goal n)
    (ok : legal p r d A = true) : PairAt t A := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨pos,odd⟩,nz⟩,dv⟩,eq⟩,b⟩,c⟩,u⟩,v⟩
  obtain ⟨x,ex⟩ := divide h dv u
  obtain ⟨y,ey⟩ := divide h dv v
  rw [mul_comm d] at ex ey
  have my := middle h s odd nz b ey
  obtain ⟨z,ez,mz⟩ := last h s dv c
  have e := scales_norm eq t
  simp only [Q,M.ev,ex,ey,ez] at e
  have norm : Q ⟨x,y,z⟩=4*m n := by
    rw [← s.norm]
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    simp only [Q]
    linear_combination e
  unfold PairAt
  rw [ey,ez]
  by_contra! w
  have l : y ≤ 5 := by
    by_contra! f
    exact (not_lt.mpr w.1) (mul_pos (by omega) pos)
  have z' : z ≤ 1 := by
    by_contra! f
    exact (not_lt.mpr w.2) (mul_pos (by omega) pos)
  exact fail ⟨⟨x,y,z⟩,⟨norm,my,mz⟩,l,z'⟩

end Lifts.Eight
