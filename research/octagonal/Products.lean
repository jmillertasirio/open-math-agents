import Divisors

/-!
# Combining representations at discriminant -140

For a positive odd divisor a with a square root of -35, binary reduction
gives either a norm x²+35y² or a quarter of such a norm with x,y odd.
An additional factor 5 is allowed in either case. Keeping the exponent
arbitrary makes multiplication uniform.

Two odd pairs can be multiplied with either choice of conjugation.
One choice gives an integral norm and the other another odd pair.
-/

namespace Oct.Shift.Products

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal
open Binary

def Split (m : ℕ) : Prop := ∃ b : ℤ, (m:ℤ) ∣ b^2+35

def Integral (m : ℕ) : Prop :=
  ∃ (j : ℕ) (x y : ℤ), (m:ℤ)*5^j = x^2 + 35*y^2

def Half (m : ℕ) : Prop :=
  ∃ (j : ℕ) (x y : ℤ), 4*(m:ℤ)*5^j = x^2 + 35*y^2 ∧ x%2=1 ∧ y%2=1

theorem down {m : ℕ} {x y : ℤ} (e : 4*(m:ℤ) = x^2+35*y^2) :
    Integral m ∨ Half m := by
  have a := squares4 x
  have b := squares4 y
  by_cases h : 2 ∣ x
  · obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ : 2 ∣ y := by
      have q : (2*u)^2=4*u^2 := by ring
      have s := squares4 y
      have r := Int.mul_emod y y 2
      rw [←sq] at r
      by_cases l : y%2=0
      · exact Int.dvd_of_emod_eq_zero l
      rw [show y%2=1 by omega] at r
      omega
    exact Or.inl ⟨0,u,v,by linarith only [e]⟩
  · have r := Int.mul_emod x x 2
    have s := Int.mul_emod y y 2
    rw [←sq,show x%2=1 by omega] at r
    rw [←sq] at s
    refine Or.inr ⟨0,x,y,by simpa using e,by omega,?_⟩
    by_contra f
    rw [show y%2=0 by omega] at s
    omega

theorem three_aux {m : ℕ} {u v : ℤ}
    (e : (m:ℤ)*3 = u^2+35*v^2) (h : 3 ∣ u-5*v) :
    Integral m ∨ Half m := by
  obtain ⟨t,ht⟩ := h
  have f : u=3*t+5*v := by omega
  rw [f] at e
  have q : 4*((5*m:ℕ):ℤ)=(5*t+20*v)^2+35*t^2 := by
    push_cast
    linarith only [e]
  rcases down q with ⟨j,x,y,w⟩|⟨j,x,y,w,a,b⟩
  · left
    refine ⟨j+1,x,y,?_⟩
    rw [←w,pow_succ]
    push_cast
    ring
  · right
    refine ⟨j+1,x,y,?_,a,b⟩
    rw [←w,pow_succ]
    push_cast
    ring

theorem three {m : ℕ} {u v : ℤ} (e : (m:ℤ)*3 = u^2+35*v^2) :
    Integral m ∨ Half m := by
  have c : (3:ℤ) ∣ (u-5*v)*(u+5*v) :=
    ⟨(m:ℤ)-20*v^2,by linear_combination -e⟩
  rcases Int.prime_three.dvd_or_dvd c with h|h
  · exact three_aux e h
  exact three_aux (u:=u) (v:= -v) (by simpa using e) (by simpa using h)

theorem decompose {m : ℕ} (hm : (m:ℤ)%2=1) (h : Split m) :
    Integral m ∨ Half m := by
  obtain ⟨b,c,he⟩ := h
  obtain ⟨k,u,v,hk,l,e,_⟩ := reduce_binary (m:=(m:ℤ)) (by decide : 0<(35:ℤ))
    (by omega : 0<(m:ℤ)) he (by
      intro x y
      exact ⟨m*x+b*y,y,by linear_combination -y^2*he⟩)
  have hi : k≤6 := by
    by_contra! t
    nlinarith
  have no : k≠2 ∧ k≠6 := by
    have a := squares4 u
    have b := squares4 v
    constructor <;> rintro rfl <;> omega
  rcases (show k=1 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨0,u,v,by simpa using e⟩
  · exact three e
  · exact down (by rw [mul_comm];exact e)
  · exact Or.inl ⟨1,u,v,by simpa using e⟩

theorem divide_five {x : ℤ} (h : 5∣x^2) : 5∣x :=
  (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow h

/-- The auxiliary powers of five are unnecessary when testing a number. -/
theorem normalize {m x y : ℤ} {j : ℕ} (e : m*5^j=x^2+35*y^2) :
    ∃ u v : ℤ, (m=u^2+35*v^2 ∨ m=5*u^2+7*v^2) ∧ u%2=x%2 ∧ v%2=y%2 := by
  induction j using Nat.strong_induction_on generalizing x y with
  | h j ih =>
    rcases j with _|(_|j)
    · exact ⟨x,y,Or.inl (by simpa using e),rfl,rfl⟩
    · norm_num at e
      obtain ⟨r,rfl⟩ : 5∣x := divide_five ⟨m-7*y^2,by linarith only [e]⟩
      exact ⟨r,y,Or.inr (by linarith only [e]),by omega,rfl⟩
    · rw [pow_succ,pow_succ] at e
      obtain ⟨r,rfl⟩ : 5∣x := divide_five ⟨5*m*5^j-7*y^2,by linarith only [e]⟩
      obtain ⟨t,rfl⟩ : 5∣y := divide_five (by
        have f : 5 ∣ 7*y^2 := ⟨m*5^j-r^2,by linarith only [e]⟩
        exact ((show Prime (5:ℤ) by norm_num).dvd_or_dvd f).resolve_left (by decide))
      obtain ⟨u,v,q,c,d⟩ := ih j (by omega) (x:=r) (y:=t) (by linarith only [e])
      exact ⟨u,v,q,by omega,by omega⟩

theorem integral_iff {m : ℕ} : Integral m ↔
    ∃ u v : ℤ, (m:ℤ)=u^2+35*v^2 ∨ (m:ℤ)=5*u^2+7*v^2 := by
  constructor
  · rintro ⟨_,_,_,e⟩
    obtain ⟨u,v,q,_⟩ := normalize e
    exact ⟨u,v,q⟩
  · rintro ⟨u,v,f|f⟩
    · exact ⟨0,u,v,by simpa using f⟩
    exact ⟨1,5*u,v,by rw [f];ring⟩

theorem half_iff {m : ℕ} : Half m ↔
    ∃ u v : ℤ, (4*(m:ℤ)=u^2+35*v^2 ∨ 4*(m:ℤ)=5*u^2+7*v^2) ∧ u%2=1 ∧ v%2=1 := by
  constructor
  · rintro ⟨_,_,_,e,h,k⟩
    obtain ⟨u,v,q,c,d⟩ := normalize e
    exact ⟨u,v,q,c.trans h,d.trans k⟩
  · rintro ⟨u,v,f|f,h,k⟩
    · exact ⟨0,u,v,by simpa using f,h,k⟩
    exact ⟨1,5*u,v,by rw [f];ring,by omega,k⟩

theorem strip {m : ℕ} (h : Eligible m) (i : Integral m) : ∃ u v : ℤ, (m:ℤ)=u^2+35*v^2 := by
  obtain ⟨r,y,f|f⟩ := integral_iff.mp i
  · exact ⟨r,y,f⟩
  obtain ⟨_,s,t⟩ := h
  have a : (s:ℤ)^2*m ≡ 1 [ZMOD 5] :=
    (show (s:ℤ)^2*m ≡ 1 [ZMOD 210] by exact_mod_cast t).of_dvd (by decide)
  have b : (s:ℤ)^2*m=5*(s*r)^2+7*(s*y)^2 := by rw [f];ring
  have c := squares5 ((s:ℤ)*y)
  have := a.eq
  omega

theorem solve {m : ℕ} (h : Eligible m) (i : Integral m) : Equation m := by
  obtain ⟨u,v,r⟩ := strip h i
  by_cases z : v=0
  · exact Lattice.square_case h u (by simpa [z] using r.symm)
  have q : (u-v)^2+(u-v)*(2*v)+9*(2*v)^2+70*(0:ℤ)^2=m := by rw [r];ring
  by_contra f
  have unit := (residues h.2.choose_spec).1.units.1
  have w := (orient (x:=u-v) (y:=2*v) (z:=0) q (by omega) (by omega) f
    (Or.inl (by omega))).1
  omega

theorem multiply {a b : ℕ} (p : Integral a) (q : Integral b) : Integral (a*b) := by
  obtain ⟨i,x,y,f⟩ := p
  obtain ⟨j,u,v,g⟩ := q
  refine ⟨i+j,x*u-35*y*v,x*v+y*u,?_⟩
  rw [pow_add,Nat.cast_mul,mul_mul_mul_comm,f,g]
  ring

theorem odd_factor {a b : ℕ} (p : Half a) (q : Integral b) (h : (b:ℤ)%2=1) :
    Half (a*b) := by
  obtain ⟨i,x,y,f,hx,hy⟩ := p
  obtain ⟨j,u,v,g⟩ := q
  have z : ((5:ℤ)^j)%2=1 := by
    simpa using ((show (5:ℤ) ≡ 1 [ZMOD 2] by decide).pow j).eq
  have w : (u+v)%2=1 := by
    have w := congrArg (·%2) g
    rw [Int.mul_emod,h,z,Int.add_emod,Int.mul_emod 35,sq,sq,Int.mul_emod u,Int.mul_emod v] at w
    rcases (show u%2=0 ∨ u%2=1 by omega) with m|m <;>
      rcases (show v%2=0 ∨ v%2=1 by omega) with n|n <;> rw [m,n] at w <;> norm_num at w <;> omega
  refine ⟨i+j,x*u-35*y*v,x*v+y*u,?_,?_,?_⟩
  · rw [pow_add,Nat.cast_mul,show 4*((a:ℤ)*b)*(5^i*5^j)=4*a*5^i*(b*5^j) by ring,f,g]
    ring
  · rw [Int.sub_emod,Int.mul_emod,Int.mul_emod (35*y),Int.mul_emod 35,hx,hy]
    norm_num
    omega
  · rw [Int.add_emod,Int.mul_emod,Int.mul_emod y,hx,hy]
    norm_num
    omega

theorem divide_pair {c x y : ℤ} (e : 4*c=x^2+35*y^2) : x%2=y%2 := by
  have r := Int.mul_emod x x 2
  have s := Int.mul_emod y y 2
  rw [←sq] at r s
  rcases (show x%2=0 ∨ x%2=1 by omega) with u|u <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with v|v <;> rw [u] at r <;> rw [v] at s <;> omega

theorem quarter {m j : ℕ} {x y : ℤ} (e : 16*(m:ℤ)*5^j=x^2+35*y^2) :
    (y%4=0 → Integral m) ∧ (y%4=2 → Half m) := by
  have t := divide_pair (c:=4*(m:ℤ)*5^j) (x:=x) (y:=y) (by linarith only [e])
  suffices 2 ∣ y → (y%4=0 → Integral m) ∧ (y%4=2 → Half m) from
    ⟨fun q => (this (by omega)).1 q,fun q => (this (by omega)).2 q⟩
  intro h
  obtain ⟨u,rfl⟩ : 2 ∣ x := by omega
  obtain ⟨v,rfl⟩ := h
  have f : 4*((m:ℤ)*5^j)=u^2+35*v^2 := by linarith only [e]
  have p := divide_pair f
  constructor
  · intro q
    obtain ⟨a,rfl⟩ : 2 ∣ u := by omega
    obtain ⟨b,rfl⟩ : 2 ∣ v := by omega
    exact ⟨j,a,b,by linarith only [f]⟩
  · intro q
    exact ⟨j,u,v,by linarith only [f],by omega,by omega⟩

theorem two_halves {a b : ℕ} (p : Half a) (q : Half b) :
    Integral (a*b) ∧ Half (a*b) := by
  obtain ⟨i,x,y,f,hx,hy⟩ := p
  obtain ⟨j,u,v,g,hu,hv⟩ := q
  have e : 16*((a*b:ℕ):ℤ)*5^(i+j)=(x^2+35*y^2)*(u^2+35*v^2) := by
    rw [←f,←g,Nat.cast_mul,pow_add];ring
  have r := quarter (m:=a*b) (j:=i+j) (x:=x*u-35*y*v) (y:=x*v+y*u) (by rw [e];ring)
  have s := quarter (m:=a*b) (j:=i+j) (x:=x*u+35*y*v) (y:=x*v-y*u) (by rw [e];ring)
  have a1 : x*v%2=1 := by rw [Int.mul_emod,hx,hv];decide
  have b1 : y*u%2=1 := by rw [Int.mul_emod,hy,hu];decide
  rcases (show (x*v+y*u)%4=0 ∨ (x*v+y*u)%4=2 by omega) with h|h
  · exact ⟨r.1 h,s.2 (by omega)⟩
  · exact ⟨s.1 (by omega),r.2 h⟩

theorem split_divisor {m a : ℕ} (h : Split m) (d : a ∣ m) : Split a := by
  obtain ⟨x,t⟩ := h
  exact ⟨x,(show (a:ℤ)∣m by exact_mod_cast d).trans t⟩

theorem odd_divisor {m a : ℕ} (h : Eligible m) (d : a ∣ m) : (a:ℤ)%2=1 := by
  have h₀ := (residues h.2.choose_spec).1.units.1
  have u : (a:ℤ)∣m := by exact_mod_cast d
  have v : ¬(2:ℤ)∣a := fun e => (show ¬(2:ℤ)∣m by omega) (e.trans u)
  omega

theorem with_two {m a b c : ℕ} (h : Eligible m) (root : Split m)
    (t : a*b*c=m) (p : Half a) (q : Half b) : Equation m := by
  have d : c ∣ m := t ▸ dvd_mul_left _ _
  have z := odd_divisor h d
  apply solve h
  rw [←t]
  rcases decompose z (split_divisor root d) with r|r
  · exact multiply (two_halves p q).1 r
  exact (two_halves (two_halves p q).2 r).1

theorem primes_make {m : ℕ} (nz : m≠0)
    (t : ∀ p : ℕ, p.Prime → p∣m → Integral p) : Integral m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases v : m=1
    · subst m
      exact ⟨0,1,0,by norm_num⟩
    obtain ⟨p,hp,u⟩ := Nat.exists_prime_and_dvd v
    have j := t p hp u
    obtain ⟨k,rfl⟩ := u
    have a : k ≠ 0 := by rintro rfl;exact nz (mul_zero _)
    have lt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero a)
    exact multiply j (ih k lt a (fun q hq b => t q hq (dvd_mul_of_dvd_right b p)))

theorem product_rule {m p q : ℕ} (h : Eligible m) (s : Split m)
    (hp : p.Prime) (hq : q.Prime) (a : p∣m) (b : q∣m) (w : p≠q)
    (u : Half p) (v : Half q) : Equation m := by
  have cp := (Nat.coprime_primes hp hq).mpr w
  obtain ⟨c,t⟩ := cp.mul_dvd_of_dvd_of_dvd a b
  exact with_two h s t.symm u v

/-- The exceptional factor is unique. Every other prime divisor has an
integral representation and no odd numerator representation. -/
def Single (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p∣m ∧ Half p ∧ ¬Integral p ∧
    ∀ q : ℕ, q.Prime → q∣m → p≠q → Integral q ∧ ¬Half q

theorem single {m : ℕ} (h : Eligible m) (r : Split m) (f : ¬Equation m) : Single m := by
  have bad : ¬ ∀ p : ℕ, p.Prime → p∣m → Integral p := by
    intro t
    exact f (solve h (primes_make (by have l := odd_divisor h (dvd_refl m);omega) t))
  push Not at bad
  obtain ⟨p,hp,a,b⟩ := bad
  have u := (decompose (odd_divisor h a) (split_divisor r a)).resolve_left b
  refine ⟨p,hp,a,u,b,?_⟩
  intro q hq t w
  have v : ¬Half q := fun k => f (product_rule h r hp hq a t w u k)
  exact ⟨(decompose (odd_divisor h t) (split_divisor r t)).resolve_right v,v⟩

open scoped NumberTheorySymbols

theorem split_of_primes {m : ℕ} (sf : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p∣m → J(-35 | p)≠-1) : Split m := by
  obtain ⟨t,e⟩ := combine sf h
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective t
  refine ⟨b,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_⟩
  push_cast at e ⊢
  rw [sq,←e,neg_add_cancel]

theorem two_negative {m : ℕ} (sf : Squarefree m) (h : Eligible m) (f : ¬Split m) :
    ∃ p q : ℕ, p≠q ∧ Blocks m 35 p ∧ Blocks m 35 q := by
  have z := character h
  have b : ¬∀ p : ℕ, p.Prime → p∣m → J(-35 | p)≠-1 :=
    fun g => f (split_of_primes sf g)
  push Not at b
  obtain ⟨p,hp,⟨n,rfl⟩,b⟩ := b
  have t : J(-35 | n) = -1 := by
    rw [jacobiSym.mul_right' (-35) (b₂:=n) hp.ne_zero
      (fun u => sf.ne_zero (by rw [u,mul_zero])),b] at z
    omega
  obtain ⟨q,hq,hqn,w⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one t
  refine ⟨p,q,?_,⟨hp,dvd_mul_right _ _,b⟩,hq,dvd_mul_of_dvd_right hqn p,w⟩
  rintro rfl
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul sf) hqn

def Unresolved (m : ℕ) : Prop :=
  (∃ p q : ℕ, p≠q ∧ Blocks m 35 p ∧ Blocks m 35 q) ∨ (Split m ∧ Single m)

theorem classify {m : ℕ} (sf : Squarefree m) (h : Eligible m) (e : ¬Equation m) :
    Unresolved m := by
  by_cases t : Split m
  · exact Or.inr ⟨t,single h t e⟩
  exact Or.inl (two_negative sf h t)

end Oct.Shift.Products
