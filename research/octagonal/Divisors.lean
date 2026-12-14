import Binary

/-!
# Prime divisors of the remaining squarefree arguments

If every prime factor permits the same one of the three binary
forms, use CRT. Conversely, failure requires a negative symbol
for every form, and two distinct negative symbols for one form.
-/

namespace Oct.Shift.Binary

open scoped NumberTheorySymbols

theorem merge {m n : ℕ} {a : ℤ} (c : m.Coprime n)
    (hm : IsSquare (a : ZMod m)) (hn : IsSquare (a : ZMod n)) :
    IsSquare (a : ZMod (m*n)) := by
  let e := ZMod.chineseRemainder c
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  refine ⟨e.symm (x,y),e.injective ?_⟩
  rw [map_intCast,map_mul,e.apply_symm_apply]
  exact Prod.ext hx hy

theorem combine {d : ℕ} {a : ℤ} (sf : Squarefree d)
    (test : ∀ p : ℕ, p.Prime → p∣d → J(a | p)≠-1) :
    IsSquare (a : ZMod d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases u : d=1
    · subst d
      exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd u
    have : Fact p.Prime := ⟨hp⟩
    have sq : IsSquare (a : ZMod p) := by
      by_contra t
      exact test p hp hpd (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr t)
    obtain ⟨v,rfl⟩ := hpd
    have lt : v < p*v :=
      by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero
        (fun h => sf.ne_zero (by rw [h,mul_zero])))
    exact merge (Nat.coprime_of_squarefree_mul sf) sq
      (ih v lt (sf.squarefree_of_dvd (dvd_mul_left _ _))
        (fun q hq hqv => test q hq (dvd_mul_of_dvd_right hqv p)))

theorem divisor_form {d : ℕ} {g : ℤ} (sf : Squarefree d) (hg : Choice g)
    (test : ∀ p : ℕ, p.Prime → p∣d → J(-g | p)≠-1) : Rooted d := by
  obtain ⟨t,h⟩ := combine sf test
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective t
  refine ⟨g,hg,b,(ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp ?_⟩
  push_cast at h ⊢
  rw [sq,←h,neg_add_cancel]

def Blocks (d : ℕ) (g : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p∣d ∧ J(-g | p) = -1

theorem blocked {d : ℕ} (sf : Squarefree d) (f : ¬Rooted d) (g : ℤ) (hg : Choice g) :
    ∃ p : ℕ, Blocks d g p := by
  by_contra! t
  exact f (divisor_form sf hg (fun p hp hpd h => t p ⟨hp,hpd,h⟩))

theorem double {d : ℕ} (sf : Squarefree d) (h : Eligible d) (f : ¬Rooted d) :
    ∃ g : ℤ, Choice g ∧ ∃ p q : ℕ, p≠q ∧ Blocks d g p ∧ Blocks d g q := by
  obtain ⟨g,hg,c⟩ : ∃ g : ℤ, Choice g ∧ J(-g | d)=1 := by
    rcases one_character h with z|z|z
    · exact ⟨70,Or.inl rfl,z⟩
    · exact ⟨105,Or.inr (Or.inl rfl),z⟩
    · exact ⟨210,Or.inr (Or.inr rfl),z⟩
  obtain ⟨p,hp,⟨n,rfl⟩,b⟩ := blocked sf f g hg
  have t : J(-g | n) = -1 := by
    rw [jacobiSym.mul_right' (-g) (b₂:=n) hp.ne_zero (fun u => sf.ne_zero (by rw [u,mul_zero])),b] at c
    omega
  obtain ⟨q,hq,hqn,w⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one t
  refine ⟨g,hg,p,q,?_,⟨hp,dvd_mul_right _ _,b⟩,hq,dvd_mul_of_dvd_right hqn p,w⟩
  rintro rfl
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul sf) hqn

theorem characterized {d : ℕ} (sf : Squarefree d) :
    ¬Rooted d ↔ ∀ g : ℤ, Choice g → ∃ p : ℕ, Blocks d g p := by
  refine ⟨blocked sf,?_⟩
  rintro test ⟨g,hg,b,bg⟩
  obtain ⟨p,_,pd,hp⟩ := test g hg
  have t : (p:ℤ)∣d := by exact_mod_cast pd
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (t.trans bg)
  push_cast at e
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
  refine ⟨b,?_⟩
  push_cast
  linear_combination -e

theorem common {d : ℕ} (sf : Squarefree d) (h : Eligible d)
    (c : ∃ g : ℤ, Choice g ∧ ∀ p : ℕ, p.Prime → p∣d → J(-g | p)=1) : Equation d := by
  obtain ⟨g,hg,t⟩ := c
  exact from_root h (divisor_form sf hg
    (fun p hp hd => by rw [t p hp hd]; decide))

def Hard (d : ℕ) : Prop :=
  (∀ g : ℤ, Choice g → ∃ p : ℕ, Blocks d g p) ∧
  (∃ g : ℤ, Choice g ∧ ∃ p q : ℕ, p≠q ∧ Blocks d g p ∧ Blocks d g q)

theorem hard_iff {d : ℕ} (sf : Squarefree d) (h : Eligible d) :
    Hard d ↔ ¬Rooted d :=
  ⟨fun c => (characterized sf).mpr c.1,fun f => ⟨blocked sf f,double sf h f⟩⟩

theorem Hard.composite {d : ℕ} (c : Hard d) : ¬ d.Prime := by
  obtain ⟨_,_,p,q,diff,⟨hp,u,_⟩,hq,v,_⟩ := c.2
  intro hd
  exact diff (((Nat.prime_dvd_prime_iff_eq hp hd).mp u).trans
    ((Nat.prime_dvd_prime_iff_eq hq hd).mp v).symm)

end Oct.Shift.Binary
