import Products

/-!
# A test on the two prime factors of an eligible semiprime

Fold residues modulo 24 by identifying a with -a. The resulting class
is 1, 5, 7 or 11. It gives both characters of 2 and 3 at that prime.
The character of -35 is the same at the two primes.
-/

namespace Oct.Shift.Pairs

open scoped NumberTheorySymbols

def fold (p : ℕ) : ℕ := min (p%24) (24-p%24)

def allowed (r : ℕ) : Prop := r=1 ∨ r=5 ∨ r=7 ∨ r=11

def two (r : ℕ) : ℤ := if r=1 ∨ r=7 then 1 else -1

def three (r : ℕ) : ℤ := if r=1 ∨ r=11 then 1 else -1

def accept (a : ℤ) (r s : ℕ) : Prop :=
  (a=1 ∧ (r=1 ∨ s=1 ∨ r=s)) ∨ (a= -1 ∧ r≠1 ∧ s≠1)

instance (a : ℤ) (r s : ℕ) : Decidable (accept a r s) := by unfold accept; infer_instance

theorem unit {d p : ℕ} (h : Eligible d) (u : p∣d) : Odd p ∧ ¬3∣p := by
  obtain ⟨_,s,t⟩ := h
  have c : d.Coprime 210 := Nat.coprime_of_mul_modEq_one (s^2) (by rw [mul_comm];exact t)
  have a : ¬2∣p := fun e => Nat.prime_two.coprime_iff_not_dvd.mp
    (c.of_dvd_right (by decide : 2∣210)).symm (e.trans u)
  have b : ¬3∣p := fun e => Nat.prime_three.coprime_iff_not_dvd.mp
    (c.of_dvd_right (by decide : 3∣210)).symm (e.trans u)
  exact ⟨Nat.odd_iff.mpr (by omega),b⟩

theorem folded {p : ℕ} (o : Odd p) (t : ¬3∣p) :
    allowed (fold p) ∧ J(2 | p)=two (fold p) ∧ J(3 | p)=three (fold p) := by
  rw [jacobiSym.mod_right 2 o,jacobiSym.mod_right 3 o]
  change _ ∧ J(2 | p%8)=_ ∧ J(3 | p%12)=_
  have a := Nat.odd_iff.mp o
  rcases (show p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11 ∨ p%24=13 ∨ p%24=17 ∨
      p%24=19 ∨ p%24=23 by omega) with h|h|h|h|h|h|h|h <;>
    rw [show p%8=p%24%8 by omega,show p%12=p%24%12 by omega,fold,h] <;>
    norm_num [two,three,allowed]

theorem equal_character {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime) :
    J(-35 | p)=J(-35 | q) ∧ (J(-35 | p)=1 ∨ J(-35 | p)= -1) := by
  have a := Binary.character h
  rw [jacobiSym.mul_right' _ hp.ne_zero hq.ne_zero] at a
  rcases jacobiSym.trichotomy (-35) p with u|u|u <;> rw [u] at a ⊢ <;> omega

def both (a x y : ℤ) := a*x=1 ∧ a*y=1

theorem table {r s : ℕ} {a : ℤ} (u : allowed r) (v : allowed s) (z : a=1 ∨ a= -1) :
    accept a r s ↔
      both a (two r) (two s) ∨ both a (three r) (three s) ∨
      both a (two r*three r) (two s*three s) := by
  rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl <;>
    rcases z with rfl|rfl <;> unfold both accept <;> decide

theorem count :
    let V := [1,5,7,11]
    let pairs := V.flatMap (fun p => V.map (fun q => (p,q)))
    let cases := [1,-1].flatMap (fun a : ℤ => pairs.map (fun t => (a,t)))
    cases.length=32 ∧ (cases.filter (fun ⟨a,r,s⟩ => decide (accept a r s))).length=19 := by
  decide +kernel

def commonTest (p q : ℕ) (g : ℤ) := J(-g | p)=1 ∧ J(-g | q)=1

theorem characterize {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime) :
    accept J(-35 | p) (fold p) (fold q) ↔
    commonTest p q 70 ∨ commonTest p q 105 ∨ commonTest p q 210 := by
  obtain ⟨u,v⟩ := unit h (dvd_mul_right _ _)
  obtain ⟨w,z⟩ := unit h (dvd_mul_left _ _)
  obtain ⟨r,r₂,r₃⟩ := folded u v
  obtain ⟨s,s₂,s₃⟩ := folded w z
  obtain ⟨t,i⟩ := equal_character h hp hq
  rw [table r s i]
  unfold both commonTest
  rw [show -(70:ℤ)= -35*2 by decide,show -(105:ℤ)= -35*3 by decide,
    show -(210:ℤ)= -35*(2*3) by decide]
  simp only [jacobiSym.mul_left,r₂,r₃,s₂,s₃,t]

theorem use_test {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (sf : Squarefree (p*q)) {g : ℤ} (hg : Binary.Choice g) (t : commonTest p q g) :
    Equation (p*q) := by
  apply Binary.common sf h
  refine ⟨g,hg,?_⟩
  intro a ha e
  rcases ha.dvd_mul.mp e with f|f
  · rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp f];exact t.1
  rw [(Nat.prime_dvd_prime_iff_eq ha hq).mp f];exact t.2

theorem semiprime {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (k : accept J(-35 | p) (fold p) (fold q)) : Equation (p*q) := by
  by_cases w : p=q
  · subst q
    exact Lattice.square_case h p (by push_cast;ring)
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr w)).mpr
    ⟨hp.squarefree,hq.squarefree⟩
  rcases (characterize h hp hq).mp k with z|z|z
  · exact use_test h hp hq sf (Or.inl rfl) z
  · exact use_test h hp hq sf (Or.inr (Or.inl rfl)) z
  · exact use_test h hp hq sf (Or.inr (Or.inr rfl)) z

/-- In particular, two primes from the same nontrivial folded residue
class always work. No calculation modulo 35 is needed here. -/
theorem same_class {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (e : fold p=fold q) (k : fold p≠1) : Equation (p*q) := by
  apply semiprime h hp hq
  rcases (equal_character h hp hq).2 with a|a
  · exact Or.inl ⟨a,Or.inr (Or.inr e)⟩
  exact Or.inr ⟨a,k,e ▸ k⟩

theorem eight {p q : ℕ} (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (e : p*q%8=1) (k : p%24≠1) (v : p%24≠23) : Equation (p*q) := by
  have c : p*q%3=1 := by
    obtain ⟨s,t⟩ := h.2
    have low := (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.residues t).1.units.1
    omega
  have f : p%8=q%8 := by
    rw [Nat.mul_mod] at e
    have t : ∀ i j : Fin 8, i.val*j.val%8=1 → i=j := by decide
    have u := t ⟨p%8,by omega⟩ ⟨q%8,by omega⟩ e
    exact congrArg Fin.val u
  have w : p%3=q%3 := by
    rw [Nat.mul_mod] at c
    have t : ∀ i j : Fin 3, i.val*j.val%3=1 → i=j := by decide
    have u := t ⟨p%3,by omega⟩ ⟨q%3,by omega⟩ c
    exact congrArg Fin.val u
  apply same_class h hp hq
  · unfold fold;omega
  · unfold fold;omega

end Oct.Shift.Pairs
