import Composition
import Semiprimes

/-!
# Two tests on the factors alone

The two binary shapes are distinguished by the square class modulo 5.
When -35 is a square at the two primes we can apply the pairing test
without first computing either binary representation.
-/

namespace Oct.Shift.Pairs

open Pairing
open scoped NumberTheorySymbols

variable {p q : ℕ} {x y u v : ℤ}

def square5 (p : ℕ) := p%5=1 ∨ p%5=4

instance (p : ℕ) : Decidable (square5 p) := by unfold square5;infer_instance

theorem nonzero5 (h : Eligible (p*q)) : ¬(5:ℤ)∣p ∧ ¬(5:ℤ)∣q := by
  have c := (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.residues
    h.2.choose_spec).2.1
  have r : ¬ 5 ∣ p*q := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp
    (c.of_dvd_right (by decide : 5∣35)).symm
  exact ⟨fun d => r (dvd_mul_of_dvd_left (by exact_mod_cast d) _),
    fun d => r (dvd_mul_of_dvd_right (by exact_mod_cast d) _)⟩

theorem homogeneous (h : Eligible (p*q)) : square5 p ↔ square5 q := by
  obtain ⟨z,l⟩ := nonzero5 h
  obtain ⟨s,t⟩ := h.2
  have v : ((s:ℤ)^2*(p*q:ℕ))%5=1 :=
    ((show (s:ℤ)^2*(p*q:ℕ) ≡ 1 [ZMOD 210] by exact_mod_cast t).of_dvd (by decide)).eq
  push_cast at v
  rw [Int.mul_emod,Int.mul_emod (p:ℤ)] at v
  have a := Binary.squares5 s
  unfold square5
  rcases (show (p:ℤ)%5=1 ∨ (p:ℤ)%5=2 ∨ (p:ℤ)%5=3 ∨ (p:ℤ)%5=4 by omega)
    with h₁|h₁|h₁|h₁ <;> rcases a with h₂|h₂|h₂ <;> rw [h₁,h₂] at v <;> omega

theorem shape (h : Eligible (p*q)) (a : Products.Half p) (c : Products.Integral q) :
    ∃ x y u v : ℤ, x%2=1 ∧ y%2=1 ∧
    ((square5 p ∧ 4*(p:ℤ)=x^2+35*y^2 ∧ (q:ℤ)=u^2+35*v^2) ∨
    (¬square5 p ∧ 4*(p:ℤ)=5*x^2+7*y^2 ∧ (q:ℤ)=5*u^2+7*v^2)) := by
  obtain ⟨x,y,r,i,j⟩ := Products.half_iff.mp a
  obtain ⟨u,v,s⟩ := Products.integral_iff.mp c
  obtain ⟨k,l⟩ := nonzero5 h
  have x' := Binary.squares5 x
  have y' := Binary.squares5 y
  have u' := Binary.squares5 u
  have v' := Binary.squares5 v
  have t := homogeneous h
  refine ⟨x,y,u,v,i,j,?_⟩
  by_cases s₁ : square5 p
  · have s₂ := t.mp s₁
    refine Or.inl ⟨s₁,r.resolve_right ?_,s.resolve_right ?_⟩
    · clear * - s₁ y'
      unfold square5 at *
      omega
    clear * - s₂ v'
    unfold square5 at *
    omega
  have s₂ := mt t.mpr s₁
  refine Or.inr ⟨s₁,r.resolve_left ?_,s.resolve_left ?_⟩
  · clear * - s₁ x' k
    unfold square5 at *
    omega
  clear * - s₂ u' l
  unfold square5 at *
  omega

def one_way (p q : ℕ) :=
  (square5 p ∧ Both p q q (2*p)) ∨ (¬square5 p ∧ Both p q (6*q) (3*p))

theorem only_way (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : Products.Half p) (c : Products.Integral q) : one_way p q := by
  obtain ⟨x,y,u,v,r,s,⟨z,e,f⟩|⟨z,e,f⟩⟩ := shape b.eligible a c
  · exact Or.inl ⟨z,principal b hp hq n e r s f⟩
  exact Or.inr ⟨z,secondary b hp hq n e r s f⟩

theorem reverse (b : Bad (p*q)) : Bad (q*p) := by rw [mul_comm];exact b

theorem either_way (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (s : J(-35 | p)=1) :
    (Products.Half p ∧ Products.Integral q ∧ one_way p q) ∨
    (Products.Half q ∧ Products.Integral p ∧ one_way q p) := by
  have g := (equal_character b.eligible hp hq).1
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr n)).mpr
    ⟨hp.squarefree,hq.squarefree⟩
  have t : Products.Split (p*q) := by
    apply Products.split_of_primes sf
    intro r hr d
    rcases hr.dvd_mul.mp d with a|a
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp a,s];decide
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp a,←g,s];decide
  obtain ⟨r,hr,d,a,_,c⟩ := Products.single b.eligible t b.miss
  rcases hr.dvd_mul.mp d with j|j
  · have l := (Nat.prime_dvd_prime_iff_eq hr hp).mp j
    subst r
    have y := (c q hq (dvd_mul_left _ _) n).1
    exact Or.inl ⟨a,y,only_way b hp hq n a y⟩
  have l := (Nat.prime_dvd_prime_iff_eq hr hq).mp j
  subst r
  have y := (c p hp (dvd_mul_right _ _) n.symm).1
  exact Or.inr ⟨a,y,only_way (reverse b) hq hp n.symm a y⟩

theorem avoid_both (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (s : J(-35 | p)=1) (i : ¬one_way p q) (j : ¬one_way q p) : Equation (p*q) := by
  by_cases n : p=q
  · subst q
    exact Lattice.square_case h p (by push_cast;ring)
  by_contra f
  rcases either_way ⟨h,f⟩ hp hq n s with r|r
  · exact i r.2.2
  exact j r.2.2

end Oct.Shift.Pairs
