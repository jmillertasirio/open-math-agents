import Shapes

/-!
# An explicit test using the two primes

The previous table uses only p and q modulo 24 and the common
character of -35. Refine it by the common square class modulo 5 and
the character of q modulo p. Quadratic reciprocity gives the other
character for free. We count signatures, without a density assumption.
-/

namespace Oct.Shift.Pairs

open scoped NumberTheorySymbols

variable {p q : ℕ}

def swapped (r s : ℕ) (c : ℤ) : ℤ := if r%4=3 ∧ s%4=3 then -c else c

def permits (r s : ℕ) (w : Bool) (i j : ℤ) : Prop :=
  (w=true ∧ i≠ -1 ∧ two (fold s)*j≠ -1) ∨
  (w=false ∧ two (fold r)*three (fold r)*i≠ -1 ∧ three (fold s)*j≠ -1)

instance (r s : ℕ) (w : Bool) (i j : ℤ) : Decidable (permits r s w i j) := by
  unfold permits;infer_instance

def test (r s : ℕ) (a : ℤ) (w : Bool) (c : ℤ) : Prop :=
  accept a (fold r) (fold s) ∨
  (a=1 ∧ ¬permits r s w c (swapped r s c) ∧ ¬permits s r w (swapped r s c) c)

instance (r s : ℕ) (a : ℤ) (w : Bool) (c : ℤ) : Decidable (test r s a w c) := by
  unfold test;infer_instance

theorem reduced (r : ℕ) : fold (r%24)=fold r := by simp [fold]

theorem needed (h : Eligible (p*q)) (z : one_way p q) :
    permits (p%24) (q%24) (decide (square5 p)) J(q | p) J(p | q) := by
  obtain ⟨u,v⟩ := unit h (dvd_mul_right _ _)
  obtain ⟨f,g⟩ := unit h (dvd_mul_left _ _)
  obtain ⟨_,j,k⟩ := folded u v
  obtain ⟨_,l,m⟩ := folded f g
  unfold permits
  rw [reduced,reduced,←j,←k,←l,←m]
  unfold one_way Pairing.Both at z
  simpa only [decide_eq_true_eq,decide_eq_false_iff_not,
    show (6:ℤ)=2*3 by rfl,jacobiSym.mul_left] using z

theorem reciprocity (h : Eligible (p*q)) :
    swapped (p%24) (q%24) J(q | p) = J(p | q) := by
  unfold swapped
  rw [show p%24%4=p%4 by omega,show q%24%4=q%4 by omega]
  exact jacobiSym.quadratic_reciprocity_if
    (Nat.odd_iff.mp (unit h (dvd_mul_right _ _)).1)
    (Nat.odd_iff.mp (unit h (dvd_mul_left _ _)).1)

theorem refined (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (x : test (p%24) (q%24) J(-35 | p) (decide (square5 p)) J(q | p)) : Equation (p*q) := by
  unfold test at x
  rw [reduced,reduced,reciprocity h] at x
  rcases x with x|⟨a,i,j⟩
  · exact semiprime h hp hq x
  apply avoid_both h hp hq a (fun z => i (needed h z))
  intro z
  have r := needed (by rwa [mul_comm] : Eligible (q*p)) z
  rw [show decide (square5 p)=decide (square5 q) from decide_eq_decide.mpr (homogeneous h)] at j
  exact j r

theorem residues (h : Eligible (p*q)) :
    p%3=q%3 ∧ p%2=1 ∧ q%2=1 ∧ p%3≠0 ∧ q%3≠0 := by
  obtain ⟨u,v⟩ := unit h (dvd_mul_right _ _)
  obtain ⟨f,g⟩ := unit h (dvd_mul_left _ _)
  have c : p*q%3=1 := by
    obtain ⟨s,t⟩ := h.2
    have low := (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.residues t).1.units.1
    omega
  rw [Nat.mul_mod] at c
  have t : ∀ i j : Fin 3, i.val*j.val%3=1 → i=j := by decide
  exact ⟨congrArg Fin.val (t ⟨p%3,by omega⟩ ⟨q%3,by omega⟩ c),
    Nat.odd_iff.mp u,Nat.odd_iff.mp f,by omega,by omega⟩

def values : List ℕ := [1,5,7,11,13,17,19,23]

theorem values_complete (h : Eligible (p*q)) :
    p%24 ∈ values ∧ q%24 ∈ values ∧ p%24%3=q%24%3 := by
  have t := residues h
  simp only [values,List.mem_cons,List.not_mem_nil,or_false]
  omega

def signatures := values.flatMap fun r => (values.filter fun s => r%3 == s%3).flatMap fun s =>
  [1,-1].flatMap fun a : ℤ => [true,false].flatMap fun w =>
    [1,-1].map fun c : ℤ => (r,s,a,w,c)

theorem signs (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q) :
    (p%24,q%24,J(-35 | p),decide (square5 p),J(q | p)) ∈ signatures := by
  obtain ⟨r,s,e⟩ := values_complete h
  have x := (equal_character h hp hq).2
  have z : J(q | p)=1 ∨ J(q | p)= -1 :=
    jacobiSym.eq_one_or_neg_one ((Nat.coprime_primes hq hp).mpr (Ne.symm n)).gcd_eq_one
  unfold signatures
  apply List.mem_flatMap.mpr
  refine ⟨_,r,List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨s,beq_iff_eq.mpr e⟩,?_⟩⟩
  rcases x with i|i <;> rcases z with j|j <;> cases k : decide (square5 p) <;>
    simp [i,j]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem refined_count :
    signatures.length=256 ∧
    (signatures.filter (fun ⟨r,s,a,_,_⟩ => decide (accept a (fold r) (fold s)))).length=152 ∧
    (signatures.filter (fun ⟨r,s,a,w,c⟩ => decide (test r s a w c))).length=176 := by
  decide +kernel

/-- If both primes are 3 or 5 modulo 8 and p is a square modulo 5,
the character of q modulo p does not matter. -/
theorem simple (h : Eligible (p*q)) (hp : p.Prime) (hq : q.Prime)
    (e : p%8=3 ∨ p%8=5) (f : q%8=3 ∨ q%8=5) (w : square5 p) :
    Equation (p*q) := by
  by_cases n : p=q
  · subst q
    exact Lattice.square_case h p (by push_cast;ring)
  have r : p%24=5 ∨ p%24=11 ∨ p%24=13 ∨ p%24=19 := by
    have := residues h
    omega
  have s : q%24=5 ∨ q%24=11 ∨ q%24=13 ∨ q%24=19 := by
    have := residues h
    omega
  have x := (equal_character h hp hq).2
  have z : J(q | p)=1 ∨ J(q | p)= -1 :=
    jacobiSym.eq_one_or_neg_one ((Nat.coprime_primes hq hp).mpr (Ne.symm n)).gcd_eq_one
  apply refined h hp hq
  rw [decide_eq_true w]
  have k := (values_complete h).2.2
  rcases r with a|a|a|a <;> rcases s with b|b|b|b <;>
    rcases x with c|c <;> rcases z with d|d <;> rw [a,b,c,d] <;> first | decide +kernel | omega

end Oct.Shift.Pairs
