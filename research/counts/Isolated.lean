import Upper

/-!
# Isolated large values of A160324

A peak can dominate the sum of its neighbours in any fixed window by
an arbitrarily large factor. This holds simultaneously with a lower
bound of any fixed multiple of the square root of its input.
-/

namespace Peaks
open Finset OeisA160324

def around (J n : ℕ) := ∑ j ∈ Icc 1 J, (a (n+j)+a (n-j))

variable {q M : ℕ} [NeZero q] [NeZero M] (B : Band q M)

omit [NeZero q] [NeZero M] in
theorem records_eq [Fintype (Label B)] (j : ℤ) :
    Nat.card (Records B j) = ∑ u : Label B, a (shifted j u.val.2) := by
  unfold Records
  rw [Nat.card_sigma]
  simp only [← agrees,SunRatio.count]

theorem size_total [Fintype (Label B)] :
    ∑ u : Label B, u.val.2.sqrt ≤ 384*(4*q)^3*M^3*(B.k*B.k) := by
  have hw : 0<4*q*M := Nat.pos_of_ne_zero (NeZero.ne _)
  calc
    _ ≤ ∑ _ : Label B, 3*B.X.sqrt :=
      sum_le_sum fun u _ => size_near u.property.2.1 hw (min_width B)
    _ = Nat.card (Label B) * (3*B.X.sqrt) := by
      simp only [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ M*(8*(4*q)*B.X.sqrt)*(3*B.X.sqrt) := Nat.mul_le_mul_right _ (label_bound B)
    _ ≤ M*(8*(4*q)*(4*(4*q*M)*B.k))*(3*(4*(4*q*M)*B.k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ B.hi)) (Nat.mul_le_mul_left _ B.hi)
    _ = _ := by ring

theorem around_total [Fintype (Label B)] {J : ℕ} (ht : 8≤B.X.sqrt) (hJ : J≤B.X.sqrt)
    (small : ∀ j : ℤ, j≠0 → j.natAbs≤J → Nat.card (Surface (ZMod M) (12*j))≤M^3) :
    ∑ u : Label B, around J u.val.2 ≤ 2*J*(49152*(4*q)^3*M^3*(B.k*B.k)) := by
  let C := 49152*(4*q)^3*M^3*(B.k*B.k)
  have one (j : ℤ) (h : j≠0) (l : j.natAbs≤J) :
      ∑ u : Label B, a (shifted j u.val.2) ≤ C := by
    rw [←records_eq]
    exact neighbour_bound B (l.trans hJ) ht (small j h l)
  have right (j n : ℕ) : shifted j n=n+j := by unfold shifted;omega
  have left (j n : ℕ) : shifted (-(j:ℤ)) n=n-j := by unfold shifted;omega
  unfold around
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ Icc 1 J, (C+C))
  · apply sum_le_sum
    intro j hj
    obtain ⟨j0,h⟩ := mem_Icc.mp hj
    have up := one j (by omega) (by omega)
    have dn := one (-j) (by omega) (by omega)
    simp only [right] at up
    simp only [left] at dn
    rw [sum_add_distrib]
    exact Nat.add_le_add up dn
  simp only [sum_const,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel]
  dsimp [C]
  apply le_of_eq
  ring

theorem find_peak {J c : ℕ} (ht : 8≤B.X.sqrt) (hJ : J≤B.X.sqrt)
    (rich0 : c*(384+2*J*49152)*(4*q)^3*M^3<Nat.card (Surface (ZMod M) 0))
    (small : ∀ j : ℤ, j≠0 → j.natAbs≤J → Nat.card (Surface (ZMod M) (12*j))≤M^3) :
    ∃ u : Label B, c*(u.val.2.sqrt+around J u.val.2)<a u.val.2 := by
  classical
  let : Fintype (Label B) := Fintype.ofFinite _
  by_contra! h
  have f := sum_le_sum (s:=univ) (fun u _ => h u)
  rw [←mul_sum,sum_add_distrib] at f
  have g := low_bound B
  rw [records_eq] at g
  simp only [shifted,add_zero,Int.toNat_natCast] at g
  have z := g.trans (f.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (size_total B)
    (around_total B ht hJ small))))
  apply (Nat.mul_lt_mul_of_pos_right rich0 (Nat.mul_pos B.kpos B.kpos)).not_ge
  exact z.trans (by apply le_of_eq;ring)

/-- Isolated peaks exist past every sufficiently large X, uniformly in b. -/
theorem isolated (q J c : ℕ) (hq : 0<q) :
    ∃ D : ℕ, 0<D ∧ ∀ b X : ℕ, D^2≤X →
      ∃ n, X<n ∧ n<X+D*X.sqrt ∧ n ≡ b [MOD q] ∧
        c*(n.sqrt+∑ j ∈ Icc 1 J, (a (n+j)+a (n-j)))<a n := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨M,hM,r,s,h,g⟩ := select_modulus (4*q) J (c*(384+2*J*49152)*(4*q)^3) (by omega)
  let : NeZero M := ⟨hM.ne'⟩
  let w := 4*q*M
  have hw : 0<w := by dsimp [w];positivity
  refine ⟨8*w+J+8,by omega,?_⟩
  intro b X hx
  have l : 8*w+J+8≤X.sqrt := Nat.le_sqrt'.mpr hx
  obtain ⟨lo,hi,k0⟩ := scale hw (t:=X.sqrt) (by omega)
  let B : Band q M := ⟨b,X,_,k0,r,s,lo,hi⟩
  obtain ⟨u,f⟩ := find_peak B (by change 8≤X.sqrt;omega) (by change J≤X.sqrt;omega) h g
  refine ⟨u.val.2,u.property.1,lt_of_lt_of_le u.property.2.1 ?_,u.property.2.2.1,f⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right X.sqrt (show 8*w≤8*w+J+8 by omega)) X

end Peaks
