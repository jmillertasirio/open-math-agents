import QuadraticFamily

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

/-- Use the exponent family from the project's proof of A287683. -/
def idx (n : ℕ) := Rec67.Iv * (Rec67.seq n).1

def root (n : ℕ) := 3^(idx n)

lemma idx_ge (n : ℕ) : 1000+n ≤ idx n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have gt : idx n < idx (n+1) :=
      Nat.mul_lt_mul_of_pos_left (Rec67.grow n) (by decide)
    omega

lemma big_root (n : ℕ) : 1000+n < root n :=
  (idx_ge n).trans_lt (Nat.lt_pow_self (by decide : 1 < 3))

lemma idx_step (n : ℕ) : idx (n+1) = idx n*(1+180*(idx n-1)) := by
  have e := (Rec67.inv_seq n).eq
  have h : idx n-1 = Rec67.Ov * (Rec67.seq n).2 := by unfold idx; omega
  rw [h]
  unfold idx
  rw [Rec67.seq_succ]
  simp only [Rec67.step,mul_assoc]

/-- Extract three members of the quintuple and its center directly
from the readiness lemmas in the quintuple proof. -/
lemma seeds (n : ℕ) :
    IsPractical (2*(root n-3)) ∧ IsPractical (2*(root n-1)) ∧
    IsPractical (2*root n) ∧ IsPractical (2*(root n+1)) := by
  have inv := Rec67.inv_seq n
  have a := Adm4.adm_ready (by decide : 0 < Rec67.Iv) (by decide) (by decide)
    Core5Ready.ready_I _ inv.adI
  have b := Adm4.adm_ready (by decide : 0 < Rec67.Ov) (by decide) (by decide)
    Core5Ready.ready_O _ inv.adO
  have e : idx n = Rec67.Ov * (Rec67.seq n).2 + 1 := inv.eq
  refine ⟨?_,a.1,FinalA287683.practical_two_three_pow _,a.2.1⟩
  unfold root
  rw [e,pow_succ]
  have v := Nat.one_le_pow (Rec67.Ov * (Rec67.seq n).2) 3 (by decide)
  rw [show 2*(3^(Rec67.Ov * (Rec67.seq n).2)*3-3) =
    6*(3^(Rec67.Ov * (Rec67.seq n).2)-1) by omega]
  exact b.1

theorem four {n : ℕ} (res : Residues (root n)) :
    IsPractical (target (root n)-26) ∧ IsPractical (target (root n)-14) ∧
    IsPractical (target (root n)-2) ∧ IsPractical (target (root n)) := by
  obtain ⟨a,b,c,d⟩ := seeds n
  have big : 30 ≤ root n := by have := big_root n; omega
  exact ⟨at_twenty_six big res a,at_fourteen big res d,at_two big res c,at_zero big res b⟩

end Branching

end PracticalTree
