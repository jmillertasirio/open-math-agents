import Cycles

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

/-- Least common multiple of the test moduli. -/
def modulus : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (modulus n) (n+1)

lemma modulus_pos (R : ℕ) : 0 < modulus R := by
  induction R with
  | zero => decide
  | succ r ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

lemma mod_dvd {i R : ℕ} (pos : 0 < i) (le : i ≤ R) : i ∣ modulus R := by
  induction R with
  | zero => omega
  | succ r ih =>
    rw [modulus]
    by_cases hi : i ≤ r
    · exact (ih hi).trans (Nat.dvd_lcm_left _ _)
    rw [show i = r+1 by omega]
    exact Nat.dvd_lcm_right _ _

/-- Keep representatives at least M to allow subtraction by one. -/
def idxMod (M : ℕ) : ℕ → ℕ
  | 0 => M + idx 0 % M
  | n+1 =>
    let x := idxMod M n
    M + x*(1+180*(x-1)) % M

lemma idxMod_ge (M n : ℕ) : M ≤ idxMod M n := by
  cases n <;> rw [idxMod] <;> exact Nat.le_add_right _ _

lemma reduce (M t : ℕ) : t ≡ M+t%M [MOD M] := by
  unfold Nat.ModEq
  simp

lemma same_index {M : ℕ} (hm : 0 < M) (n : ℕ) :
    idx n ≡ idxMod M n [MOD M] := by
  induction n with
  | zero => exact reduce M _
  | succ n ih =>
    have := idx_ge n
    have := idxMod_ge M n
    rw [idxMod,idx_step]
    exact (ih.mul (((ih.sub_right (by omega : 1 ≤ idx n)
      (by omega)).mul_left 180).add_left 1)).trans (reduce _ _)

/-- Modular exponentiation with a checked upper bound on the bit length. -/
def modThree (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, e =>
    let y := modThree M fuel (e/2)
    (y*y*3^(e%2))%M

lemma modThree_eq {fuel e : ℕ} (M : ℕ) (ok : e < 2^fuel) :
    3^e ≡ modThree M fuel e [MOD M] := by
  induction fuel generalizing e with
  | zero =>
    rw [pow_zero] at ok
    rw [show e=0 by omega,modThree,pow_zero]
  | succ f ih =>
    rw [pow_succ] at ok
    have h := ih (show e/2 < 2^f by omega)
    have eq : 3^e = 3^(e/2)*3^(e/2)*3^(e%2) := by
      rw [← pow_add,← pow_add]
      congr 1
      omega
    rw [eq,modThree]
    exact ((h.mul h).mul_right _).trans (Nat.mod_mod _ _).symm

def representative (R k fuel : ℕ) :=
  let M := modulus R
  M + modThree M fuel (idxMod M k)

theorem representative_ok {i R k fuel : ℕ} (pos : 0 < i) (le : i ≤ R) (hk : R ≤ k)
    (ok : idxMod (modulus R) k < 2^fuel) (b : ℕ) :
    root (k+R.factorial*b) ≡ representative R k fuel [MOD i] := by
  let M := modulus R
  have large := idx_ge k
  have big := (Nat.le_of_dvd (modulus_pos R) (mod_dvd pos le)).trans (idxMod_ge M k)
  have move (u v : ℕ) (h : 3^u ≡ 3^v [MOD i]) : 3^(u+1) ≡ 3^(v+1) [MOD i] := by
    rw [pow_succ,pow_succ]
    exact h.mul_right 3
  obtain ⟨d,dp,dl,rep⟩ := cycle (f := fun n => 3^n) pos move
  have agree := (same_index (modulus_pos R) k).of_dvd (mod_dvd dp (dl.trans le))
  refine (periodic_root pos le hk b).trans ((rep _ _ (by omega) big agree).trans ?_)
  apply Nat.ModEq.of_dvd (mod_dvd pos le)
  apply (modThree_eq M ok).trans
  unfold representative Nat.ModEq M
  simp

end Branching

end PracticalTree
