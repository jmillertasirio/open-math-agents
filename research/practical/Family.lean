import Initial

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

def base (k : ℕ) : ℕ := 9^(3^k)
def term (k : ℕ) : ℕ := (base k)^35

lemma base_ge (k : ℕ) : 9 ≤ base k := Nat.le_self_pow (by positivity) _

lemma base_succ (k : ℕ) : base (k+1) = (base k)^3 := by
  unfold base
  rw [pow_succ 3 k,pow_mul]

lemma term_succ (k : ℕ) : term (k+1) = (term k)^3 := by
  unfold term
  rw [base_succ,← pow_mul,← pow_mul]

lemma term_large (k : ℕ) : k+9 ≤ term k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [term_succ]
    have le : (term k)^2 ≤ (term k)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith

lemma term_ready (k : ℕ) : Ready (2*term k) := by
  rw [show term k = 3^(2*3^k*35) by unfold term base; rw [pow_mul,pow_mul]; rfl]
  exact ready_three_pow _

lemma minus_abs {u : ℕ} (hu : 9 ≤ u) :
    ((u : ℤ)^35-1).natAbs = u^35-1 := by
  have g : 1 ≤ u^35 := Nat.one_le_pow _ _ (by omega)
  rw [show (u : ℤ)^35-1 = ((u^35-1 : ℕ) : ℤ) by rw [Nat.cast_sub g]; push_cast; rfl]
  exact Int.natAbs_natCast _

lemma plus_abs (u : ℕ) : ((-(u : ℤ))^35-1).natAbs = u^35+1 := by
  rw [show (-(u : ℤ))^35-1 = -((u^35+1 : ℕ) : ℤ) by push_cast; ring,Int.natAbs_neg]
  exact Int.natAbs_natCast _

lemma sides (k : ℕ) : Ready (term k-1) ∧ Ready (3*(term k+1)) := by
  induction k with
  | zero => exact ⟨start_minus,start_plus⟩
  | succ k ih =>
    obtain ⟨m,p⟩ := ih
    unfold term at m p ⊢
    have hp : 9 ≤ (base k : ℤ).natAbs := by simpa using base_ge k
    have hn : 9 ≤ (-(base k : ℤ)).natAbs := by simpa using base_ge k
    have e : -((base (k+1) : ℕ) : ℤ) = (-(base k : ℤ))^3 := by
      rw [base_succ]
      push_cast
      ring
    constructor
    · rw [← minus_abs (base_ge _),base_succ,Nat.cast_pow]
      simpa only [one_mul] using cube (by decide : 0 < 1) hp (by
        rw [one_mul,minus_abs (base_ge _)]
        exact m)
    rw [← plus_abs,e]
    exact cube (by decide : 0 < 3) hn (by rwa [plus_abs])

end Runs

end PracticalOrbit
