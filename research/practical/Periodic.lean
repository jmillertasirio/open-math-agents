import TwoSteps

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

def common : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (common n) (n+1)

def orbitMod (m : ℕ) : ℕ → ℕ
  | 0 => 9^35 % m
  | n+1 => (orbitMod m n)^3 % m

def stateMod (R k : ℕ) : ℕ :=
  let m := common R
  let t := orbitMod m k
  m + (t*(17*t+5)) % m

lemma common_pos (R : ℕ) : 0 < common R := by
  induction R with
  | zero => decide
  | succ r ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

lemma common_dvd {i R : ℕ} (pos : 0 < i) (le : i ≤ R) : i ∣ common R := by
  induction R with
  | zero => omega
  | succ r ih =>
    rw [common]
    by_cases hi : i ≤ r
    · exact (ih hi).trans (Nat.dvd_lcm_left _ _)
    rw [show i = r+1 by omega]
    exact Nat.dvd_lcm_right _ _

lemma stateMod_ge {R : ℕ} (hr : 0 < R) (k : ℕ) : R ≤ stateMod R k :=
  (Nat.le_of_dvd (common_pos R) (common_dvd hr le_rfl)).trans (Nat.le_add_right _ _)

lemma term_shift {i u v : ℕ} (h : term u ≡ term v [MOD i]) (b : ℕ) :
    term (u+b) ≡ term (v+b) [MOD i] := by
  induction b with
  | zero => exact h
  | succ b ih => simpa only [← Nat.add_assoc,term_succ] using ih.pow 3

/-- Cubing is a deterministic map on i residues. After i steps we are
on a cycle, whose length is positive and at most i. -/
lemma tail_period (i : ℕ) (pos : 0 < i) :
    ∃ d : ℕ, 0 < d ∧ d ≤ i ∧ ∀ r : ℕ, i ≤ r → term (r+d) ≡ term r [MOD i] := by
  let f : ℕ → ℕ := fun r => term r % i
  have map : Set.MapsTo f ↑(Finset.range (i+1)) ↑(Finset.range i) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have card : (Finset.range i).card < (Finset.range (i+1)).card := by simp
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  have step : ∃ u v, u < v ∧ v ≤ i ∧ term v ≡ term u [MOD i] := by
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,by omega,eq.symm⟩
    exact ⟨b,a,h,by omega,eq⟩
  obtain ⟨u,v,lt,le,h⟩ := step
  refine ⟨v-u,by omega,by omega,fun r hr => ?_⟩
  simpa only [show v+(r-u) = r+(v-u) by omega,show u+(r-u) = r by omega] using
    term_shift h (r-u)

lemma repeat_term {i R k : ℕ} (pos : 0 < i) (le : i ≤ R) (hk : R ≤ k) (b : ℕ) :
    term (k+R.factorial*b) ≡ term k [MOD i] := by
  obtain ⟨d,dp,dl,step⟩ := tail_period i pos
  obtain ⟨s,eq⟩ : d ∣ R.factorial*b :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial dp (dl.trans le)) _
  rw [eq]
  clear eq
  induction s with
  | zero => simp [Nat.ModEq]
  | succ s ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (step _ (by omega)).trans ih

lemma orbitMod_eq (m k : ℕ) : term k ≡ orbitMod m k [MOD m] := by
  induction k with
  | zero => exact (Nat.mod_mod _ _).symm
  | succ k ih =>
    rw [term_succ,orbitMod]
    exact (ih.pow 3).trans (Nat.mod_mod _ _).symm

theorem repeated_state {i R k : ℕ} (pos : 0 < i) (le : i ≤ R) (hk : R ≤ k) (b : ℕ) :
    center (term (k+R.factorial*b))+12 ≡ stateMod R k [MOD i] := by
  have h := (repeat_term pos le hk b).trans
    ((orbitMod_eq (common R) k).of_dvd (common_dvd pos le))
  rw [center_add (by have := term_large (k+R.factorial*b); omega)]
  apply (h.mul ((h.mul_left 17).add_right 5)).trans
  apply Nat.ModEq.of_dvd (common_dvd pos le)
  unfold stateMod Nat.ModEq
  simp

end Runs

end PracticalOrbit
