import Exponents

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

/-- A deterministic map on residues enters a cycle in at most i steps. -/
lemma cycle {f : ℕ → ℕ} {i : ℕ} (pos : 0 < i)
    (move : ∀ u v, f u ≡ f v [MOD i] → f (u+1) ≡ f (v+1) [MOD i]) :
    ∃ d, 0 < d ∧ d ≤ i ∧ ∀ u v, i ≤ u → i ≤ v → u ≡ v [MOD d] →
      f u ≡ f v [MOD i] := by
  let g := fun n => f n % i
  have map : Set.MapsTo g ↑(Finset.range (i+1)) ↑(Finset.range i) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have card : (Finset.range i).card < (Finset.range (i+1)).card := by simp
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  have pair : ∃ x y, x < y ∧ y ≤ i ∧ f y ≡ f x [MOD i] := by
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,by omega,eq.symm⟩
    exact ⟨b,a,h,by omega,eq⟩
  obtain ⟨x,y,lt,le,h⟩ := pair
  have repeatAt (k : ℕ) : f (y+k) ≡ f (x+k) [MOD i] := by
    induction k with
    | zero => exact h
    | succ k ih =>
      simpa only [← Nat.add_assoc] using move _ _ ih
  have later (s : ℕ) (ge : i ≤ s) : f (s+(y-x)) ≡ f s [MOD i] := by
    simpa only [show y+(s-x)=s+(y-x) by omega,show x+(s-x)=s by omega] using repeatAt (s-x)
  have right (u v : ℕ) (gu : i ≤ u) (uv : u ≤ v) (e : u ≡ v [MOD y-x]) :
      f u ≡ f v [MOD i] := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' uv).mp e
    rw [show v = u+(y-x)*k by omega]
    clear hk
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (later _ (by omega)).symm
  refine ⟨y-x,by omega,by omega,?_⟩
  intro u v gu gv e
  rcases le_total u v with l|l
  · exact right _ _ gu l e
  exact (right _ _ gv l e.symm).symm

lemma idx_move {i u v : ℕ} (h : idx u ≡ idx v [MOD i]) :
    idx (u+1) ≡ idx (v+1) [MOD i] := by
  have := idx_ge u
  have := idx_ge v
  rw [idx_step,idx_step]
  exact h.mul (((h.sub_right (by omega : 1 ≤ idx u) (by omega)).mul_left 180).add_left 1)

lemma by_period {i R k : ℕ} (pos : 0 < i) (le : i ≤ R) (hk : R ≤ k) (b : ℕ) :
    idx (k+R.factorial*b) ≡ idx k [MOD i] := by
  obtain ⟨d,dp,dl,rep⟩ := cycle (f := idx) pos (fun _ _ => idx_move)
  have dv : d ∣ R.factorial*b :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial dp (dl.trans le)) _
  refine rep _ _ (by omega) (by omega) ?_
  exact ((Nat.modEq_iff_dvd' (Nat.le_add_right k _)).mpr (by simpa using dv)).symm

/-- Apply the cycle lemma twice, first to multiplication by 3, then to
the index recurrence modulo the resulting period. -/
lemma periodic_root {i R k : ℕ} (pos : 0 < i) (le : i ≤ R) (hk : R ≤ k) (b : ℕ) :
    root (k+R.factorial*b) ≡ root k [MOD i] := by
  have move (u v : ℕ) (h : 3^u ≡ 3^v [MOD i]) : 3^(u+1) ≡ 3^(v+1) [MOD i] := by
    rw [pow_succ,pow_succ]
    exact h.mul_right 3
  obtain ⟨d,dp,dl,rep⟩ := cycle (f := fun n => 3^n) pos move
  have := idx_ge (k+R.factorial*b)
  have := idx_ge k
  exact rep _ _ (by omega) (by omega) (by_period dp (dl.trans le) hk b)

end Branching

end PracticalTree
