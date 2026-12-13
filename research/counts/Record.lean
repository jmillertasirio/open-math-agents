import Shell

/-!
# First crossings are subquadratic

The first crossing of k is the least positive n in the specified
progression for which the representation count is at least k.
This is defined for every k. Exact first occurrences can be later.
-/

namespace Peaks

open Filter OeisA160324

theorem early (q d : ℕ) (hq : 0<q) : ∃ K, ∀ k≥K, ∀ b,
    ∃ n, 0<n ∧ d*n<k^2 ∧ n ≡ b [MOD q] ∧ k<a n := by
  let w := 2*d+2
  have hw : 0<w := by dsimp [w];omega
  obtain ⟨D,hD,h⟩ := short_intervals q (w*2) hq
  refine ⟨D*w,?_⟩
  intro k large b
  let t := k/w
  have l : D≤t := (Nat.le_div_iff_mul_le hw).mpr large
  have t0 : 0<t := hD.trans_le l
  obtain ⟨n,low,hi,g,c⟩ := h b (t^2) (Nat.pow_le_pow_left l 2)
  rw [show (t^2).sqrt=t from (Nat.eq_sqrt'.mpr ⟨le_rfl,by nlinarith⟩).symm] at hi
  have n0 : n<2*t^2 := by nlinarith [Nat.mul_le_mul_right t l]
  have f : t≤n.sqrt := Nat.le_sqrt.mpr (by rw [←pow_two]; exact low.le)
  refine ⟨n,by omega,?_,g,?_⟩
  · have bound : w*t≤k := Nat.mul_div_le k w
    calc
      d*n ≤ 2*d*t^2 := by nlinarith [Nat.mul_le_mul_left d n0.le]
      _ < w^2*t^2 := Nat.mul_lt_mul_of_pos_right (by dsimp [w];nlinarith) (by positivity)
      _ ≤ k^2 := by rw [←mul_pow];exact Nat.pow_le_pow_left bound _
  have e : k<t*w+w := Nat.lt_div_mul_add hw
  have f' : t+1≤2*n.sqrt := by omega
  have s := Nat.mul_le_mul_left w f'
  rw [mul_add,mul_one,mul_comm w t,← mul_assoc] at s
  omega

theorem exists_crossing (q b k : ℕ) (hq : 0<q) :
    ∃ n, 0<n ∧ n ≡ b [MOD q] ∧ k≤a n := by
  obtain ⟨K,g⟩ := early q 1 hq
  obtain ⟨n,v,_,r,e⟩ := g (k+K) (by omega) b
  exact ⟨n,v,r,by omega⟩

noncomputable def first (q b k : ℕ) (hq : 0<q) : ℕ :=
  Nat.find (exists_crossing q b k hq)

theorem first_spec (q b k : ℕ) (hq : 0<q) :
    0<first q b k hq ∧ first q b k hq ≡ b [MOD q] ∧ k≤a (first q b k hq) :=
  Nat.find_spec (exists_crossing q b k hq)

theorem before {q b k n : ℕ} {hq : 0<q} (h : 0<n)
    (z : n ≡ b [MOD q]) (f : n<first q b k hq) : a n<k := by
  by_contra! bad
  exact Nat.find_min (exists_crossing q b k hq) f ⟨h,z,bad⟩

theorem uniform (q d : ℕ) (hq : 0<q) : ∀ᶠ k in atTop, ∀ b, d*first q b k hq<k^2 := by
  obtain ⟨K,g⟩ := early q d hq
  refine eventually_atTop.2 ⟨K,?_⟩
  intro k hk b
  obtain ⟨n,v,z,r,e⟩ := g k hk b
  have l : first q b k hq≤n := Nat.find_min' (exists_crossing q b k hq) ⟨v,r,e.le⟩
  exact (Nat.mul_le_mul_left d l).trans_lt z

/-- The residues may even be chosen separately for each target. -/
theorem limit (q : ℕ) (b : ℕ → ℕ) (hq : 0<q) :
    Tendsto (fun k : ℕ => (first q (b k) k hq : ℝ)/(k:ℝ)^2) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 0<(d:ℝ) := lt_trans (by positivity) hd
  filter_upwards [uniform q d hq,eventually_ge_atTop 1] with k hk k0
  have h : (d:ℝ)*(first q (b k) k hq : ℝ)<(k:ℝ)^2 := by exact_mod_cast hk (b k)
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((div_lt_iff₀ hd').mpr (by
    have := (div_lt_iff₀ hε).mp hd
    simpa only [mul_comm] using this : (1:ℝ)<ε*d))
  rw [div_lt_div_iff₀ (by positivity) hd',one_mul,mul_comm]
  exact h

end Peaks
