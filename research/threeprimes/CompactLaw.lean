import Recover

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

theorem local_of_killed {R : ℕ} (hr : 0 < R) (law : Killed R) : LocalLaw R := by
  intro C hc
  obtain ⟨D,hD,kill⟩ := law (C*R) (by exact_mod_cast Nat.mul_pos hc hr)
  by_contra h
  have bad (N : ℕ) : ∃ K X m : ℕ, 0 < m ∧ m ≤ K ∧ K < R*m ∧ R^N ∣ m ∧
      (∀ a ≤ N, ∀ b : ℕ, b ∣ R^N → Miss C K X (m/b*R^a)) ∧
      ¬ (∃ Y, Close R K D Y ∧ Y ≡ D*X [MOD m]) := by
    by_contra! hn
    exact h ⟨D,N,hD,hn⟩
  choose K X m hm hl hk hd hu hf using bad
  let z := fun i => phase R (K i) (X i) (m i)
  obtain ⟨x,f,hs,hx⟩ := CompactSpace.tendsto_subseq z
  have safe : Safe R (C*R) x := by
    refine ⟨Valid.limit hx (fun i => line_valid hr _),?_⟩
    intro u hh
    have he := hh.eventually tendsto_const_nhds
      (tendsto_pi_nhds.mp ((u.act_cont.tendsto _).comp hx) 0)
    obtain ⟨b,hb⟩ := u.good
    obtain ⟨i,hi,hk',hb'⟩ := (he.and ((eventually_ge_atTop u.k).and (eventually_ge_atTop b))).exists
    have ha := hb.trans (Nat.pow_dvd_pow R (hb'.trans (hs.id_le i)))
    exact forbid hr hc (hm _) (hl _) (hk _) u (ha.trans (hd _))
      (hu _ _ (hk'.trans (hs.id_le i)) _ ha) hi
  have h0 : Tendsto (fun i => (D • z (f i)) 0) atTop (𝓝 (red 0)) := by
    rw [map_zero]
    have ht := hx.nsmul D
    rw [kill _ safe] at ht
    exact tendsto_pi_nhds.mp ht 0
  have hw : {t : ℝ | 2*(R:ℝ)^2*|t| < 1} ∈ 𝓝 (0:ℝ) := by
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    simp
  obtain ⟨i,t,ht,he⟩ := (h0.eventually (red_open.image_mem_nhds hw)).exists
  exact hf (f i) (recover hr hD (hm _) (hl _) ht he)

end ThreePrimes.Sol
