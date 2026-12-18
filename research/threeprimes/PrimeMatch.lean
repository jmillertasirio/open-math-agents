import MatchScale

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R L : ℕ} {ε : ℝ}

theorem prime_match (s : Triple) (hl : 0 < L) (hc : s.base.Coprime L) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ x : Space, Valid s.base x → x l = 0 →
      (s.q*s.r)^(l+1) • x (l+1) ≠ 0 → ∀ z : Circle1, Match s.base L ε x z := by
  have hp := s.hp.pos
  have hq := s.hq.pos
  have hpr : 1 < (s.p:ℝ) := by exact_mod_cast s.hp.one_lt
  obtain ⟨A,c,hA,hc2,hAL,hg⟩ := grid_power s.hp s.hq.one_lt hl (hc.of_dvd_left s.dq) s.pq.symm
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/ε) hpr
  let M := L.totient
  have hm : 0 < M := Nat.totient_pos.mpr hl
  let H := N+M+c
  let U := (s.q^A)^(s.p^(N+M))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (tuned_size s hl hc he U H)
  filter_upwards [eventually_ge_atTop J] with l hl' x hx h0 h1 z
  obtain ⟨n,hn,hb,hd⟩ := aligned (N := N) (c := c) hm l
  let k := l+(n+c)
  have hv : Valid (s.p*(s.q*s.r)) x := by simpa [Triple.base,mul_assoc] using hx
  have ho := coord_order (E := n+c) s.hp hv h0 h1 (by omega)
  obtain ⟨i,t,hi,ht,hz⟩ := rotate hp hg ho z
  let B := (s.q^A)^i
  have hB : B ≤ U := Nat.pow_le_pow_right (by positivity)
    (hi.le.trans (Nat.pow_le_pow_right hp hb))
  have hB' : 0 < B := by unfold B; positivity
  obtain ⟨m,hs,hm',ha,ha'⟩ := hJ k (hl'.trans (Nat.le_add_right _ _)) B hB' hB
  have hpk : s.p^k ≡ 1 [MOD L] := by
    obtain ⟨w,hw⟩ := hd
    unfold k
    rw [hw,pow_mul]
    simpa [M] using (Nat.ModEq.pow_totient (hc.of_dvd_left s.dp)).pow w
  have hs' : ∃ j : ℕ, B ∣ s.base^j :=
    ⟨A*i,by rw [pow_mul]; exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd s.dq _) _⟩
  have hfix : m • ((s.q*s.r)^k • x k) = (s.q*s.r)^k • x k := by
    conv_rhs => rw [← one_smul ℕ ((s.q*s.r)^k • x k)]
    rw [nsmul_eq_nsmul_iff_modEq,ho]
    exact hm'.of_dvd ((Nat.pow_dvd_pow s.p (by unfold H; omega : n+c ≤ H)).trans (dvd_mul_left _ _))
  have ht' : |t| < ε := by
    apply ht.trans
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ he).mp
      (hN.trans_le (pow_le_pow_right₀ hpr.le hn))
  exact assemble s hB' hs' hs hpk (by simpa [B] using hAL.pow i)
    (hm'.of_dvd (dvd_mul_right _ _)) hfix ha ha' ht' hz

theorem all_primes (s : Triple) (hl : 0 < L) (hc : s.base.Coprime L) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ x : Space, Valid s.base x → x l = 0 → x (l+1) ≠ 0 →
      ∀ z : Circle1, Match s.base L ε x z := by
  let b : Triple := ⟨s.q,s.p,s.r,s.hq,s.hp,s.hr,s.pq.symm,s.qr,s.pr⟩
  let c : Triple := ⟨s.r,s.p,s.q,s.hr,s.hp,s.hq,s.pr.symm,s.qr.symm,s.pq⟩
  have hb : b.base = s.base := by unfold Triple.base b; dsimp; ring
  have hd : c.base = s.base := by unfold Triple.base c; dsimp; ring
  have h2 := prime_match b hl (hb.symm ▸ hc) he
  have h3 := prime_match c hl (hd.symm ▸ hc) he
  rw [hb] at h2
  rw [hd] at h3
  filter_upwards [prime_match s hl hc he,h2,h3] with l h h' h'' x hv hx hy z
  rcases detected s hy (l+1) with a|a|a
  · exact h x hv hx a z
  · exact h' x hv hx a z
  exact h'' x hv hx a z

end ThreePrimes.Sol
