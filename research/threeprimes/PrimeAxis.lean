import Rotation
import Tune

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {p a l E k : ℕ} {x : Space}

theorem coord_order (hp : p.Prime) (hx : Valid (p*a) x)
    (hl : x l = 0) (hn : a^(l+1) • x (l+1) ≠ 0) (he : 0 < E) :
    addOrderOf (a^(l+E) • x (l+E)) = p^E := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  apply addOrderOf_eq_prime_pow
  · rw [show l+e.succ = l+1+e by omega,pow_add a,mul_smul,smul_comm (p^e) (a^(l+1)),
      ← mul_smul (p^e) (a^e),← mul_pow,hx.shift]
    exact hn
  rw [pow_add a,mul_smul,smul_comm (p^(e+1)) (a^l),← mul_smul (p^(e+1)) (a^(e+1)),← mul_pow,
    hx.shift,hl,smul_zero]

theorem detected (s : Triple) {y : Circle1} (hy : y ≠ 0) (k : ℕ) :
    (s.q*s.r)^k • y ≠ 0 ∨ (s.p*s.r)^k • y ≠ 0 ∨ (s.p*s.q)^k • y ≠ 0 := by
  by_contra! h
  have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.1
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.2.1
  have h3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.2.2
  have hp := ((s.pq.mul_right s.pr).pow_right k).of_dvd_right h1
  have hq := ((s.pq.symm.mul_right s.qr).pow_right k).of_dvd_right h2
  have hd := ((hp.mul_left hq).pow_left k).symm.eq_one_of_dvd h3
  apply hy
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf y ∣ 1 by rw [hd]))

theorem aligned {M N c : ℕ} (hm : 0 < M) (l : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ N+M ∧ M ∣ l+(n+c) := by
  let d := l+(N+c)
  have h := Nat.mod_lt d hm
  refine ⟨N+(M-d%M),by omega,by omega,d/M+1,?_⟩
  have ht := Nat.mod_add_div d M
  rw [mul_add,mul_one]
  unfold d at *
  omega

end ThreePrimes.Sol
