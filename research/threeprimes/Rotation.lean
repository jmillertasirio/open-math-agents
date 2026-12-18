import CircleGrid

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {p q L Q c : ℕ}

def GridPower (p Q c : ℕ) := Q ≡ 1 [MOD p^c] ∧
  ∀ n : ℕ, orderOf (Q : ZMod (p^(n+c))) = p^n

theorem grid_power (hp : p.Prime) (hq : 1 < q) (hl : 0 < L)
    (hc : q.Coprime L) (hqp : q.Coprime p) :
    ∃ A c : ℕ, 0 < A ∧ 2 ≤ c ∧ q^A ≡ 1 [MOD L] ∧ GridPower p (q^A) c := by
  let A := (L*p^2).totient
  have ha : 0 < A := Nat.totient_pos.mpr (Nat.mul_pos hl (pow_pos hp.pos _))
  have hm : q^A ≡ 1 [MOD L*p^2] := Nat.ModEq.pow_totient (hc.mul_right (hqp.pow_right _))
  have ht : 1 < q^A := one_lt_pow₀ hq ha.ne'
  obtain ⟨m,a,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.sub_ne_zero_of_lt ht) p hp.ne_one
  have hd : p^2 ∣ q^A-1 := (Nat.modEq_iff_dvd' ht.le).mp
    (hm.symm.of_dvd (dvd_mul_left _ L))
  have h2 : 2 ≤ m := by
    by_contra! h
    rw [he] at hd
    have hd' := (Nat.pow_dvd_pow p (show m+1 ≤ 2 by omega)).trans hd
    rw [pow_succ] at hd'
    exact hn (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd')
  refine ⟨A,m,ha,h2,hm.of_dvd (dvd_mul_right _ _),?_,?_⟩
  · exact ((Nat.modEq_iff_dvd' ht.le).mpr ⟨a,he⟩).symm
  intro n
  have hpm : m+2 ≤ p*m := by nlinarith [hp.two_le]
  have hw := ZMod.orderOf_one_add_mul_prime_pow hp m (by omega) hpm (a:ℤ)
    (by exact_mod_cast hn) n
  have hw' : q^A = 1+p^m*a := by omega
  rw [hw']
  push_cast
  push_cast at hw
  exact hw

theorem rotate (hp : 0 < p) (hg : GridPower p Q c) {n : ℕ} {x : Circle1}
    (hx : addOrderOf x = p^(n+c)) (z : Circle1) :
    ∃ (i : ℕ) (t : ℝ), i < p^n ∧ |t| < 1/((p:ℝ)^n) ∧ z = Q^i • x + red t := by
  obtain ⟨w,t,hw,ht,he⟩ := grid_near (pow_pos hp n) (z-x)
  obtain ⟨i,hi,hh⟩ := full_grid hp hx (hg.2 n) hg.1 hw
  refine ⟨i,t,hi,by simpa using ht,?_⟩
  rw [← hh] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

end ThreePrimes.Sol
