import Polygonal

namespace ThreePrimes

variable {m p a z n : ℕ}

theorem solve (hm : 0 < m) (ha : m.Coprime a) (b : ℕ) :
    ∃ u : ℕ, a*u ≡ b [MOD m] := by
  refine ⟨a^(m.totient-1)*b,?_⟩
  rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr hm)]
  simpa only [one_mul] using (Nat.ModEq.pow_totient ha.symm).mul_right b

theorem newton {d : ℕ} (h : z^2 ≡ n [MOD m]) (hd : d ∣ m^2) :
    (z^2+n)^2 ≡ (2*z)^2*n [MOD d] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  have hv : (d : ℤ) ∣ ((n : ℤ) - ↑(z^2 : ℕ))^2 :=
    (show (d : ℤ) ∣ (m : ℤ)^2 by exact_mod_cast hd).trans (pow_dvd_pow_of_dvd h 2)
  have he : (↑((2*z)^2*n : ℕ) : ℤ) - ↑((z^2+n)^2 : ℕ) =
      -((n : ℤ) - ↑(z^2 : ℕ))^2 := by push_cast; ring
  rw [he]
  exact dvd_neg.mpr hv

def SplitAt (p n : ℕ) := ¬ p ∣ n ∧ ∃ z : ℕ, z^2 ≡ n [MOD p]

theorem lift (hp : p.Prime) (hp2 : p ≠ 2) (hs : SplitAt p n) (a : ℕ) :
    ∃ z, z^2 ≡ n [MOD p^a] := by
  induction a with
  | zero => exact ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ a ih =>
    by_cases ha : a = 0
    · simpa [ha] using hs.2
    obtain ⟨z,hz⟩ := ih
    have hc : p.Coprime z := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have he := hz.of_dvd (dvd_pow_self p ha)
      exact hs.1 (Nat.modEq_zero_iff_dvd.mp
        (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr (h.trans (dvd_pow_self z (by decide : 2 ≠ 0))))))
    have hu := (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right hc).pow_left (a+1)
    obtain ⟨y,hy⟩ := solve (pow_pos hp.pos _) hu (z^2+n)
    refine ⟨y,Nat.ModEq.cancel_left_of_coprime (hu.pow_right 2).gcd_eq_one ?_⟩
    rw [← mul_pow]
    exact (hy.pow 2).trans (newton hz (by rw [← pow_mul]; exact Nat.pow_dvd_pow p (by omega)))

/-- A square times a unit that is a square modulo p. -/
def SquareAt (p n : ℕ) : Prop := ∃ d u : ℕ, n = d^2*u ∧ SplitAt p u

theorem SplitAt.square (h : SplitAt p n) : SquareAt p n := ⟨1,n,by simp,h⟩

theorem SquareAt.roots (hs : SquareAt p n) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    ∃ z, z^2 ≡ n [MOD p^a] := by
  obtain ⟨d,u,rfl,hu⟩ := hs
  obtain ⟨z,hz⟩ := lift hp hp2 hu a
  exact ⟨d*z,by rw [mul_pow]; exact hz.mul_left _⟩

theorem Curve.local_root (f : Curve) (hp : p.Prime) (hc : p.Coprime (2*f.A))
    (hs : SquareAt p (4*f.A*n+f.B^2)) (a : ℕ) : ∃ u, f.val u ≡ n [MOD p^a] := by
  have hp2 : p ≠ 2 := (Nat.coprime_primes hp Nat.prime_two).mp
    (hc.of_dvd_right (dvd_mul_right _ _))
  obtain ⟨z,hz⟩ := hs.roots hp hp2 a
  obtain ⟨u,hu⟩ := solve (pow_pos hp.pos a) (hc.pow_left a) (z+f.B)
  have hd : (p^a).Coprime (4*f.A) := by
    rw [show 4*f.A = 2*(2*f.A) by ring]
    exact ((hc.of_dvd_right (dvd_mul_right _ _)).mul_right hc).pow_left _
  refine ⟨u,Nat.ModEq.cancel_left_of_coprime hd.gcd_eq_one ?_⟩
  apply Nat.ModEq.add_right_cancel' (2*f.B*(2*f.A*u))
  calc
    _ = (2*f.A*u)^2 := by
      nlinarith only [congrArg (4*f.A*·) (f.identity u)]
    _ ≡ (z+f.B)^2 [MOD p^a] := hu.pow _
    _ = z^2 + (2*f.B*z+f.B^2) := by ring
    _ ≡ 4*f.A*n+f.B^2 + (2*f.B*z+f.B^2) [MOD p^a] := hz.add_right _
    _ = 4*f.A*n + 2*f.B*(z+f.B) := by ring
    _ ≡ _ [MOD p^a] := (hu.symm.mul_left _).add_left _

end ThreePrimes
