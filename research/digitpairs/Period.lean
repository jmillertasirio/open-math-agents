import Three

namespace DigitPairs

theorem digit_injective {Q a b : ℕ} (hQ : 0 < Q) (ha : a < Q) (hb : b < Q)
    (hd : ∀ i : ℕ, 10*((10^i*a) % Q)/Q = 10*((10^i*b) % Q)/Q) : a = b := by
  have step (v i : ℕ) : 10^(i+1)*v / Q / 10 = 10^i*v / Q := by
    rw [Nat.div_div_eq_div_mul, mul_comm Q, pow_succ', Nat.mul_assoc,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 10)]
  have he (i : ℕ) : 10^i*a / Q = 10^i*b / Q := by
    induction i with
    | zero => simp [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    | succ i ih =>
      have hm := hd i
      rw [strip, strip, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_succ'] at hm
      have h₁ := step a i
      have h₂ := step b i
      omega
  have hs {u v : ℕ} (hlt : u < v) : 10^Q*u/Q < 10^Q*v/Q := by
    have hv : u+1 ≤ v := hlt
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    have hp : Q < 10^Q := Nat.lt_pow_self (by decide)
    have h1 := Nat.mul_div_le (10^Q*u) Q
    have h2 := Nat.lt_mul_div_succ (10^Q*v) hQ
    have h3 := Nat.mul_le_mul_left (10^Q) hv
    rw [Nat.mul_add,Nat.mul_one] at h2 h3
    omega
  exact le_antisymm (le_of_not_gt fun h => (he Q).symm.not_lt (hs h))
    (le_of_not_gt fun h => (he Q).not_lt (hs h))

theorem Tracks.unique {Q x y x' y' : ℕ} (H : Tracks Q x y)
    (H' : Tracks Q x' y') (hQ : 0 < Q) (hx : x ≡ x' [MOD Q]) :
    y ≡ y' [MOD Q] := by
  apply digit_injective hQ (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ)
  intro i
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← H i, ← H' i]
  exact congrArg (fun n => jump (100*n/Q)) (hx.mul_left (10^i))

/-- Multiplication by ten cannot have a longer period for the pair
than for the input alone. -/
theorem Tracks.inherit {Q x y k : ℕ} (H : Tracks Q x y) (hQ : 0 < Q)
    (hx : 10^k*x ≡ x [MOD Q]) : 10^k*y ≡ y [MOD Q] :=
  (H.rotate k).unique H hQ hx

theorem Tracks.fixed_input {p h b k x y : ℕ} (H : Tracks (h*p) x y) (hp : p.Prime)
    (hpos : 0 < h) (hh : p ∣ h) (h10 : p.Coprime 10) (hb : ¬p ∣ b)
    (hbase : 10^k ≡ 1+h*b [MOD h*p]) : p ∣ x := by
  by_contra hx
  by_cases hp7 : 7 ≤ p
  · exact H.no_large_lift hp hp7 hpos hh hx hb hbase
  have ht : p = 3 := by
    interval_cases p <;> first | rfl | contradiction
  subst p
  exact H.no_three_lift hpos hh hx hb hbase

theorem Tracks.lift {p h k x y : ℕ} (H : Tracks (h*p) x y) (hp : p.Prime)
    (hpos : 0 < h) (hh : p ∣ h) (h10 : p.Coprime 10)
    (hred : ¬(p ∣ x ∧ p ∣ y)) (hl : h ∣ 10^k-1) : h*p ∣ 10^k-1 := by
  obtain ⟨b,hb⟩ := hl
  have base : 10^k = 1+h*b := by
    have : 0 < 10^k := by positivity
    omega
  by_cases hd : p ∣ b
  · rw [hb]
    exact Nat.mul_dvd_mul_left h hd
  have hbase : 10^k ≡ 1+h*b [MOD h*p] := by rw [base]
  have hx := H.fixed_input hp hpos hh h10 hd hbase
  have hfx : 10^k*x ≡ x [MOD h*p] := by
    rw [base, Nat.add_mul, one_mul, Nat.mul_assoc]
    have h0 : h*(b*x) ≡ 0 [MOD h*p] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hx _))
    simpa only [Nat.add_zero] using h0.add_left x
  have hfy := H.inherit (Nat.mul_pos hpos hp.pos) hfx
  rw [base, Nat.add_mul, one_mul, Nat.mul_assoc] at hfy
  have hy : h*(b*y) ≡ h*0 [MOD h*p] := by
    apply Nat.ModEq.add_left_cancel' y
    simpa using hfy
  have hz := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.mul_left_cancel' hpos.ne' hy)
  exact (hred ⟨hx,(hp.dvd_mul.mp hz).resolve_left hd⟩).elim

end DigitPairs
