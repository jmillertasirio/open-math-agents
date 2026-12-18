import Mathlib

/-! Propagate simultaneous congruences through a band of smooth moduli. -/

namespace ThreePrimes

def Miss (C K X m : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ K → C*K*h ≤ m^2 → ¬ X+h ≡ K [MOD m]

def Close (R K D Y : ℕ) : Prop :=
  2*R^2*Y < 2*R^2*(D*K)+K ∧ 2*R^2*(D*K) < 2*R^2*Y+K

/-- The local assertion proved by the compactness argument in Rigidity.md. -/
def LocalLaw (R : ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ D N : ℕ, 0 < D ∧ ∀ K X m : ℕ,
    0 < m → m ≤ K → K < R*m → R^N ∣ m →
    (∀ a ≤ N, ∀ b : ℕ, b ∣ R^N → Miss C K X (m/b*R^a)) →
    ∃ Y, Close R K D Y ∧ Y ≡ D*X [MOD m]

variable {p q r K H R X D Y Z m n : ℕ}

theorem close_upper (hy : Close R K D Y) (hr : 0 < R) : Y ≤ (D+1)*K := by
  by_contra! h
  have ht := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*R^2 by positivity)
  rw [add_mul D 1,one_mul,mul_add] at ht
  have := Nat.le_mul_of_pos_left K (show 0 < 2*R^2 by positivity)
  exact (hy.1.not_ge (by omega))

theorem close_ordered (hy : Close R K D Y) (hz : Close R K D Z)
    (h : Y ≤ Z) (he : Y ≡ Z [MOD m]) (hm : K < R^2*m) : Y = Z := by
  by_contra hn
  have hle := Nat.le_of_dvd (show 0 < Z-Y by omega) ((Nat.modEq_iff_dvd' h).mp he)
  have ht := Nat.mul_le_mul_left (2*R^2) hle
  rw [mul_assoc 2, Nat.mul_sub_left_distrib] at ht
  have := hy.2
  have := hz.1
  omega

theorem close_unique (hy : Close R K D Y) (hz : Close R K D Z)
    (he : Y ≡ Z [MOD m]) (hm : K < R^2*m) : Y = Z := by
  rcases le_total Y Z with h|h
  · exact close_ordered hy hz h he hm
  exact (close_ordered hz hy h he.symm hm).symm

def topPower (p t : ℕ) := p ^ Nat.log p t

theorem top_fits (hp : 1 < p) (hh : 0 < H) (hk : H ≤ K) :
    H*topPower p (K/H) ≤ K ∧ K < p*(H*topPower p (K/H)) := by
  unfold topPower
  constructor
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hh).mp
      (Nat.pow_log_le_self _ (Nat.div_pos hk hh).ne')
  have h := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_pow_succ_log_self hp (K/H))
  rwa [pow_succ',mul_assoc,mul_comm _ H] at h

def Band (R K H D X : ℕ) : Prop :=
  ∀ t : ℕ, t ∣ R^(K+K) → H*t ≤ K → K < R*(H*t) →
    ∃ Z, Close R K D Z ∧ Z ≡ D*X [MOD H*t]

theorem adjacent {a b : ℕ} (hy : Close R K D Y) (hz : Close R K D Z)
    (hq : q ≤ R) (hu : Y ≡ X [MOD H*p^a]) (hv : Z ≡ X [MOD H*q*p^b])
    (hm : K < R*(H*p^a)) (hn : K < R*(H*q*p^b)) : Y = Z := by
  rcases le_total a b with h|h
  · have hd : H*p^a ∣ H*q*p^b :=
      Nat.mul_dvd_mul (dvd_mul_right _ _) (Nat.pow_dvd_pow p h)
    exact close_unique hy hz (hu.trans (hv.of_dvd hd).symm)
      (hm.trans_le (Nat.mul_le_mul_right _ (by nlinarith : R ≤ R^2)))
  have hd := Nat.mul_dvd_mul_left H (Nat.pow_dvd_pow p h)
  rw [mul_right_comm H q] at hv hn
  apply close_unique hy hz ((hu.of_dvd hd).trans (hv.of_dvd (dvd_mul_right _ _)).symm)
  rw [sq,mul_assoc R R]
  rw [mul_comm _ q] at hn
  exact hn.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))

theorem row (hp : 1 < p) (hq : 1 < q) (hh : 0 < H)
    (hpr : p ∣ R) (hqr : q ∣ R) (hr : 0 < R)
    (hs : Band R K H D X) (hy : Close R K D Y)
    (he : Y ≡ D*X [MOD H*topPower p (K/H)]) :
    ∀ i : ℕ, H*q^i ≤ K →
      Y ≡ D*X [MOD H*q^i*topPower p (K/(H*q^i))] := by
  intro i
  induction i with
  | zero => simpa using fun _ => he
  | succ i ih =>
    intro h
    have hle : H*q^i ≤ H*q^(i+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hm := top_fits hp (show 0 < H*q^i by positivity) (hle.trans h)
    have hn := top_fits hp (show 0 < H*q^(i+1) by positivity) h
    have hb : i+1 ≤ K := by
      have ha := Nat.lt_pow_self (n := i+1) hq
      exact ha.le.trans ((Nat.le_mul_of_pos_left _ hh).trans h)
    have ha : Nat.log p (K/(H*q^(i+1))) ≤ K := (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)
    have hl := Nat.le_of_dvd hr hpr
    have hd : q^(i+1)*topPower p (K/(H*q^(i+1))) ∣ R^(K+K) := by
      rw [pow_add R]
      exact Nat.mul_dvd_mul ((pow_dvd_pow_of_dvd hqr _).trans (Nat.pow_dvd_pow R hb))
        ((pow_dvd_pow_of_dvd hpr _).trans (Nat.pow_dvd_pow R ha))
    have hl' := hn.2.trans_le (Nat.mul_le_mul_right _ hl)
    obtain ⟨Z,hz,he'⟩ := hs _ hd (by rw [← mul_assoc]; exact hn.1)
      (by rw [← mul_assoc H]; exact hl')
    rw [← mul_assoc] at he'
    suffices Y = Z by rwa [this]
    have heq : H*q^(i+1) = H*q^i*q := by rw [pow_succ,mul_assoc]
    rw [heq] at he' hl'
    exact adjacent hy hz (Nat.le_of_dvd hr hqr) (ih (hle.trans h)) he'
      (hm.2.trans_le (Nat.mul_le_mul_right _ hl)) hl'

end ThreePrimes
