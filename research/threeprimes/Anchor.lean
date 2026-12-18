import Linkage

namespace ThreePrimes

structure Triple where
  p : ℕ
  q : ℕ
  r : ℕ
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  pq : p.Coprime q
  pr : p.Coprime r
  qr : q.Coprime r

namespace Triple

variable (s : Triple)

def base := s.p*s.q*s.r

theorem pos : 0 < s.base := Nat.mul_pos (Nat.mul_pos s.hp.pos s.hq.pos) s.hr.pos

theorem dp : s.p ∣ s.base := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
theorem dq : s.q ∣ s.base := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
theorem dr : s.r ∣ s.base := dvd_mul_left _ _

theorem big : 1 < s.base := s.hp.one_lt.trans_le (Nat.le_of_dvd s.pos s.dp)

def combined (t : ℕ) := topPower s.p t * topPower s.q t * topPower s.r t

theorem combined_dvd (H K : ℕ) : s.combined (K/H) ∣ s.base^K := by
  have step (u : ℕ) : topPower u (K/H) ∣ u^K :=
    Nat.pow_dvd_pow u ((Nat.log_le_self _ _).trans (Nat.div_le_self _ _))
  rw [base,mul_pow,mul_pow]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (step _) (step _)) (step _)

theorem combined_large {H K B : ℕ} (hh : 0 < H) (hk : H ≤ K)
    (hl : B*(s.base*H)^3 < K) : B*K^2 < s.combined (K/H) := by
  have h (t : ℕ) (ht : 1 < t) (hd : t ∣ s.base) :
      K < (s.base*H)*topPower t (K/H) := by
    rw [mul_assoc]
    exact (top_fits ht hh hk).2.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd s.pos hd))
  have hK := hh.trans_le hk
  have hp := h _ s.hp.one_lt s.dp
  have hq := h _ s.hq.one_lt s.dq
  have hr := h _ s.hr.one_lt s.dr
  have ha := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp hq) hr
  apply Nat.lt_of_mul_lt_mul_left (a := (s.base*H)^3)
  calc
    _ = B*(s.base*H)^3 * K^2 := by ring
    _ < K*K*K := by simpa only [sq,mul_assoc] using Nat.mul_lt_mul_of_pos_right hl
                        (show 0 < K^2 by positivity)
    _ < _ := ha
    _ = _ := by unfold combined; ring

theorem shared {H K D X : ℕ} (hh : 0 < H) (hk : H ≤ K)
    (hb : Band s.base K H D X) :
    ∃ Y, Y ≤ (D+1)*K ∧ Y ≡ D*X [MOD s.combined (K/H)] := by
  have hd : topPower s.p (K/H) ∣ s.base^(K+K) :=
    (pow_dvd_pow_of_dvd s.dp _).trans (Nat.pow_dvd_pow _ ((Nat.log_le_self _ _).trans
      (((Nat.div_le_self K H).trans (Nat.le_add_right K K)))))
  have hf := top_fits s.hp.one_lt hh hk
  obtain ⟨Y,hy,he⟩ := hb _ hd hf.1
    (hf.2.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd s.pos s.dp)))
  have step {t : ℕ} (ht : t.Prime) (hd : t ∣ s.base) :
      Y ≡ D*X [MOD topPower t (K/H)] := by
    have ht' := row s.hp.one_lt ht.one_lt hh s.dp hd s.pos hb hy he _
      (top_fits ht.one_lt hh hk).1
    exact ht'.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨Y,close_upper hy s.pos,?_⟩
  have hpq : Nat.Coprime (topPower s.p (K/H)) (topPower s.q (K/H)) := s.pq.pow _ _
  have hr : Nat.Coprime (topPower s.p (K/H)*topPower s.q (K/H)) (topPower s.r (K/H)) :=
    (s.pr.pow _ _).mul_left (s.qr.pow _ _)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hr).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp
      ⟨he.of_dvd (dvd_mul_left _ _),step s.hq s.dq⟩,step s.hr s.dr⟩

end Triple
end ThreePrimes
