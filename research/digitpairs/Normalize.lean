import Factors

namespace DigitPairs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 36000000 in
theorem inverse_table :
    (List.range 487).all (fun a => decide (a = 0) ||
      (List.range 486).any (fun i => decide (10^i*a%487 = 1))) = true := by
  decide +kernel

theorem inverse_power {x : ℕ} (hx : ¬487 ∣ x) : ∃ k : ℕ, 10^k*x ≡ 1 [MOD 487] := by
  have h := List.all_eq_true.mp inverse_table (x%487)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ht : x%487 ≠ 0 := fun hh => hx (Nat.dvd_of_mod_eq_zero hh)
  simp only [ht,decide_false,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,hi⟩ := h
  rw [Nat.mul_mod_mod] at hi
  exact ⟨i,hi⟩

theorem normalize {x : ℕ} (hx : ¬487^2 ∣ x) :
    ∃ k : ℕ, 10^k*x ≡ 1 [MOD 487] ∨ 10^k*x ≡ 487 [MOD 487^2] := by
  by_cases h : 487 ∣ x
  · obtain ⟨z,rfl⟩ := h
    have ht : ¬ 487 ∣ z := fun hd => hx (by rw [sq]; exact Nat.mul_dvd_mul_left _ hd)
    obtain ⟨k,hk⟩ := inverse_power ht
    refine ⟨k,Or.inr ?_⟩
    rw [Nat.mul_left_comm,sq]
    simpa only [mul_one] using hk.mul_left' 487
  · obtain ⟨k,hk⟩ := inverse_power h
    exact ⟨k,Or.inl hk⟩

theorem Pair.scaled {Q x y : ℕ} (H : Pair Q x y)
    (hs : 487^2 ∣ Q) (hd : Q ∣ 172896201) :
    ∃ X Y, Tracks 172896201 X Y ∧ ¬487^2 ∣ X := by
  have h : 487 ∣ Q := (by decide : 487 ∣ 487^2).trans hs
  obtain ⟨g,hg⟩ := hd
  rw [mul_comm] at hg
  have hp : Nat.Prime 487 := by norm_num
  have hgpos : 0 < g := Nat.pos_of_mul_pos_right (show 0 < g*Q by omega)
  have hr : ¬487 ∣ g := by
    intro hh
    have hd' := Nat.mul_dvd_mul hh hs
    rw [←hg] at hd'
    exact (by decide : ¬ 487*487^2 ∣ 172896201) hd'
  have ht : Tracks 172896201 (g*x) (g*y) := by
    rw [hg,Tracks.scale_iff hgpos]
    exact H.tracks
  refine ⟨g*x,g*y,ht,?_⟩
  intro hx
  have hf : 10^81*(g*x) ≡ g*x [MOD 172896201] := by
    symm
    rw [Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left _ (by positivity)), ←Nat.sub_one_mul]
    exact Nat.mul_dvd_mul (by decide +kernel : 729 ∣ 10^81-1) hx
  have hy := (ht.inherit (by decide) hf).symm.of_dvd (by decide : 487 ∣ 172896201)
  rw [Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left _ (by positivity)), ←Nat.sub_one_mul] at hy
  have h1 := (hp.dvd_mul.mp (dvd_trans (by decide : 487 ∣ 487^2) hx)).resolve_left hr
  have h2 := (hp.dvd_mul.mp hy).resolve_left (by decide +kernel)
  exact H.reduced 487 hp h ⟨h1,(hp.dvd_mul.mp h2).resolve_left hr⟩

theorem scaled {w Q x y : ℕ} (H : Witness w Q x y)
    (h : 487 ∣ Q) (hd : Q ∣ 172896201) :
    ∃ X Y, Tracks 172896201 X Y ∧ ¬487^2 ∣ X :=
  H.scaled (sq_dvd (by norm_num) h H.square) hd

end DigitPairs
