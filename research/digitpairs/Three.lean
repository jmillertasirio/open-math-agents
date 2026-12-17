import Track

namespace DigitPairs

theorem three_table : (List.range 100).all (fun u =>
    (decide (u%10%3 = 0)) || (List.range 3).any (fun i => bad 3 u i 1)) = true := by
  decide +kernel

theorem end_digit {h x A B : ℕ} (hh : 0 < h)
    (hgrid : ∀ j : ℕ, jump (100*((x%h + h*j) % (h*3))/(h*3)) =
      10*((A+B*j) % (h*3))/(h*3)) : 100*x/h%10%3 = 0 := by
  have hu : 100*(x%h)/h < 100 := (Nat.div_lt_iff_lt_mul hh).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x hh) (by decide))
  have he (j : ℕ) : slot 3 (100*(x%h)/h) j = 10*(A+B*j)/(h*3)%10 := by
    rw [← read_slot hh, hgrid, strip]
  have hc := List.all_eq_true.mp three_table _ (List.mem_range.mpr hu)
  rw [Bool.or_eq_true] at hc
  rcases hc with ht|hs
  · have hv := of_decide_eq_true ht
    rw [strip, Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)] at hv
    exact hv
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hs
    simp only [bad, second, he, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact (second_mod (second_floor (by positivity : 0 < h*3)
      (show 10*(A+B*i)+10*(A+B*(i+1+1))=2*(10*(A+B*(i+1))) by ring)) hi).elim

theorem Tracks.no_three_lift {h b k x y : ℕ} (H : Tracks (h*3) x y)
    (hpos : 0 < h) (hh : 3 ∣ h) (hx : ¬3 ∣ x) (hb : ¬3 ∣ b)
    (hbase : 10^k ≡ 1+h*b [MOD h*3]) : False := by
  have hp : Nat.Prime 3 := by decide
  have hd (t : ℕ) : 100*(10^t*x)/h%10%3 = 0 := by
    have ht : ¬ 3 ∣ 10^t*x :=
      fun h => (hp.dvd_mul.mp h).elim (fun hc =>
        (by decide : ¬ 3 ∣ 10) (hp.dvd_of_dvd_pow hc)) hx
    obtain ⟨A,B,hG⟩ := (H.rotate t).grid hp hh ht hb hbase
    exact end_digit hpos hG
  have hl (t : ℕ) : 10*(10^t*x)/h%3 = 10*x/h%3 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have he : 100*(10^t*x)/h/10 = 10*(10^t*x)/h := by
        rw [Nat.div_div_eq_div_mul, mul_comm h, show 100*(10^t*x) = 10*(10*(10^t*x)) by ring,
          Nat.mul_div_mul_left _ _ (by decide : 0 < 10)]
      rw [show 10*(10^(t+1)*x) = 100*(10^t*x) by ring]
      have hd' := hd t
      omega
  have ht := hl k
  have he : 10*(10^k*x) ≡ 10*x + h*(10*b*x) [MOD h*3] := by
    rw [show 10*x+h*(10*b*x) = 10*((1+h*b)*x) by ring]
    exact (hbase.mul_right x).mul_left 10
  change 10*(10^k*x) % (h*3) = _ at he
  have hc := congrArg (· / h) he
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hpos, ht] at hc
  have hz : 3 ∣ 10*b*x := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (10*x/h) (by rw [Nat.add_zero]; exact hc.symm))
  exact (hp.dvd_mul.mp hz).elim (fun hid => (hp.dvd_mul.mp hid).elim (by decide) hb) hx

end DigitPairs
