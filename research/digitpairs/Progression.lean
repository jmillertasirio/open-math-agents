import Grid

namespace DigitPairs

theorem strip (a b Q : ℕ) :
    a * (b % Q) / Q = a*b / Q % a := by
  rw [← Nat.mul_mod_mul_left, Nat.mod_mul_left_div_self]

theorem read_slot {h : ℕ} (hh : 0 < h) (p r i : ℕ) :
    jump (100*((r+h*i) % (h*p))/(h*p)) = slot p (100*r/h) i := by
  rw [strip, ← Nat.div_div_eq_div_mul,
    show 100*(r+h*i) = 100*r + h*(100*i) by ring, Nat.add_mul_div_left _ _ hh]
  rfl

theorem second_floor {Q a b c : ℕ} (hQ : 0 < Q) (habc : a+c = 2*b) :
    a/Q + c/Q ≤ 2*(b/Q)+1 ∧ 2*(b/Q) ≤ a/Q+c/Q+1 := by
  have ha := Nat.div_add_mod a Q
  have hb := Nat.div_add_mod b Q
  have hc := Nat.div_add_mod c Q
  have ra := Nat.mod_lt a hQ
  have rb := Nat.mod_lt b hQ
  have rc := Nat.mod_lt c hQ
  have ha' : a/Q + c/Q < 2*(b/Q)+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    simp only [Nat.mul_add, Nat.mul_left_comm Q 2]
    omega
  have hb' : 2*(b/Q) < a/Q + c/Q + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    simp only [Nat.mul_add, Nat.mul_left_comm Q 2]
    omega
  omega

theorem second_mod {a b c : ℕ} (h : a+c ≤ 2*b+1 ∧ 2*b ≤ a+c+1) :
    ¬ (2 ≤ (a%10 + 8*(b%10) + c%10)%10 ∧ (a%10 + 8*(b%10) + c%10)%10 ≤ 8) := by
  have he : (a%10 + 8*(b%10) + c%10)%10 = (a+8*b+c)%10 := by
    have hm (n : ℕ) : n%10 ≡ n [MOD 10] := Nat.mod_mod n 10
    exact ((hm a).add ((hm b).mul_left 8)).add (hm c)
  rw [he]
  have h' : a+c+1 = 2*b ∨ a+c = 2*b ∨ a+c = 2*b+1 := by omega
  rcases h' with h' | h' | h' <;> omega

theorem grid_impossible {p h r A B : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hh : 0 < h) (hr : r < h)
    (hgrid : ∀ j : ℕ, jump (100*((r+h*j) % (h*p))/(h*p)) =
      10*((A+B*j) % (h*p))/(h*p)) : False := by
  have hu : 100*r/h < 100 :=
    (Nat.div_lt_iff_lt_mul hh).mpr (Nat.mul_lt_mul_of_pos_left hr (by omega))
  have hex : ∃ i k, 2 ≤ second p (100*r/h) i k ∧ second p (100*r/h) i k ≤ 8 := by
    by_cases hp' : p < 100
    · exact small_window hp hp7 hp' hu
    · exact large_window (by omega) hu
  obtain ⟨i,k,hik⟩ := hex
  have he (j : ℕ) : slot p (100*r/h) j = 10*(A+B*j)/(h*p)%10 := by
    rw [← read_slot hh, hgrid, strip]
  simp only [second, he] at hik
  exact second_mod (second_floor (by positivity : 0 < h*p)
    (show 10*(A+B*i)+10*(A+B*(i+k+k))=2*(10*(A+B*(i+k))) by ring)) hik

end DigitPairs
