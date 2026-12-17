import Progression

namespace DigitPairs

/-- At every decimal rotation the output digit is the absolute difference
between the two input digits at the same place and the following place. -/
def Tracks (Q x y : ℕ) : Prop :=
  ∀ i : ℕ, jump (100*((10^i*x) % Q)/Q) = 10*((10^i*y) % Q)/Q

theorem Tracks.rotate {Q x y : ℕ} (h : Tracks Q x y) (t : ℕ) :
    Tracks Q (10^t*x) (10^t*y) := by
  intro j
  simpa only [pow_add, Nat.mul_assoc] using h (j+t)

theorem rotation_power {p h b k : ℕ} (hp : p ∣ h)
    (hbase : 10^k ≡ 1+h*b [MOD h*p]) (n : ℕ) :
    10^(k*n) ≡ 1+h*b*n [MOD h*p] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add]
    apply (ih.mul hbase).trans
    rw [show (1 + h*b*n)*(1+h*b) = (1+h*b*(n+1))+h*(h*(b*b*n)) by ring]
    have hc : h*(h*(b*b*n)) ≡ 0 [MOD h*p] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left h (dvd_mul_of_dvd_left hp _))
    simpa only [Nat.add_zero] using hc.add_left (1+h*b*(n+1))

/-- The nontrivial lift gives a progression through all the input grid points.
Both the phase and the step in the output are allowed to be arbitrary. -/
theorem Tracks.grid {p h b k x y : ℕ} (H : Tracks (h*p) x y) (hp : p.Prime)
    (hh : p ∣ h) (hx : ¬p ∣ x) (hb : ¬p ∣ b)
    (hbase : 10^k ≡ 1+h*b [MOD h*p]) :
    ∃ A B : ℕ, ∀ j : ℕ, jump (100*((x%h + h*j) % (h*p))/(h*p)) =
      10*((A+B*j) % (h*p))/(h*p) := by
  let t := (b*x)^(p-2)
  have ht : b*x*t ≡ 1 [MOD p] := by
    have hc := (hp.coprime_iff_not_dvd.mpr hb).mul_right (hp.coprime_iff_not_dvd.mpr hx)
    have he := Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm
    rw [show p - 1 = (p-2)+1 by have := hp.two_le; omega, pow_succ'] at he
    exact he
  let a := (x/h)*(p-1)
  have ha : x+h*a = x%h + h*p*(x/h) := by
    calc
      _ = x%h + h*((x/h)*(p-1+1)) := by
        have he := Nat.mod_add_div x h
        dsimp [a]
        linear_combination -he
      _ = _ := by rw [Nat.sub_add_cancel hp.pos]; ring
  refine ⟨y+h*b*t*y*a,h*b*t*y,?_⟩
  intro j
  have he := rotation_power hh hbase (t*(a+j))
  have hxj : 10^(k*(t*(a+j)))*x ≡ x%h+h*j [MOD h*p] := by
    apply (he.mul_right x).trans
    rw [show (1+h*b*(t*(a+j)))*x = x+h*(b*x*t*(a+j)) by ring]
    apply (((ht.mul_right (a+j)).mul_left' h).add_left x).trans
    rw [one_mul, Nat.mul_add, ← Nat.add_assoc, ha, Nat.add_right_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  have hyj : 10^(k*(t*(a+j)))*y ≡ y+h*b*t*y*a+h*b*t*y*j [MOD h*p] := by
    apply (he.mul_right y).trans
    exact congrArg (· % (h*p)) (show (1+h*b*(t*(a+j)))*y = y+h*b*t*y*a+h*b*t*y*j by ring)
  have hg := H (k*(t*(a+j)))
  unfold Nat.ModEq at hxj hyj
  rw [hxj, hyj] at hg
  exact hg

theorem Tracks.no_large_lift {p h b k x y : ℕ} (H : Tracks (h*p) x y) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hpos : 0 < h) (hh : p ∣ h) (hx : ¬p ∣ x) (hb : ¬p ∣ b)
    (hbase : 10^k ≡ 1+h*b [MOD h*p]) : False := by
  obtain ⟨A,B,hgrid⟩ := H.grid hp hh hx hb hbase
  exact grid_impossible hp hp7 hpos (Nat.mod_lt _ hpos) hgrid

end DigitPairs
