import Crossing

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- The largest of a pair of practical summands is at most m above
the midpoint z. By symmetry each summand is within m of z. -/
def Near (z m : ℕ) : Prop :=
  ∃ x y, IsPractical x ∧ IsPractical y ∧ x+y = 2*z ∧ x ≤ z+m ∧ y ≤ z+m

lemma Near.mono {z d m : ℕ} (h : Near z d) (le : d ≤ m) : Near z m := by
  obtain ⟨x,y,px,py,s,hx,hy⟩ := h
  exact ⟨x,y,px,py,s,by omega,by omega⟩

lemma Near.q_bound {n m : ℕ} (h : Near (n+1) m) : q n - (n+1) ≤ m := by
  obtain ⟨x,y,px,py,s,hx,hy⟩ := h
  have := (q_comp px py s).2.1
  omega

lemma near_trivial {z : ℕ} (hz : 0 < z) : Near z z := by
  by_cases h : 6 ≤ z
  · obtain ⟨x,y,_,_,px,py,s⟩ := pair h
    exact ⟨x,y,px,py,s,by omega,by omega⟩
  have p1 := ready_iff.mp ready_one
  have p2 : IsPractical 2 := ready_iff.mp (ready_two_pow 1)
  have p4 : IsPractical 4 := ready_iff.mp (ready_two_pow 2)
  have p6 : IsPractical 6 := ready_iff.mp (ready_three_pow 1)
  interval_cases z
  · exact ⟨1,1,p1,p1,rfl,by decide,by decide⟩
  · exact ⟨2,2,p2,p2,rfl,by decide,by decide⟩
  · exact ⟨2,4,p2,p4,rfl,by decide,by decide⟩
  · exact ⟨4,4,p4,p4,rfl,by decide,by decide⟩
  · exact ⟨4,6,p4,p6,rfl,by decide,by decide⟩

lemma seed_three {u g : ℕ} (hg : 0 < g) (hu : g < u) :
    ∃ a, u ≤ g*a ∧ g*a < 3*u ∧ Odd a ∧ Ready (2*a) := by
  let b := Nat.log 3 ((u-1)/g)
  have pos : (u-1)/g ≠ 0 :=
    (Nat.div_pos (by omega) hg).ne'
  have h : g * 3^b ≤ u-1 :=
    (Nat.mul_le_mul_left g (Nat.pow_log_le_self _ pos)).trans (Nat.mul_div_le _ _)
  have p : u-1 < 3^(b+1) * g :=
    (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_pow_succ_log_self (by decide) _)
  rw [mul_comm _ g] at p
  refine ⟨3^(b+1), by omega, ?_, (show Odd (3 : ℕ) by decide).pow, ready_three_pow _⟩
  rw [pow_succ, ← mul_assoc]
  omega

lemma ready_dilate {x : ℕ} (h : Ready (2*x)) (k : ℕ) : Ready (2*(2^k*x)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul (r := 2) (by decide) (by have := ih.1; omega) using 1
    ring

lemma ready_double (a : ℕ) : Ready (2 * 2^a) := by
  rw [mul_comm, ← pow_succ]
  exact ready_two_pow _

/-- Turn a one-sided approximation and an exact congruence into a pair.
The lower bounds on A and B keep the new multipliers small. -/
lemma from_product {z A B y m : ℕ} (ra : Ready (2*A)) (rb : Ready (2*B))
    (ha : z+m ≤ 8*(A*A)) (hb : z ≤ 8*(B*B)) (small : m < z)
    (co : A*y ≡ z [MOD B]) (l : z ≤ 2*(A*y)) (u : 2*(A*y) ≤ z+m) : Near z m := by
  have lt : A*y < z := by omega
  obtain ⟨v, eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp co
  have hv : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at eq; omega
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at l; omega
  have hy' : y ≤ 4*A := by
    apply Nat.le_of_mul_le_mul_left _ (by have := ra.1; omega : 0 < A)
    rw [show A*(4*A) = 4*(A*A) by ring]
    omega
  have hv' : v ≤ 4*B := by
    apply Nat.le_of_mul_le_mul_left _ (by have := rb.1; omega : 0 < B)
    rw [show B*(4*B) = 4*(B*B) by ring]
    omega
  have ry := ready_extend ra hy hy'
  have rv := ready_extend rb hv hv'
  exact ⟨_, _, ready_iff.mp ry, ready_iff.mp rv, by omega, by omega, by omega⟩

structure Sizes (D K P : ℕ) : Prop where
  frame : Frame (D : ℤ) K P
  dv : K ∣ D
  hd : ∃ t : ℕ, 0 < t ∧ D = 2^t
  seed : ∃ s : ℕ, D*P = 2^s

/-- An odd practical seed with little rounding loss. Choose a power of
three just below W/(30g) and multiply by the first suitable odd integer. -/
lemma close_seed {W g : ℕ} (pos : 0 < g) (small : 1024*g ≤ W) :
    ∃ a, W ≤ g*a ∧ 15*(g*a) ≤ 16*W ∧ Odd a ∧ Ready (2*a) := by
  let j := Nat.log 3 (W/(30*g))
  let b := 3^j
  have ge : 27 ≤ W/(30*g) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have large : 27 ≤ b :=
    Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 3 ≤ j from Nat.le_log_of_pow_le (by decide) ge)
  let x := g*b
  have xp : 0 < x := Nat.mul_pos pos (by omega)
  have lo : 30*x ≤ W := by
    unfold x
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega : W/(30*g) ≠ 0))).trans
      (Nat.mul_div_le _ _)
  have hi : W < 90*x := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 30*g)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (W/(30*g)))
    rw [pow_succ] at h
    convert h using 1
    unfold x b j
    ring
  let k := (W+x-1)/(2*x)
  let r := 2*k+1
  have top : 2*x*k ≤ W+x-1 := Nat.mul_div_le _ _
  have bot : W+x-1 < (k+1)*(2*x) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (by unfold k; omega)
  have low : W ≤ x*r := by
    rw [show (k+1)*(2*x) = x*r+x by unfold r; ring] at bot
    omega
  have high : x*r < W + 2*x := by
    rw [show x*r = 2*x*k+x by unfold r; ring]
    omega
  have tiny : r ≤ 4*b := by
    apply Nat.le_of_mul_le_mul_left _ xp
    have := Nat.mul_le_mul_left x (by omega : 92 ≤ 4*b)
    omega
  refine ⟨b*r,by rw [← mul_assoc]; exact low,?_,?_,?_⟩
  · rw [← mul_assoc g]
    change 15*(x*r) ≤ _
    omega
  · exact ((show Odd (3 : ℕ) by decide).pow (n := j)).mul ⟨k,rfl⟩
  exact ready_extend (ready_three_pow j) (by unfold r; omega) tiny

end Split

end PracticalOrbit
