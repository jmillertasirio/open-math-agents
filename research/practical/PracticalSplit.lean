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
    (ha : z ≤ A*A) (hb : z ≤ B*B) (small : m < z)
    (co : A*y ≡ z [MOD B]) (l : z ≤ 2*(A*y)) (u : 2*(A*y) ≤ z+m) : Near z m := by
  have lt : A*y < z := by omega
  obtain ⟨v, eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp co
  have hv : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at eq; omega
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at l; omega
  have hy' : y ≤ A := Nat.le_of_mul_le_mul_left (lt.le.trans ha) (by have := ra.1; omega)
  have hv' : v ≤ B := Nat.le_of_mul_le_mul_left (by omega : B*v ≤ B*B) (by have := rb.1; omega)
  have ry := ready_extend ra hy (by omega)
  have rv := ready_extend rb hv (by omega)
  exact ⟨_, _, ready_iff.mp ry, ready_iff.mp rv, by omega, by omega, by omega⟩

structure Sizes (D K P : ℕ) : Prop where
  frame : Frame (D : ℤ) K P
  dv : K ∣ D
  hd : ∃ t : ℕ, 0 < t ∧ D = 2^t
  seed : ∃ s : ℕ, D*P = 2^s

lemma Sizes.bounds {D K P : ℕ} (f : Sizes D K P) :
    D^3 ≤ (D*P)*(D*P) ∧ (D*P)*(D*P) ≤ 2*D^3 := by
  have bot : D ≤ P^2 := by exact_mod_cast f.frame.dp
  have top : P^2 ≤ 2*D := by exact_mod_cast f.frame.top
  rw [show (D*P)*(D*P) = D^2*P^2 by ring]
  constructor
  · rw [pow_succ]
    exact Nat.mul_le_mul_left _ bot
  rw [show 2*D^3 = D^2*(2*D) by ring]
  exact Nat.mul_le_mul_left _ top

/-- When the common power g of two is small, remove it in the congruence
but keep it in the seed sizes and in the product estimate. -/
theorem split_low {z D K P g w h : ℕ} (ow : Odd w) (hz : 0 < z)
    (f : Sizes D K P) (hz' : z ≤ D^6)
    (hg : g = 2^h) (eq : z = g*w) (low : g < D*P) : Near z (348*D^6/K) := by
  by_cases small : z ≤ 348*D^6/K
  · exact (near_trivial hz).mono small
  obtain ⟨k,hp,hD⟩ := f.hd
  have pos : 0 < g := by rw [hg]; positivity
  obtain ⟨a, ha, ha', oa, ra⟩ := seed_three pos low
  obtain ⟨x,y,hx,hx',hy,co,l,u⟩ := near_nat hp hD f.frame f.dv oa ha ha' ow hz hz'
  have ax : D^3 ≤ g*a*x := f.bounds.1.trans (Nat.mul_le_mul ha hx)
  have gb : D^3 ≤ g*D^3 := Nat.le_mul_of_pos_left _ pos
  have rb : Ready (2*(g*D^3)) := by rw [hg, hD, ← pow_mul]; exact ready_dilate (ready_double _) _
  have rag : Ready (2*(g*a)) := by rw [hg]; exact ready_dilate ra _
  have rx := ready_extend rag (r := x) (by omega) (by omega)
  have bigger (m : ℕ) (le : D^3 ≤ m) : z ≤ m*m :=
    hz'.trans (by rw [show D^6 = D^3*D^3 by ring]; gcongr)
  apply from_product (y := y) rx rb (bigger _ ax) (bigger _ gb) (by omega)
  · rw [eq, mul_assoc g a, mul_assoc g]
    exact co.mul_left' g
  · rwa [← mul_assoc, ← mul_assoc]
  have hk : 0 < K := by have := f.frame.hk; omega
  have bound : 2*(g*a)*x*y - z ≤ 348*D^6/K := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm, Nat.mul_sub]
    omega
  rw [← mul_assoc, ← mul_assoc]
  omega

end Split

end PracticalOrbit
