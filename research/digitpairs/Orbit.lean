import Turn
import Prime

namespace DigitPairs

theorem State.bounds {W X Y : ℕ} (h : State W X Y) :
    0 < W ∧ X < W ∧ Y < W := by
  obtain ⟨b,v,rfl,_,_,hx,hy⟩ := h
  exact ⟨(base_properties b v).1,hx,hy⟩

theorem State.step {W X Y : ℕ} (h : State W X Y) :
    jump (100*X/W) = 10*(10*Y%W)/W := by
  obtain ⟨h',_,hd,_⟩ := h.next
  obtain ⟨_,hb,_,he⟩ := h'.next
  have hh : 100*X/W = 10*(10*X%W)/W + 10*(10*X/W) := by
    rw [show 100*X = 10*(10*X%W) + W*(10*(10*X/W)) by
          linear_combination 10*(Nat.div_add_mod (10*X) W).symm,
        Nat.add_mul_div_left _ _ h.bounds.1]
  rw [he, hd, hh, jump]
  omega

theorem State.iterate {W X Y : ℕ} (h : State W X Y) (k : ℕ) :
    State W (10^k*X%W) (10^k*Y%W) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,one_mul,Nat.mod_eq_of_lt h.bounds.2.1,Nat.mod_eq_of_lt h.bounds.2.2]
    exact h
  | succ k ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    simpa only [Nat.mul_mod_mod] using ih.next.1

/-- The output needs one rotation because the top digit in the cyclic
difference word compares opposite ends of the displayed input block. -/
theorem State.tracks {W X Y : ℕ} (h : State W X Y) : Tracks W X (10*Y) := by
  intro k
  rw [(h.iterate k).step,Nat.mul_mod_mod, Nat.mul_left_comm (10^k) 10]

theorem scale {g : ℕ} (hg : 0 < g) (Q x a i : ℕ) :
    a*(10^i*(g*x)%(g*Q))/(g*Q) = a*(10^i*x%Q)/Q := by
  rw [Nat.mul_left_comm (10^i), Nat.mul_mod_mul_left, Nat.mul_left_comm a,
    Nat.mul_div_mul_left _ _ hg]

theorem Tracks.scale_iff {g Q x y : ℕ} (hg : 0 < g) :
    Tracks (g*Q) (g*x) (g*y) ↔ Tracks Q x y := by
  unfold Tracks
  simp_rw [scale hg]

theorem Reduced.pair {W X Y g Q x y : ℕ} (R : Reduced W X Y g Q x y)
    (hc : Q.Coprime 10) (h : State W X Y) : Pair Q x (10*y) := by
  refine ⟨R.qpos,hc,?_,?_⟩
  · rintro p hp hd ⟨hx,hy⟩
    have h10 := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
    exact R.minimal p hp hd ⟨hx,(hp.dvd_mul.mp hy).resolve_left h10⟩
  · have ht := h.tracks
    rw [R.num,R.diff,R.den, Nat.mul_left_comm 10 g, Tracks.scale_iff R.gpos] at ht
    exact ht

end DigitPairs
