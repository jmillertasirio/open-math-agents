import Transfer
import Windows

/-!
# Choosing the square height

Choose a fourth root to within 3, 4 or 6, with the required residues.
The two large-range results use the three-square theorem as input.
For n = 8m write a representation of 2m with linear form twice a
square and double all four coordinates.
-/

namespace FourWindows

/-! ## Fourth powers in short intervals -/

theorem floor4 (A : ℕ) : ∃ j : ℕ, j^4 ≤ A ∧ A < (j+1)^4 := by
  let j := A.sqrt.sqrt
  have h1 : j*j ≤ A.sqrt := Nat.sqrt_le _
  have h2 : A.sqrt < (j+1)*(j+1) := Nat.lt_succ_sqrt _
  refine ⟨j,?_,?_⟩
  · rw [show j^4=j*j*(j*j) by ring]
    exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le _)
  · have h3 := Nat.mul_le_mul h2 h2
    rw [show (j+1)^4=(j+1)*(j+1)*((j+1)*(j+1)) by ring]
    exact lt_of_lt_of_le (Nat.lt_succ_sqrt A) h3

theorem mod3_fourth (s : ℕ) :
    (s%3 = 0 → s^4 % 3 = 0) ∧ (s%3 ≠ 0 → s^4 % 3 = 1) := by
  rw [Nat.pow_mod]
  have hs : s%3 < 3 := by omega
  generalize s%3 = k at *
  interval_cases k <;> decide

theorem mod16_fourth (s : ℕ) :
    (s%2 = 0 → s^4%16=0) ∧ (s%2 = 1 → s^4%16=1) := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd s (by decide : 2 ∣ 16)]
  have hs : s%16 < 16 := by omega
  generalize s%16 = k at *
  interval_cases k <;> decide

theorem gap3 {s : ℕ} (h : 305 ≤ s) : 25*(s+3)^4 ≤ 26*s^4 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem gap4 {s : ℕ} (h : 268 ≤ s) : 49*(s+4)^4 ≤ 52*s^4 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem gap6 {s : ℕ} (h : 235 ≤ s) : 9*(s+6)^4 ≤ 10*s^4 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem ordinary (A : ℕ) (hA : 307^4 ≤ A) :
    ∃ s : ℕ, s^4 ≤ A ∧ (A-s^4)%3 ≠ 1 ∧ 25*A ≤ 26*s^4 := by
  obtain ⟨j,hj,hj'⟩ := floor4 A
  have h : 307 ≤ j := by
    by_contra h
    have := Nat.pow_le_pow_left (show j+1 ≤ 307 by omega) 4
    omega
  let i := if A%3=1 then 1 else 0
  let s := j - ((j-i)%3)
  have hs : s ≤ j ∧ j ≤ s+2 ∧ s%3 = i := by
    unfold s i
    split <;> omega
  have hb := le_trans (Nat.pow_le_pow_left hs.1 4) hj
  refine ⟨s,hb,?_,?_⟩
  · have e := mod3_fourth s
    unfold i at hs
    split at hs <;> omega
  · have := Nat.pow_le_pow_left (show j+1 ≤ s+3 by omega) 4
    have := gap3 (s:=s) (by omega)
    omega

theorem prescribed (A p : ℕ) (hA : 271^4 ≤ A) (hp : p ≤ 1) :
    ∃ s : ℕ, s^4 ≤ A ∧ s%2 = p ∧ (A-s^4)%3 ≠ 1 ∧
      (49*A ≤ 52*s^4 ∨ ((A-s^4)%3 = 2 ∧ 9*A ≤ 10*s^4)) := by
  obtain ⟨j,hj,hj'⟩ := floor4 A
  have h : 271 ≤ j := by
    by_contra h
    have := Nat.pow_le_pow_left (show j+1 ≤ 271 by omega) 4
    omega
  by_cases h3 : A%3 = 2
  · let s := j - ((j-3*p)%6)
    have hs : s ≤ j ∧ j ≤ s+5 ∧ s%2 = p ∧ s%3 = 0 := by unfold s; omega
    have hb := le_trans (Nat.pow_le_pow_left hs.1 4) hj
    have e := (mod3_fourth s).1 hs.2.2.2
    refine ⟨s,hb,hs.2.2.1,by omega,Or.inr ⟨by omega,?_⟩⟩
    have := Nat.pow_le_pow_left (show j+1 ≤ s+6 by omega) 4
    have := gap6 (s:=s) (by omega)
    omega
  · let i := j - ((j-p)%2)
    let s := if i%3=0 then i-2 else i
    have hi : i ≤ j ∧ j ≤ i+1 ∧ i%2 = p := by unfold i; omega
    have hs : s ≤ j ∧ j ≤ s+3 ∧ s%2 = p ∧ s%3 ≠ 0 := by unfold s; split <;> omega
    have hb := le_trans (Nat.pow_le_pow_left hs.1 4) hj
    have e := (mod3_fourth s).2 hs.2.2.2
    refine ⟨s,hb,hs.2.2.1,by omega,Or.inl ?_⟩
    have := Nat.pow_le_pow_left (show j+1 ≤ s+4 by omega) 4
    have := gap4 (s:=s) (by omega)
    omega

/-! ## The three-square input and the large ranges -/

def Regular (N : ℕ) := ¬ ∃ k t : ℕ, N = 4^k*(8*t+7)

theorem regular1 {N : ℕ} (h : N%4 ≠ 0) (h' : N%8 ≠ 7) : Regular N := by
  rintro ⟨k,u,hu⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at hu; omega
  | succ k =>
    rw [pow_succ',mul_assoc] at hu
    omega

theorem regular4 {N : ℕ} (h : Regular N) : Regular (4*N) := by
  rintro ⟨k,u,hu⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at hu; omega
  | succ k =>
    rw [pow_succ',mul_assoc] at hu
    exact h ⟨k,u,by omega⟩

def ThreeTheorem := ∀ N, Regular N → ∃ a b c : ℕ, a^2+b^2+c^2=N

theorem bridge (leg : ThreeTheorem) (n d s N : ℕ) (hn : N+(d*s*s)^2=26*n)
    (hN : Regular N) (h3 : N%3 ≠ 1)
    (hr : 25*N ≤ (d*s*s)^2 ∨
      ((N%4=0 ∨ N%8=3) ∧
        (49*N ≤ 3*(d*s*s)^2 ∨ (N%3=2 ∧ 9*N ≤ (d*s*s)^2)))) :
    Four d n := by
  obtain ⟨a,b,c,h⟩ := leg N hN
  have he : 26*(n : ℤ) - (↑d*↑s*↑s)^2 = N := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast hn.symm
  have ht : Range (↑d*↑s*↑s) (26*(n : ℤ) - (↑d*↑s*↑s)^2) := by
    rw [he]
    exact ⟨by positivity,by exact_mod_cast h3,by exact_mod_cast hr⟩
  have hb : Ball n (↑d*↑s*↑s) a b c := by
    unfold Ball
    rw [he]
    exact_mod_cast h
  obtain ⟨x,y,z,w,hx,hy,hz,hl,hq⟩ := transfer hb ht
  refine ⟨x.natAbs,y.natAbs,z.natAbs,w.natAbs,s,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast [Int.natAbs_of_nonneg hx,Int.natAbs_of_nonneg hy,Int.natAbs_of_nonneg hz]
    exact hl
  · apply Int.ofNat_inj.mp
    simp only [sq, Int.natCast_add, Int.natAbs_mul_self]
    simpa only [sq] using hq

theorem largeOdd (leg : ThreeTheorem) {n : ℕ} (hn : 345960000 ≤ n) (ho : n%2 = 1) :
    Four 1 n := by
  obtain ⟨s,hb,h3,hw⟩ := ordinary (26*n) (by omega)
  have hsq : (1*s*s)^2=s^4 := by ring
  refine bridge leg n 1 s (26*n-s^4) (by omega) ?_ h3 (Or.inl (by omega))
  have hs := mod16_fourth s
  apply regular1 <;> omega

theorem largeEven (leg : ThreeTheorem) {n : ℕ} (hn : 345960000 ≤ n)
    (ho : n%2 = 0) (hd : ¬8 ∣ n) : Four 1 n := by
  obtain ⟨s,hb,hp,h3,hw⟩ := prescribed (26*n) (n/2%2) (by omega) (by omega)
  have hsq : (1*s*s)^2=s^4 := by ring
  have hs := mod16_fourth s
  have hN : (26*n-s^4)%16 = 8 ∨ (26*n-s^4)%8 = 3 := by omega
  refine bridge leg n 1 s (26*n-s^4) (by omega) ?_ h3 (Or.inr ⟨by omega,by omega⟩)
  rcases hN with hN|hN
  · have he : 26*n-s^4 = 4*((26*n-s^4)/4) := by omega
    rw [he]
    exact regular4 (regular1 (by omega) (by omega))
  · exact regular1 (by omega) (by omega)

theorem largeTwice (leg : ThreeTheorem) {m : ℕ} (hn : 420500000 ≤ m) (ho : m%2 = 1) :
    Four 2 (2*m) := by
  obtain ⟨s,hb,hp,h3,hw⟩ :=
    prescribed (13*m) (if m%8 = 3 then 1 else 0) (by omega) (by split <;> omega)
  have hsq : (2*s*s)^2=4*s^4 := by ring
  have hs := mod16_fourth s
  have hq : Regular (13*m-s^4) := by
    split at hp <;> apply regular1 <;> omega
  exact bridge leg (2*m) 2 s (4*(13*m-s^4)) (by omega)
    (regular4 hq) (by omega) (Or.inr ⟨by omega,by omega⟩)

end FourWindows
