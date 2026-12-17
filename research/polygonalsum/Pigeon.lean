import Within

/-!
# A compact gap estimate for products of powers of two and three

Pigeonhole normalized powers of three in R equal intervals in [1,2).
Cancel the common denominator by cross multiplication. This gives a
ratio a/b greater than 1 and at most 1 + 1/R with a and b smooth.
-/
namespace PentagonalTail
namespace Factor
namespace Gaps

def Good (v : ℕ) : Prop := ∃ i j : ℕ, v = 2^i*3^j

theorem Good.mul {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a*b) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hb
  exact ⟨i+u,j+v,by rw [pow_add,pow_add]; ring⟩

theorem Good.pow {a : ℕ} (ha : Good a) (b : ℕ) : Good (a^b) := by
  obtain ⟨i,j,rfl⟩ := ha
  exact ⟨i*b,j*b,by rw [mul_pow,pow_mul,pow_mul]⟩

def dyad (i : ℕ) := 2^Nat.log 2 (3^i)

theorem dyad_bound (i : ℕ) : dyad i ≤ 3^i ∧ 3^i < 2*dyad i := by
  have h : 3^i < 2^(Nat.log 2 (3^i)+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at h
  exact ⟨Nat.pow_log_le_self 2 (by positivity),h⟩

def bucket (R i : ℕ) := R*3^i/dyad i

theorem belongs {R : ℕ} (hr : 0 < R) (i : ℕ) :
    R ≤ bucket R i ∧ bucket R i < 2*R := by
  have hd : 0 < dyad i := by unfold dyad; positivity
  unfold bucket
  obtain ⟨hl,hu⟩ := dyad_bound i
  refine ⟨(Nat.le_div_iff_mul_le hd).mpr (Nat.mul_le_mul_left _ hl),
    (Nat.div_lt_iff_lt_mul hd).mpr ?_⟩
  rw [Nat.mul_comm 2 R, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hu hr

theorem collision {R : ℕ} (hr : 0 < R) :
    ∃ i j, i ≤ R ∧ j ≤ R ∧ i ≠ j ∧ bucket R i = bucket R j := by
  let f (i : Fin (R+1)) : Fin R := ⟨bucket R i - R,by have := belongs hr i; omega⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h : bucket R i - R = bucket R j - R := congrArg Fin.val he
  have h₁ := (belongs hr i).1
  have h₂ := (belongs hr j).1
  exact ⟨i,j,by omega,by omega,fun h => hne (Fin.ext h),by omega⟩

def cross (i j : ℕ) := 3^i*dyad j

theorem cross_good (i j : ℕ) : Good (cross i j) :=
  ⟨Nat.log 2 (3^j),i,Nat.mul_comm _ _⟩

theorem cross_bound {i j R : ℕ} (hi : i ≤ R) (hj : j ≤ R) :
    0 < cross i j ∧ cross i j ≤ 9^R := by
  refine ⟨by unfold cross dyad; positivity,?_⟩
  rw [show 9 = (3:ℕ)*3 by decide,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    ((dyad_bound j).1.trans (Nat.pow_le_pow_right (by decide) hj))

theorem cross_index {i j : ℕ} (h : cross i j = cross j i) : i ≤ j := by
  have he : 3^i ∣ 3^j*dyad i := by unfold cross at h; rw [← h]; exact dvd_mul_right _ _
  have hc : Nat.Coprime (3^i) (dyad i) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  have hd : 3^i ∣ 3^j := hc.dvd_of_dvd_mul_right he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_dvd (by positivity) hd)

theorem ratio {i j R : ℕ} (he : bucket R i = bucket R j) :
    R*cross i j ≤ (R+1)*cross j i := by
  have hd : 0 < dyad i := by unfold dyad; positivity
  have h₁ : R*3^i ≤ dyad i*(bucket R i+1) := (Nat.lt_mul_div_succ _ hd).le
  have h₂ : dyad j*bucket R j ≤ R*3^j := Nat.mul_div_le _ _
  rw [he] at h₁
  calc
    _ = R*3^i*dyad j := by unfold cross; ring
    _ ≤ dyad i*(bucket R j+1)*dyad j := Nat.mul_le_mul_right _ h₁
    _ = (dyad j*bucket R j+dyad j)*dyad i := by ring
    _ ≤ (R*3^j+3^j)*dyad i := Nat.mul_le_mul_right _ (Nat.add_le_add h₂ (dyad_bound j).1)
    _ = (R+1)*cross j i := by unfold cross; ring

theorem pair {R : ℕ} (hr : 0 < R) :
    ∃ a b, Good a ∧ Good b ∧ 0 < b ∧ b < a ∧ b ≤ 9^R ∧ R*a ≤ (R+1)*b := by
  obtain ⟨i,j,hi,hj,hne,he⟩ := collision hr
  have h : cross i j ≠ cross j i :=
    fun e => hne (le_antisymm (cross_index e) (cross_index e.symm))
  obtain ⟨h₁,h₂⟩ := cross_bound hi hj
  obtain ⟨h₃,h₄⟩ := cross_bound hj hi
  rcases lt_or_gt_of_ne h with hh | hh
  · exact ⟨_,_,cross_good j i,cross_good i j,h₁,hh,h₂,ratio he.symm⟩
  · exact ⟨_,_,cross_good i j,cross_good j i,h₃,hh,h₄,ratio he⟩

end Gaps
end Factor
end PentagonalTail
