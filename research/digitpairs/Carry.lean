import Trial

namespace DigitPairs
namespace Rotation

def tailAt (q x i : ℕ) : ℕ := (10^i*x)%q

def digitAt (q x i : ℕ) : ℤ := ↑(10*tailAt q x i/q)

def gapAt (q x i : ℕ) : ℤ := |digitAt q x i - digitAt q x (i+1)|

theorem digit_formula (q x i : ℕ) :
    digitAt q x i = ↑(10^(i+1)*x/q%10) := by
  rw [digitAt,tailAt,strip,← mul_assoc,← pow_succ']

theorem digit_eq {q x y : ℕ} (h : x ≡ y [MOD q]) (i : ℕ) :
    digitAt q x i = digitAt q y i :=
  congrArg (fun n : ℕ => (↑(10*n/q) : ℤ)) (h.mul_left (10^i))

theorem track_gap {q x y : ℕ} (h : Tracks q x y) (i : ℕ) :
    gapAt q x i = digitAt q y i := by
  have hd := h i
  rw [strip,jump] at hd
  have he : 100*(10^i*x)/q/10 = 10*(10^i*x)/q := by
    rw [Nat.div_div_eq_div_mul, mul_comm q, show 100 = 10*10 by rfl, mul_assoc,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 10)]
  rw [gapAt,digitAt,digitAt,digitAt,tailAt,tailAt,tailAt,← hd,strip,strip,
    pow_succ',mul_assoc,← mul_assoc 10 10,show 10*10 = 100 by rfl]
  rcases le_total (0 : ℤ) (↑(10*(10^i*x)/q%10) - ↑(100*(10^i*x)/q%10)) with ht|ht
  · rw [abs_of_nonneg ht]
    omega
  · rw [abs_of_nonpos ht]
    omega

theorem next_tail (q x i : ℕ) :
    10*(tailAt q x i : ℤ) = (q : ℤ)*digitAt q x i + tailAt q x (i+1) := by
  have he := Nat.div_add_mod (10*tailAt q x i) q
  rw [digitAt,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_ofNat (n := 10),← Nat.cast_mul]
  apply congrArg Nat.cast
  rw [tailAt,tailAt,pow_succ',mul_assoc]
  unfold tailAt at he
  rw [Nat.mul_mod_mod] at he
  exact he.symm

def comb (f : ℕ → ℤ) (a b c d : ℕ) : ℤ := f a + f b - (f c + f d)

theorem carries {q a b c d : ℕ} (hq : 0 < q)
    (h : a+b ≡ c+d [MOD q]) :
    ∃ k : ℕ → ℤ, (∀ i, -1 ≤ k i ∧ k i ≤ 1) ∧
      ∀ i, k (i+1) = 10*k i - comb (fun x => digitAt q x i) a b c d := by
  let A := fun i => tailAt q a i + tailAt q b i
  let B := fun i => tailAt q c i + tailAt q d i
  let k := fun i => (↑(A i / q) : ℤ) - ↑(B i / q)
  have ht (i : ℕ) : (q : ℤ)*k i =
      comb (fun x => ↑(tailAt q x i)) a b c d := by
    have he : A i % q = B i % q := by
      dsimp [A,B,tailAt]
      rw [← Nat.add_mod,← Nat.add_mod,← mul_add,← mul_add]
      exact h.mul_left _
    have ha := Nat.div_add_mod (A i) q
    have hb := Nat.div_add_mod (B i) q
    rw [he] at ha
    dsimp only [k,comb]
    rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
    change (↑(q*(A i/q)) : ℤ) - ↑(q*(B i/q)) = ↑(A i) - ↑(B i)
    omega
  refine ⟨k,?_,?_⟩
  · intro i
    have hs (u v : ℕ) : (tailAt q u i + tailAt q v i)/q < 2 := by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      unfold tailAt
      have h1 := Nat.mod_lt (10^i*u) hq
      have h2 := Nat.mod_lt (10^i*v) hq
      omega
    have h1 : A i/q < 2 := hs a b
    have h2 : B i/q < 2 := hs c d
    unfold k
    have : (0 : ℤ) ≤ ↑(A i/q) := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ ↑(B i/q) := Nat.cast_nonneg _
    omega
  intro i
  apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by positivity)
  rw [ht,mul_sub,mul_left_comm,ht]
  unfold comb
  linear_combination -next_tail q a i - next_tail q b i + next_tail q c i + next_tail q d i

end Rotation
end DigitPairs
