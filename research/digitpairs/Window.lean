import Snap
import Force

namespace DigitPairs
namespace Rotation

def offset (n a u j : ℕ) := a+10^n*(H^j*u)

def changeAt (n a u i : ℕ) : ℤ :=
  comb (fun j => gapAt (M*10^n) (offset n a u j) i) 0 2 1 3

def signed (d : Fin 3) : ℤ := (d.val : ℤ)-1

/-- An exact finite test with n comparisons on n+1 input digits.
The variable a represents a common shift a / (M * 10^(n+1)). -/
def Window (n u : ℕ) : Prop :=
  ∃ a : Fin (M*10^(n+1)), ∃ k : Fin (n+1) → Fin 3,
    ∀ i : Fin n, signed (k i.succ) =
      10*signed (k i.castSucc) - changeAt (n+1) a.val u i.val

theorem Trial.window {u : ℕ} (T : Trial u) (n : ℕ) : Window n u := by
  obtain ⟨R,x,y,z,hR,_,ht,hh,hb⟩ := T
  have hq : 0 < M*R := Nat.mul_pos (by decide) hR
  obtain ⟨t,ht',he⟩ := common hR x u
  let a := 10^(n+1)*t/R
  have ha : a < M*10^(n+1) := by
    apply (Nat.div_lt_iff_lt_mul hR).mpr
    rw [mul_comm M _ ,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht' (by positivity)
  have hy (j i : ℕ) (hi : i < n) :
      gapAt (M*10^(n+1)) (offset (n+1) a u j) i = digitAt (M*R) (z^j*y) i := by
    have hu := shifted he _ _ (hh j)
    rw [offset,snap_gap hR _ _ (by omega : i+1 < n+1),gapAt,
      ← digit_eq hu,← digit_eq hu,← track_gap (ht j),gapAt]
  obtain ⟨k,hk,heq⟩ := carries hq hb
  let d := fun i : Fin (n+1) =>
    (⟨(k i.val + 1).toNat,by have := hk i.val; omega⟩ : Fin 3)
  have hd (i : Fin (n+1)) : signed (d i) = k i.val := by
    have := hk i.val
    dsimp [signed,d]
    omega
  refine ⟨⟨a,ha⟩,d,?_⟩
  intro i
  rw [hd,hd,Fin.val_succ,Fin.val_castSucc,heq]
  dsimp only [changeAt,comb]
  simp only [hy _ _ i.isLt,pow_zero,pow_one,one_mul]

theorem Trial.rotate {u v i : ℕ} (T : Trial u) (he : 10^i*u ≡ v [MOD M]) :
    Trial v := by
  obtain ⟨R,x,y,z,hR,hc,ht,hh,hb⟩ := T
  refine ⟨R,10^i*x,10^i*y,z,hR,hc,?_,?_,?_⟩
  · intro j
    rw [mul_left_comm,mul_left_comm (z^j)]
    exact (ht j).rotate _
  · intro j
    have hl := he.mul_left' R
    rw [mul_comm R M,mul_left_comm R] at hl
    have hr := hl.mul_left (H^j)
    rw [mul_left_comm _ (10^i),mul_left_comm (H^j) R,mul_left_comm (H^j) R] at hr
    have h := (hh j).mul_left (10^i)
    rw [mul_add,mul_add,mul_left_comm (10^i) (z^j)] at h
    exact ((hl.symm.add_left _).trans h).trans (hr.add_left _)
  · simpa only [mul_add, mul_left_comm (10^i) (z^2), mul_left_comm (10^i) (z^3),
      mul_left_comm (10^i) z] using hb.mul_left (10^i)

theorem Trial.before {u v n : ℕ} (T : Trial u) (he : 10^n*v ≡ u [MOD M]) :
    Trial v := by
  have ht : 0 < M.totient := Nat.totient_pos.mpr (by decide)
  have ha := (Nat.ModEq.pow_totient (by decide : Nat.Coprime 10 M)).pow n
  let i := n*(M.totient-1)
  have hb : 10^i*10^n ≡ 1 [MOD M] := by
    rw [← pow_add,show i+n = M.totient*n by
      rw [mul_comm M.totient]; unfold i; rw [← Nat.mul_succ,show (M.totient-1).succ =
        M.totient by omega],pow_mul]
    simpa only [one_pow] using ha
  apply T.rotate (i := i)
  apply (he.symm.mul_left _).trans
  rw [← mul_assoc]
  simpa only [one_mul] using hb.mul_right v

end Rotation
end DigitPairs
