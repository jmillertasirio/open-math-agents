import Anchor
import OMAReductions.R_oeis_a373634_R2

namespace ThreePrimes

open PracticalPolygonal OMA.S_oeis_a373634

structure Curve where
  A : ℕ
  B : ℕ
  strict : B < A

namespace Curve

variable (f : Curve)

def val (u : ℕ) := u*(f.A*u-f.B)

def represented (n : ℕ) := ∃ m u, IsPractical m ∧ m + f.val u = n

theorem apos : 0 < f.A := (Nat.zero_le f.B).trans_lt f.strict

theorem compat (m u v : ℕ) (he : u ≡ v [MOD m]) : f.val u ≡ f.val v [MOD m] :=
  polynomial_compatible _ _ f.strict.le _ _ _ he

theorem identity (u : ℕ) : f.val u + f.B*u = f.A*u^2 := by
  cases u with
  | zero => simp [val]
  | succ u =>
    have hu := f.strict.le.trans (Nat.le_mul_of_pos_right f.A (Nat.succ_pos u))
    rw [val,mul_comm f.B _,← mul_add,Nat.sub_add_cancel hu,Nat.succ_eq_add_one]
    ring

theorem growth (u : ℕ) : f.val u ≤ f.A*u^2 :=
  (Nat.le_add_right _ _).trans_eq (f.identity u)

theorem mono : StrictMono f.val := by
  apply strictMono_nat_of_lt_succ
  intro u
  have h := f.strict
  have hz := f.identity u
  have ht := f.identity (u+1)
  nlinarith [Nat.zero_le (f.A*u)]

theorem cutoff (n : ℕ) : ∃ K, n ≤ f.val K ∧ ∀ k < K, f.val k < n := by
  have h : ∃ k, n ≤ f.val k := ⟨n,f.mono.id_le n⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun k hk => lt_of_not_ge (Nat.find_min h hk)⟩

theorem miss {K X n m : ℕ} (hn : n ≤ f.val K) (hk : ∀ k < K, f.val k < n)
    (hu : ¬ f.represented n) (hm : IsPractical m) (hx : f.val X ≡ n [MOD m]) :
    Miss (2*f.A) K X m := by
  intro h hp hl hc he
  let k := K-h
  have heq : k+h = K := Nat.sub_add_cancel hl
  have ht := hk k (by omega)
  have hx' : X ≡ k [MOD m] := Nat.ModEq.add_right_cancel'
    h (he.trans (by rw [heq]))
  have hd : m ∣ n - f.val k := (Nat.modEq_iff_dvd' ht.le).mp
    ((f.compat m _ _ hx').symm.trans hx)
  obtain ⟨d,hd⟩ := hd
  have hz : m*d + f.val k = n := by omega
  have hb : n ≤ f.val k + m^2 := by
    have hg := f.identity K
    have hg' := f.identity k
    apply hn.trans
    apply le_trans (b := f.val k + 2*f.A*K*h) _ (Nat.add_le_add_left hc _)
    rw [← heq] at hg ⊢
    nlinarith [Nat.zero_le (f.A*h^2),Nat.zero_le (f.B*h)]
  have hpos : 0 < d := Nat.pos_of_mul_pos_left (show 0 < m*d by omega)
  have hw : d ≤ m := Nat.le_of_mul_le_mul_left (by rw [sq] at hb; omega) hm.1
  have hs : m ≤ ∑ i ∈ m.divisors, i := Finset.single_le_sum
    (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ hm.1.ne')
  exact hu ⟨m*d,k,practical_mul hm hpos (by omega),hz⟩

theorem rational {n K D M X Y : ℕ} (hn : n ≤ f.val K) (hy : Y ≤ (D+1)*K)
    (he : Y ≡ D*X [MOD M]) (hx : f.val X ≡ n [MOD M])
    (hm : (f.A*(D+1)^2 + f.B*D*(D+1) + f.A*D^2)*K^2 < M) :
    f.A*Y^2 = n*D^2 + f.B*D*Y := by
  have h : f.A*Y^2 ≡ n*D^2 + f.B*D*Y [MOD M] := by
    apply ((he.pow 2).mul_left _).trans
    have hz : f.A*(D*X)^2 = f.val X*D^2 + f.B*D*(D*X) := by
      calc
        _ = (f.val X + f.B*X)*D^2 := by rw [f.identity]; ring
        _ = _ := by ring
    rw [hz]
    exact (hx.mul_right _).add (he.symm.mul_left _)
  have hk : 0 < K ∨ K = 0 := Nat.eq_zero_or_pos K |>.symm
  apply h.eq_of_lt_of_lt
  · apply lt_of_le_of_lt _ hm
    have ht := Nat.mul_le_mul_left f.A (Nat.pow_le_pow_left hy 2)
    rw [mul_pow,← mul_assoc] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (by omega))
  · have hn' := hn.trans (f.growth K)
    apply lt_of_le_of_lt _ hm
    rcases hk with hk|rfl
    · have ht := Nat.mul_le_mul_left (f.B*D)
        (hy.trans (Nat.mul_le_mul_left (D+1) (show K ≤ K^2 by nlinarith)))
      nlinarith only [ht,Nat.mul_le_mul_right (D^2) hn', Nat.zero_le (f.A*(D+1)^2*K^2)]
    · simp at hn' hy
      simp [hn',hy]

end Curve
end ThreePrimes
