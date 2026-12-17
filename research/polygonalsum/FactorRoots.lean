import Factors

/-!
# Lifting a chosen pentagonal residue class

Choose the residue of the index modulo c and the offset at all smooth
moduli separately. The two choices can be combined when c is prime to six.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

theorem coprime_smooth {c : ℕ} (ht : c.Coprime 6) (a b : ℕ) :
    c.Coprime (2^a*3^b) := by
  obtain ⟨h₂,h₃⟩ := Nat.coprime_mul_iff_right.mp (show c.Coprime (2*3) from ht)
  exact (h₂.pow_right _).mul_right (h₃.pow_right _)

theorem smooth_dvd {a b K : ℕ} (h : 2^a*3^b ≤ 4*K) :
    2^a*3^b ∣ 2^(4*K)*3^(4*K) := by
  have ha := (Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)).trans h
  have hb := (Nat.le_mul_of_pos_left (3^b) (show 0 < 2^a by positivity)).trans h
  have va : a ≤ 4*K := ((Nat.lt_two_pow_self (n:=a)).le.trans ha)
  have vb : b ≤ 4*K := ((Nat.lt_pow_self (n:=b) (by decide : 1 < 3)).le.trans hb)
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 va) (pow_dvd_pow 3 vb)

theorem odd_poly {x y c : ℕ} (ht : c.Coprime 6)
    (h : x ≡ y [MOD c] ∨ 3*(x+y) ≡ 1 [MOD c]) :
    polygonal x ≡ polygonal y [MOD c] :=
  Nat.ModEq.cancel_left_of_coprime
    (ht.of_dvd_right (by decide : 2 ∣ (6:ℕ))) (twice_congr h)

theorem lift_root {n K c r Z : ℕ} (hc : 0 < c) (ht : c.Coprime 6)
    (hr : polygonal r ≡ n [MOD c]) (hz : Supply n K Z) :
    ∃ X, Roots n K c X ∧ K+X ≡ r [MOD c] ∧ X ≡ Z [MOD 2*(2^(4*K)*3^(4*K))] := by
  have hcop : c.Coprime (2*(2^(4*K)*3^(4*K))) :=
    (ht.of_dvd_right (by decide : 2 ∣ (6:ℕ))).mul_right (coprime_smooth ht _ _)
  have hk : K ≤ r+K*c := (Nat.le_mul_of_pos_right K hc).trans (Nat.le_add_left _ _)
  obtain ⟨X,hx,hz'⟩ := Nat.chineseRemainder hcop (r+K*c-K) Z
  have hy : K+X ≡ r [MOD c] := by
    have h := hx.add_left K
    rw [Nat.add_sub_of_le hk] at h
    exact h.trans (show r+K*c ≡ r [MOD c] from Nat.add_mul_mod_self_right _ _ _)
  refine ⟨X,?_,hy,hz'⟩
  intro a b limit
  have hs := (Nat.le_mul_of_pos_left (2^a*3^b) hc).trans limit
  have hu := poly_mod ((hz'.of_dvd (Nat.mul_dvd_mul_left 2 (smooth_dvd hs))).add_left K)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_smooth ht a b)).mp
    ⟨(odd_poly ht (Or.inl hy)).trans hr, hu.trans (hz a b hs)⟩

theorem conjugate {n r c : ℕ} (hc : 0 < c) (ht : c.Coprime 6)
    (hr : polygonal r ≡ n [MOD c]) (hs : ¬6*r ≡ 1 [MOD c]) :
    ∃ s, polygonal s ≡ n [MOD c] ∧ ¬r ≡ s [MOD c] := by
  have h₃ := (ht.of_dvd_right (by decide : 3 ∣ (6:ℕ))).symm
  obtain ⟨z,hz,h₁⟩ := Nat.chineseRemainder h₃ 0 1
  have hd : 3 ∣ z := Nat.dvd_of_mod_eq_zero hz
  obtain ⟨t,rfl⟩ := hd
  have hx : r ≤ t+r*c := (Nat.le_mul_of_pos_right r hc).trans (Nat.le_add_left _ _)
  let s := t+r*c-r
  have he : 3*(s+r) ≡ 1 [MOD c] := by
    unfold s
    rw [Nat.sub_add_cancel hx]
    exact ((show t+r*c ≡ t [MOD c] from Nat.add_mul_mod_self_right _ _ _).mul_left 3).trans h₁
  refine ⟨s,(odd_poly ht (Or.inr he)).trans hr,?_⟩
  intro h
  apply hs
  rw [show 6*r = 3*(r+r) by ring]
  exact ((h.add_right r).mul_left 3).trans he

/-- P induces an injection on residues at every power of three. -/
theorem ternary_unique {x y j : ℕ} (h : polygonal x ≡ polygonal y [MOD 3^j]) :
    x ≡ y [MOD 3^j] := by
  by_cases h0 : x+y=0
  · rw [show x = y by omega]
  let t := 3*(x+y)-1
  have ht : t+1 = 3*(x+y) := by unfold t; omega
  have he (u v : ℕ) (hu : t+1=3*(u+v)) :
      t*u = 2*polygonal u + 3*u*v := by
    nlinarith only [congrArg (fun z : ℕ => z*u) hu,twice_add u]
  have hc : Nat.Coprime (3^j) t := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    omega
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [he x y ht,he y x (by omega),Nat.mul_right_comm 3 y x]
  exact (h.mul_left _).add_right _

theorem lift_odd {n K c r Z : ℕ} (hc : 0 < c) (ho : Odd c) (hl : c ≤ K)
    (hr : polygonal r ≡ n [MOD c]) (hz : Supply n K Z) :
    ∃ X, Roots n K c X ∧ K+X ≡ r [MOD c] ∧ X ≡ Z [MOD 2*(2^(4*K)*3^(4*K))] := by
  obtain ⟨j,t,h₃,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' 3 (by decide)
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => h₃ (by rw [h]; exact dvd_zero _))
  have hd : t ∣ c := by rw [he]; exact dvd_mul_left _ _
  have h₂ := (Nat.coprime_two_left.mpr ho).symm.of_dvd_left hd
  have ht' : t.Coprime 6 :=
    h₂.mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm
  obtain ⟨X,hx,hxt,hxz⟩ := lift_root ht ht' (hr.of_dvd hd) hz
  have hroot : Roots n K c X := by
    intro a b limit
    have heq : c*(2^a*3^b) = t*(2^a*3^(j+b)) := by rw [he,pow_add]; ring
    rw [heq] at limit ⊢
    exact hx _ _ limit
  have hmod : polygonal (K+X) ≡ n [MOD c] := by
    simpa using (hroot 0 0 (by simpa using (show c ≤ 4*K by omega)))
  have hp : 3^j ∣ c := by rw [he]; exact dvd_mul_right _ _
  have h₁ := ternary_unique ((hmod.trans hr.symm).of_dvd hp)
  refine ⟨X,hroot,?_,hxz⟩
  rw [he]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.prime_three.coprime_pow_of_not_dvd h₃).symm).mp ⟨h₁,hxt⟩

theorem joint {K c B X Y : ℕ} (hc : 0 < c) (hl : c ≤ K) (hB : 67 ≤ B)
    (hu : 3^B ≤ K) (he : X ≡ Y [MOD c]) (ht : X ≡ Y [MOD 3^(4*K)]) :
    X ≡ Y [MOD c*3^B*3^126] := by
  obtain ⟨j,t,h₃,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' 3 (by decide)
  have ht' := he.of_dvd (show t ∣ c by rw [h]; exact dvd_mul_left _ _)
  have hl' : 3^j ≤ c := Nat.le_of_dvd hc (by rw [h]; exact dvd_mul_right _ _)
  have hs : j+B+126 ≤ 4*K := by
    have h₁ : j < 3^j := Nat.lt_pow_self (by decide)
    have h₂ : B < 3^B := Nat.lt_pow_self (by decide)
    omega
  rw [show c*3^B*3^126 = t*3^(j+B+126) by rw [h,pow_add,pow_add]; ring]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.prime_three.coprime_pow_of_not_dvd h₃)).mp ⟨ht',ht.of_dvd (pow_dvd_pow _ hs)⟩

end Factor
end PentagonalTail
