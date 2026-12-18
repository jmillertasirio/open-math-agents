import Finiteness

namespace ThreePrimes
open PracticalPolygonal OMA.S_oeis_a373634

variable {p q r a b : ℕ} {s : Triple} {f : Curve}

theorem Curve.root (ha : p ∣ f.A) (hc : p.Coprime f.B) (hp : 0 < p) (a n : ℕ) :
    ∃ u, f.val u ≡ n [MOD p^a] := by
  let M := p^a
  have hm : 0 < M := pow_pos hp a
  let F := fun x : Fin M => (⟨f.val x.val % M,Nat.mod_lt _ hm⟩ : Fin M)
  have inj : Function.Injective F := by
    intro x y h
    have he : f.val x.val ≡ f.val y.val [MOD M] := congrArg Fin.val h
    by_cases h0 : x.val+y.val = 0
    · exact Fin.ext (by omega)
    let z := f.A*(x.val+y.val)-f.B
    have hz : z+f.B = f.A*(x.val+y.val) :=
      Nat.sub_add_cancel (f.strict.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hcop : p.Coprime z := by
      apply Nat.coprime_of_dvd
      intro t ht hd hd'
      have hd'' : t ∣ z+f.B := hz.symm ▸ dvd_mul_of_dvd_left (hd.trans ha) _
      exact ht.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) ((Nat.dvd_add_right hd').mp hd'')
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ x.isLt y.isLt
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left a).gcd_eq_one
    have hx : z*x.val = f.val x.val + f.A*x.val*y.val := by
      nlinarith only [f.identity x.val,congrArg (· * x.val) hz]
    have hy : z*y.val = f.val y.val + f.A*x.val*y.val := by
      nlinarith only [f.identity y.val,congrArg (· * y.val) hz]
    rw [hx,hy]
    exact he.add_right _
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj (⟨n%M,Nat.mod_lt _ hm⟩ : Fin M)
  exact ⟨u.val,congrArg Fin.val hu⟩

theorem binary (hs : s.p = 2) (ha : s.p ∣ f.A) (hc : s.p.Coprime f.B) :
    Eligible s 1 f := by
  refine ⟨by decide,?_,?_⟩
  · intro a; rw [one_mul,hs]; exact practical_two_pow _
  intro a n
  rw [one_mul]
  exact Curve.root ha hc s.hp.pos a n

theorem binary_tail (law : LocalLaw s.base) (hs : s.p = 2)
    (ha : s.base ∣ f.A) (hc : s.base.Coprime f.B) :
    ∃ T, ∀ n ≥ T, f.represented n := by
  obtain ⟨T,hT⟩ := eventual law (binary hs (s.dp.trans ha) (hc.of_dvd_left s.dp))
  refine ⟨T,?_⟩
  intro n hn
  apply hT n hn
  intro a
  rw [one_mul]
  exact Curve.root ha hc s.pos a n

theorem parity_root (ha : f.B+1 = f.A) (n : ℕ) : ∃ u, f.val u ≡ n [MOD 2] := by
  have he : f.val (n%2) = n%2 := by
    have := Nat.mod_lt n (by decide : 0 < 2)
    rcases (by omega : n%2 = 0 ∨ n%2 = 1) with h|h <;> simp [h,Curve.val,← ha]
  exact ⟨n%2,by rw [he]; exact Nat.mod_mod _ _⟩

theorem double_root (ha : f.B+1 = f.A) (hd : p ∣ f.A) (hc : Nat.Coprime 2 p)
    (hp : 0 < p) (a n : ℕ) : ∃ u, f.val u ≡ n [MOD 2*p^a] := by
  have hb : p.Coprime f.B := by
    apply Nat.coprime_of_dvd
    intro t ht hd' h
    exact ht.not_dvd_one ((Nat.dvd_add_right h).mp (ha.symm ▸ hd'.trans hd))
  obtain ⟨x,hx⟩ := parity_root ha n
  obtain ⟨y,hy⟩ := Curve.root hd hb hp a n
  obtain ⟨u,_,hu⟩ := lift_congruence f.val f.compat _ _ _ _ _ (by decide) (pow_pos hp a)
    (hc.pow_right a) hx hy
  exact ⟨u,hu⟩

theorem ternary_tail (law : LocalLaw s.base) (hs : s.p = 3)
    (ha : s.base ∣ f.A) (hc : Nat.Coprime 2 s.base) (he : f.B+1 = f.A) :
    ∃ T, ∀ n ≥ T, f.represented n := by
  have hw : Eligible s 2 f := by
    refine ⟨by decide,?_,double_root he (s.dp.trans ha) (hc.of_dvd_right s.dp) s.hp.pos⟩
    intro a
    rw [hs]
    induction a with
    | zero => simpa using practical_two_pow 1
    | succ a ih =>
      have h : 2 ≤ 2*3^a := Nat.le_mul_of_pos_right _ (by positivity)
      have h' : 2*3^a ≤ ∑ i ∈ (2*3^a).divisors, i :=
        Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self _ ih.1.ne')
      rw [pow_succ,← mul_assoc]
      exact practical_mul ih (by decide) (by omega)
  obtain ⟨T,hT⟩ := eventual law hw
  exact ⟨T,fun n hn => hT n hn (fun a => double_root he ha hc s.pos a n)⟩

end ThreePrimes
