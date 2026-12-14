import AllSixth
import AllNinth
import ExceptNine
import AllTableSix
import AllTableEight

/-!
# Restoring squares in both rows
-/

namespace Lifts.Pent

def smooth (b : Bool) : ℕ := if b then 210 else 30

def covers (b : Bool) (L : List Entry) : Bool :=
  (List.range 1001).all fun a =>
    if 2≤a ∧ a.Coprime (smooth b) then
      (b && decide (a=11 ∨ a=17 ∨ a=29)) || L.any (fun e => decide (a%e.p=0))
    else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem coverage6 : covers false Sixth.table=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem coverage9 : covers true Ninth.table=true := by decide +kernel

theorem cop (b : Bool) (n : ℕ) : (N b n).Coprime (smooth b) := by
  cases b
  · change (120*n+47).Coprime 30
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show (120*n+47)%30=17 by omega]
    decide
  change (840*n+599).Coprime 210
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
    show (840*n+599)%210=179 by omega]
  decide

theorem lifts {n a : ℕ} {b : Bool} {L : List Entry} (tests : L.all (pass b)=true)
    (cov : covers b L=true) (lo : 2≤a) (hi : a≤1000) (div : a^2 ∣ N b n) :
    Goal b n := by
  have g : a.Coprime (smooth b) :=
    Nat.Coprime.of_dvd_left ((dvd_pow_self a (by decide : 2≠0)).trans div) (cop b n)
  have h := List.all_eq_true.mp cov a (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro lo g),Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨rfl,h⟩|h
  · obtain ⟨t,pt⟩ := initial div
    rcases h with rfl|rfl|rfl
    · exact Rare.solve11 pt
    · exact Rare.solve17 pt
    · exact Rare.solve29 pt
  obtain ⟨e,he,d⟩ := List.any_eq_true.mp h
  have z : e.p ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true d)
  obtain ⟨t,pt⟩ := initial ((pow_dvd_pow_of_dvd z 2).trans div)
  exact solve pt (List.all_eq_true.mp tests e he)

theorem sun_756 {n a : ℕ} (lo : 2≤a) (hi : a≤1000) (div : a^2 ∣ 120*n+47) :
    OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  convert (lifts (n:=n) Sixth.tests coverage6 lo hi div)

theorem sun_759 {n a : ℕ} (lo : 2≤a) (hi : a≤1000) (div : a^2 ∣ 840*n+599) :
    OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  convert (lifts (n:=n) Ninth.tests coverage9 lo hi div)

end Lifts.Pent

/-
# Square divisors of the shifted targets

Neither result imposes an upper bound on n. In both, a is allowed to
be composite and the cofactor can have arbitrary common factors with a.
-/

namespace Lifts

theorem sun_767 {a n : ℕ} (lo : a=11 ∨ 17≤a) (hi : a≤1000)
    (h : a^2 ∣ 40*n+23) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 :=
  Six.convert (Six.criterion Six.tests Six.coverage lo hi h)

theorem sun_789 {a n : ℕ} (lo : 29≤a) (hi : a≤1000)
    (h : a^2 ∣ 210*n+211) : OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  Eight.convert (Eight.criterion Eight.tests Eight.coverage lo hi h)

end Lifts
