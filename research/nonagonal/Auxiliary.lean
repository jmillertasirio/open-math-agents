import Binary

/-!
Part of the primitive representation proof for 840n+599.
Adapted from my research/ordinary/Seed.lean and the A287616 proofs
listed there, under Apache-2.0. See README.md for credits.
-/

namespace Nona

namespace NonaRationalPrimes

open scoped NumberTheorySymbols

theorem square_cast_of_coprime {a b n : ℕ} (hab : a.Coprime b)
    (ha : IsSquare (n : ZMod a)) (hb : IsSquare (n : ZMod b)) :
    IsSquare (n : ZMod (a * b)) := by
  obtain ⟨x, hx⟩ := ha.exists_sq
  obtain ⟨y, hy⟩ := hb.exists_sq
  let f := ZMod.chineseRemainder hab
  refine (isSquare_iff_exists_sq _).mpr ⟨f.symm (x, y), f.injective ?_⟩
  rw [map_pow, RingEquiv.apply_symm_apply, map_natCast]
  exact Prod.ext hx hy

theorem prime_with_required_residue {m : ℕ} (hm : 0 < m)
    (hm4 : (4 : ℕ).Coprime m) (hm7 : (7 : ℕ).Coprime m) :
    ∃ p : ℕ, max 7 m < p ∧ p.Prime ∧ p % 4 = 1 ∧ (p : ZMod m) = -7 := by
  let : NeZero m := ⟨hm.ne'⟩
  let r := (-7 : ZMod m).val
  have hr : (r : ZMod m) = -7 := ZMod.natCast_zmod_val _
  let s := Nat.chineseRemainder hm4 1 r
  have hs4 : ((s : ℕ) : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.1
  have hsm : ((s : ℕ) : ZMod m) = -7 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.2).trans hr
  have hs4' : (s : ℕ).Coprime 4 := (ZMod.isUnit_iff_coprime _ _).mp (hs4 ▸ isUnit_one)
  have h7 : IsUnit (-(7 : ZMod m)) := ((ZMod.isUnit_iff_coprime 7 m).mpr hm7).neg
  have hsm' : (s : ℕ).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hsm ▸ h7)
  obtain ⟨p, hp, hprime, hps⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 7 m) (q := 4 * m) (a := s)
      (by positivity) (hs4'.mul_right hsm')
  have hps' := (Nat.modEq_and_modEq_iff_modEq_mul hm4).mpr hps
  refine ⟨p, hp, hprime, ?_, ?_⟩
  · have hh := hps'.1.trans s.property.1
    exact hh
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hps'.2).trans hsm
theorem rational (n : ℕ) :
    ∃ a b c : ℚ, 7*a^2 + 7*b^2 + c^2 = 840*n+599 := by
  let m : ℕ := 840*n+599
  have hm : 0 < m := by dsimp [m]; omega
  have hm28 : m % 28 = 11 := by dsimp [m]; omega
  have h4 : (4:ℕ).Coprime m := by
    rw [Nat.Coprime, Nat.gcd_rec 4, show m%4=3 by omega]
    decide
  have h7 : (7:ℕ).Coprime m := by
    rw [Nat.Coprime, Nat.gcd_rec 7, show m%7=4 by omega]
    decide
  obtain ⟨p,hp,pr,hp4,hpm⟩ := prime_with_required_residue hm h4 h7
  let : Fact p.Prime := ⟨pr⟩
  have h7p : (7:ℕ).Coprime p := by
    apply (pr.coprime_iff_not_dvd.mpr ?_).symm
    intro e
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left 7 m) hp)) (Nat.le_of_dvd (by decide) e)
  have hpm' : p.Coprime m := by
    apply pr.coprime_iff_not_dvd.mpr
    intro e
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right 7 m) hp)) (Nat.le_of_dvd hm e)
  have sq : Squarefree (1*(7*p)) := by
    rw [one_mul,Nat.squarefree_mul h7p]
    exact ⟨(by decide : Nat.Prime 7).squarefree,pr.squarefree⟩
  have hm7 : IsSquare (m : ZMod 7) := by
    have h : (m : ZMod 7) = 4 := (ZMod.natCast_eq_natCast_iff m 4 7).mpr (by
      change m%7=4
      omega)
    exact ⟨2,h.trans (by decide)⟩
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hj : J((-7 : ℤ) | m) = 1 := by
    rw [jacobiSym.mod_right (-7) odd]
    change J((-7 : ℤ) | m%28) = 1
    rw [hm28]
    norm_num
  have hp': (p : ℤ) % (m : ℤ) = -7 % (m : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    simpa using hpm
  have j : J((m : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd hp4, jacobiSym.mod_left' hp']
    exact hj
  have hmp : IsSquare (m : ZMod p) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one j
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  obtain ⟨c,t,ct⟩ := LegendreMinkowskiAssembly.binary_representation_of_residues
    (a:=1) (b:=7*p) (c:=m) (by decide) (Nat.mul_pos (by decide) pr.pos) hm
    (by simp) (by simp) (h7.mul_left hpm') sq (by have := pr.pos; omega)
    (by exact ⟨0,Subsingleton.elim _ _⟩)
    (by rw [Nat.cast_one,one_mul]; exact square_cast_of_coprime h7p hm7 hmp)
    (by rw [Nat.cast_mul,hpm]; exact ⟨7,by push_cast; ring⟩)
  refine ⟨x*t,y*t,c,?_⟩
  have h' : (x:ℚ)^2+(y:ℚ)^2=p := by exact_mod_cast h
  dsimp [m] at ct
  push_cast at ct
  linear_combination 7*t^2*h' + ct

end NonaRationalPrimes

end Nona
