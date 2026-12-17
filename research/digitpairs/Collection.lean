import Result

/-!
A joint obstruction for several, possibly different, cyclic blocks.
Only the least common multiple of the reduced denominators must be a
square. A single block with difference word all nines is allowed.
-/

namespace DigitPairs

open Finset

def Realized (q : ℕ) : Prop := q ∣ 11 ∨ ∃ x y, Pair q x y

theorem Realized.periods {q : ℕ} (h : Realized q) : Periods q := by
  rcases h with h11|⟨x,y,hp⟩
  · refine ⟨Nat.pos_of_dvd_of_pos h11 (by decide),
      (by decide : Nat.Coprime 11 10).of_dvd_left h11, ?_⟩
    intro k _ hs
    rcases (by decide : Nat.Prime 11).eq_one_or_self_of_dvd q h11 with hq | hq
    · rw [hq]; exact one_dvd _
    exact hs q (by rw [hq]; decide) (dvd_refl _)
  exact hp.periods

theorem Realized.contains {q : ℕ} (h : Realized q) (h2 : 487^2 ∣ q) :
    ∃ x y, Pair q x y :=
  h.resolve_left fun hd => (by decide : ¬ 487^2 ∣ 11) (h2.trans hd)

variable {α : Type} {s : Finset α} {f : α → ℕ}

/-- A prime power in a finite lcm comes from one of its members. -/
theorem one_member {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hne : s.lcm f ≠ 0) (hd : p^k ∣ s.lcm f) : ∃ x ∈ s, p^k ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at hd
    have h1 := (dvd_pow_self p hk.ne').trans hd
    exact (hp.not_dvd_one h1).elim
  | @insert x s _ ih =>
    have hz := lcm_ne_zero_iff.mp hne
    have hu : f x ≠ 0 := hz x (mem_insert_self ..)
    have hv : s.lcm f ≠ 0 :=
      lcm_ne_zero_iff.mpr fun y hy => hz y (mem_insert_of_mem hy)
    rw [hp.pow_dvd_iff_le_factorization hne, lcm_insert] at hd
    change k ≤ (Nat.lcm (f x) (s.lcm f)).factorization p at hd
    rw [Nat.factorization_lcm hu hv, Finsupp.sup_apply] at hd
    rcases le_max_iff.mp hd with h | h
    · exact ⟨x, mem_insert_self .., (hp.pow_dvd_iff_le_factorization hu).mpr h⟩
    obtain ⟨y, hy, hy'⟩ := ih hv ((hp.pow_dvd_iff_le_factorization hv).mpr h)
    exact ⟨y, mem_insert_of_mem hy, hy'⟩

theorem aggregate (h : ∀ x ∈ s, Realized (f x)) : Periods (s.lcm f) := by
  have h0 : s.lcm f ≠ 0 := lcm_ne_zero_iff.mpr fun x hx => (h x hx).periods.positive.ne'
  refine ⟨Nat.pos_of_ne_zero h0, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hd
    obtain ⟨x,hx,hp'⟩ := one_member hp (k := 1) (by decide) h0 (by simpa)
    rw [pow_one] at hp'
    exact hp.coprime_iff_not_dvd.mp ((h x hx).periods.decimal.of_dvd_left hp')
  · intro k hk hs
    apply Finset.lcm_dvd
    intro x hx
    apply (h x hx).periods.radical hk
    intro p hp hd
    exact hs p hp (hd.trans (dvd_lcm hx))

theorem joint (h : ∀ x ∈ s, Realized (f x)) (hs : IsSquare (s.lcm f))
    (h9 : ¬ s.lcm f ∣ 9) : Joint (s.lcm f) := by
  have hq := aggregate h
  refine ⟨hq, hs, h9, ?_⟩
  intro hd
  obtain ⟨x, hx, h2⟩ := one_member (by norm_num : Nat.Prime 487)
    (by decide : 0 < 2) hq.positive.ne' hd
  obtain ⟨u,v,hp⟩ := (h x hx).contains h2
  exact ⟨f x,u,v,dvd_lcm hx,h2,hp⟩

/-- The exceptional prime square already occurs in a single denominator. -/
theorem individual (h : ∀ x ∈ s, Realized (f x)) (hs : IsSquare (s.lcm f))
    (h9 : ¬ s.lcm f ∣ 9) :
    ∃ p, Wieferich10 p ∧ 487 < p ∧ (∃ x ∈ s, p^2 ∣ f x) ∧
      ∀ q : ℕ, q.Prime → q ∣ s.lcm f → q ≤ p := by
  have hj := joint h hs h9
  obtain ⟨p,hp,hu,hd,hm⟩ := hj.large
  exact ⟨p,hp,hu,one_member hp.1 (by decide : 0 < 2) hj.positive.ne' hd,hm⟩

end DigitPairs
