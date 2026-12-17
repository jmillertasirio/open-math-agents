import Collection

namespace DigitPairs

/-- Nonempty cyclic word in the same orientation as the upstream statement. -/
structure Block where
  units : Digit
  more : List Digit
  deriving DecidableEq

namespace Block

def word (u : Block) := u.units :: u.more

def den (u : Block) :=
  base u.word / Nat.gcd (base u.word) (Nat.gcd (value u.word) (cycleDiff u.word))

theorem cancel (u : Block) :
    ∃ g x y, Reduced (base u.word) (value u.word) (cycleDiff u.word) g u.den x y := by
  obtain ⟨g,q,x,y,H⟩ := reduce_fraction (base_properties u.units u.more).1
    (value u.word) (cycleDiff u.word)
  have hcop : q.Coprime (Nat.gcd x y) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hxy
    exact H.minimal p hp hd ⟨hxy.trans (Nat.gcd_dvd_left _ _),
      hxy.trans (Nat.gcd_dvd_right _ _)⟩
  have hw : base u.word = g*q := H.den
  have he : u.den = q := by
    rw [den, hw, H.num, H.diff, Nat.gcd_mul_left, Nat.gcd_mul_left,
      hcop.gcd_eq_one, mul_one, Nat.div_eq_of_eq_mul_right H.gpos rfl]
  rw [he]
  exact ⟨g,x,y,H⟩

theorem divides (u : Block) : u.den ∣ 10^u.word.length - 1 := by
  obtain ⟨g,x,y,H⟩ := u.cancel
  exact ⟨g,H.den.trans (Nat.mul_comm _ _)⟩

theorem realized (u : Block) : Realized u.den := by
  have hv : value u.word ≤ base u.word := value_bound _
  rcases hv.eq_or_lt with he|hx
  · have hc := (constant_cycle (show base u.word ∣ 9*value u.word by
      rw [he]; exact dvd_mul_left _ _)).2
    change cycleDiff u.word = 0 at hc
    have hb : 0 < base u.word := (base_properties u.units u.more).1
    left
    simp [den, he, hc, Nat.div_self hb]
  obtain ⟨g,x,y,H⟩ := u.cancel
  have hu : cycleDiff u.word ≤ base u.word := edge_bound _ _
  rcases hu.eq_or_lt with he|hy
  · left
    have h1 := he
    rw [H.diff, H.den] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left H.gpos h1
    have hc : u.den.Coprime x := Nat.coprime_of_dvd fun p hp hd hx' =>
      H.minimal p hp hd ⟨hx',h2.symm ▸ hd⟩
    have h3 : base u.word ∣ 11*value u.word := nines he
    rw [H.den,H.num,mul_left_comm 11 g] at h3
    exact hc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left H.gpos h3)
  have hc := (base_properties u.units u.more).2.2.of_dvd_left u.divides
  exact Or.inr ⟨x,10*y,H.pair hc ⟨u.units,u.more,rfl,rfl,rfl,hx,hy⟩⟩

theorem zero_edges (b : Digit) (l : List Digit) (h : readEdges edgeDifference b l = 0) :
    ∀ d ∈ l, d = b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [readEdges] at h
    have he := ih (by omega)
    have hh : l.headD b = b := by
      cases l with
      | nil => rfl
      | cons c t => exact he c (by simp)
    rw [hh] at h
    have ha : a = b := by
      apply Fin.ext
      unfold edgeDifference at h
      omega
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact ha
    exact he _ hmem

theorem constant_of_small (u : Block) (h : u.den ∣ 9) : ∀ d ∈ u.word, d = u.units := by
  obtain ⟨g,x,y,H⟩ := u.cancel
  have hn : base u.word ∣ 9*value u.word := by
    by_contra hh
    exact H.proper hh h
  exact zero_edges u.units u.word (constant_cycle hn).2

/-- Any finite collection with square joint denominator and at least one
nonconstant block has an individual width satisfying the alternative. -/
theorem widths {s : Finset Block} (hs : IsSquare (s.lcm den))
    (hv : ∃ u ∈ s, ∃ d ∈ u.word, d ≠ u.units) :
    ∃ u ∈ s, WidthAlternative u.word.length := by
  obtain ⟨v,hv,d,hd,hne⟩ := hv
  have hn : ¬ s.lcm den ∣ 9 :=
    fun h => hne (v.constant_of_small ((Finset.dvd_lcm hv).trans h) d hd)
  obtain ⟨p,hp,hu,⟨u,hm,he⟩,_⟩ := individual (fun w _ => w.realized) hs hn
  have hpow := he.trans u.divides
  refine ⟨u,hm,?_⟩
  by_cases heq : p = 56598313
  · subst p
    exact Or.inl (next_width (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hpow))
  exact Or.inr ⟨p,⟨hp,hu,heq⟩,hpow⟩

end Block

end DigitPairs
