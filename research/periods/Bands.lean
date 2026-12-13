import Sound

/-!
# Finite versions of the two band estimates

This optional check certifies both of the stronger estimates used in
the reduction. It can use the same checked table as the original goal.
-/

open Finset OMA.MarkedBorders
namespace PeriodCertificate

def largeBand (F : ℕ → Finset ℕ → ℤ) (n : ℕ) :=
  (∑ m ∈ range ((n+1)/2), F m ∅) +
    ∑ d ∈ Ioc (n/4) (n/2), F (d+n%d) {n%d}

def smallBand (F : ℕ → Finset ℕ → ℤ) (n : ℕ) :=
  ∑ d ∈ Icc 1 (n/6), M (n/2/d) * F (d+n%d) {n%d}

def pair (t : Table) (n : ℕ) : Option (ℤ × ℤ) :=
  match get t n 0, total (term t n 0) 1 (n/6) with
  | some v, some r => some (v-r,r)
  | _, _ => none

def checkBands (t : Table) (n : ℕ) : Bool :=
  match pair t n, pair t (n+1), pair t (n+12), pair t (n+13), get t ((n+12)/4) 0 with
  | some a, some b, some c, some d, some w =>
    decide (w < 2 * (d.1 - c.1 - (b.1 - a.1))) &&
    decide (-w ≤ 2 * (d.2 - c.2 - (b.2 - a.2)))
  | _, _, _, _, _ => false

variable {F : ℕ → Finset ℕ → ℤ} {t : Table} {N : ℕ}

theorem pair_sound (rules : Rules F) (w : GoodWeights t N)
    (tests : rows t N 0 t.size = true) {n : ℕ} (lo : 0 < n) (hi : n ≤ N)
    {x : ℤ × ℤ} (e : pair t n = some x) :
    x = (largeBand F n, smallBand F n) := by
  unfold pair at e
  split at e
  · rename_i v r ev er
    have hv := get_sound rules w tests (by simp) ev
    have hr : r = smallBand F n := by
      unfold smallBand
      rw [← oneIco]
      refine total_sound _ ?_ er
      intro d hd hu y hy
      have ok : CorrectBelow t F n := fun m b z _ _ => fetch_sound rules w tests m b z
      have val := term_sound rules w ok hi (b := 0) (by simpa) hd (by omega) hy
      rw [marks_zero] at val
      have he : F (n-d) (insert (n-2*d) ∅) = F (d+n%d) {n%d} :=
        (rules.2.2.1 n d ∅ hd (by omega) (by simp)).symm.trans
          (jump F rules.2.2.1 d hd ∅ (by simp) n (by omega))
      rw [he] at val
      exact val
    have parts : F n ∅ = largeBand F n + smallBand F n := bands F rules n lo
    rw [marks_zero,parts] at hv
    exact (Option.some.inj e).symm.trans (by rw [hv,hr,add_sub_cancel_right])
  · contradiction

def Margins (limit : ℕ) : Prop :=
  ∀ F : ℕ → Finset ℕ → ℤ, Rules F →
    let D := largeBand F
    let R := smallBand F
    ∀ n : ℕ, 1 ≤ n → n ≤ limit →
      F ((n+12)/4) ∅ < 2 * (D (n+13) - D (n+12) - (D (n+1) - D n)) ∧
      -F ((n+12)/4) ∅ ≤ 2 * (R (n+13) - R (n+12) - (R (n+1) - R n))

theorem verifiedBands (w : testWeights t N = true) (tests : rows t N 0 t.size = true)
    {limit : ℕ} (lim : limit+13 ≤ N) (checks : block (checkBands t) 1 limit = true) :
    Margins limit := by
  intro G rules D R n lo hi
  have test := (block_iff _ _ _).mp checks n lo (by omega)
  have wt := weights_sound w
  unfold checkBands at test
  split at test
  · rename_i a b c d u ea eb ec ed eu
    have pa := pair_sound rules wt tests (n := n) (by omega) (by omega) ea
    have pb := pair_sound rules wt tests (n := n+1) (by omega) (by omega) eb
    have pc := pair_sound rules wt tests (n := n+12) (by omega) (by omega) ec
    have pd := pair_sound rules wt tests (n := n+13) (by omega) (by omega) ed
    have pu := get_sound rules wt tests (by simp) eu
    rw [pa,pb,pc,pd,pu,marks_zero,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    exact test
  · contradiction

theorem chain {f : ℕ → Bool} {i l j : ℕ} (x : block f i l = true)
    (y : block f (i+l) j = true) : block f i (l+j) = true := by
  apply (block_iff _ _ _).mpr
  intro n lo hi
  rcases lt_or_ge n (i+l) with h|h
  · exact (block_iff _ _ _).mp x n lo h
  · exact (block_iff _ _ _).mp y n h (by omega)

end PeriodCertificate
