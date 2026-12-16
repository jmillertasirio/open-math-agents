import Trail
import Mark

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- The exceptional starts carry separate exact path proofs. Other
positions need only a rejection or any one split below the ceiling. -/
def border (n : ℕ) (stops : List ℕ) (k bits : ℕ) : Bool :=
  let p := n-2*k-2
  if bits = 0 then stops.contains p else
  if bits%2 = 1 then bad p (bits/2) else
  let a := bits/2%65536
  decide (a ≤ k) &&
    packed (n-4*a) (bits/131072%maskCode) &&
    packed (n-2-4*(k-a)) (bits/131072/maskCode)

lemma border_ok {n t p k bits : ℕ} {stops : List ℕ} (hp : IsPractical p) (e : p+2*k+2 = n)
    (paths : ∀ q ∈ stops, Visits q t) (ok : border n stops k bits) :
    h p ≤ n ∨ Visits p t := by
  have eq : n-2*k-2 = p := by omega
  unfold border at ok
  simp only [eq] at ok
  split at ok
  · exact Or.inr (paths _ (by simpa using ok))
  split at ok
  · exact (failure ok hp).elim
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  left
  refine Split.bound ?_ e
  exact ⟨_,_,Nat.add_sub_of_le ok.1.1,packed_ok ok.1.2,packed_ok ok.2⟩

lemma visit_step {p q t : ℕ} (e : h p = q) (v : Visits q t) : Visits p t :=
  (advance p).trans (e.symm ▸ v)

/-- Every practical start stays at or below n until it reaches one of
the verified paths. Strict increase makes the descent finite. -/
theorem all_paths {n t D : ℕ} {stops : List ℕ}
    (large : 2 ≤ n) (ev : 2 ∣ n) (last_path : Visits n t)
    (paths : ∀ q ∈ stops, Visits q t) (near : Rows (border n stops) 0 D)
    (far : Covered n D (n/4)) : ∀ p ≤ n, IsPractical p → Visits p t := by
  have next (p : ℕ) (lt : p < n) (hp : IsPractical p) :
      h p ≤ n ∨ Visits p t := by
    by_cases half : 2*p ≤ n
    · exact Or.inl ((step hp).2.2.trans half)
    have ep := even hp (by omega)
    let k := (n-p)/2-1
    have eq : p+2*k+2 = n := by unfold k; omega
    by_cases l : k < D
    · obtain ⟨b,hb⟩ := near k (by omega) l
      exact border_ok hp eq paths hb
    exact Or.inl ((far k (by omega) (by omega)).bound eq)
  suffices ind : ∀ d p, n ≤ p+d → p ≤ n → IsPractical p → Visits p t from
    fun p h => ind n p (by omega) h
  intro d
  induction d with
  | zero =>
    intro p l h _
    exact (show n = p by omega) ▸ last_path
  | succ d ih =>
    intro p l h hp
    rcases eq_or_lt_of_le h with rfl|lt
    · exact last_path
    rcases next p lt hp with le|done
    · obtain ⟨gt,pr,_⟩ := step hp
      exact (advance p).trans (ih _ (by omega) le pr)
    exact done

end Cert

end PracticalTree
