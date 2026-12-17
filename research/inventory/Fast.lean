import Span

/-!
A single maximum means the newborn starts with count one. While this
continues, row one climbs by at least two every stage. The two-sided
count in `cover` imposes a quadratic upper bound on this interval.
-/

namespace Inventory

open Finset

variable {s : List ℕ} {a b i x : ℕ}

namespace Span

theorem double (h : Span s a b) (solo : ∀ j, a ≤ j → j < b → Solo s j)
    (hai : a ≤ i) (hib : i ≤ b) : 2*(i-a)+1 ≤ C s (i+1) 1 := by
  induction i, hai using Nat.le_induction with
  | base =>
    have := (active ..).mp h.ready.succ.one
    omega
  | succ i hi ih =>
    have := ih (by omega)
    have := h.solo_rise hi (solo i hi hib)
    change 2*(i+1-a)+1 ≤ C s (i+2) 1
    omega

theorem few_misses (h : Span s a b) (hm : M s a < 2*N s a)
    (solo : ∀ j, a ≤ j → j < b → Solo s j)
    (hab : a + N s a + 3 ≤ b) (hx : x ∈ S s (a+1)) :
    N s b - (visitors s b x).card ≤ 5*N s a + 4 := by
  let i := b - N s a - 3
  have hlin := h.linear (show a ≤ b by omega) le_rfl
  have hai : a ≤ i := by unfold i; omega
  have h1 := h.double solo hai (by unfold i; omega)
  have h2 : C s (i+1) 1 ≤ C s b x :=
    catch_up hx (h.ready.later (show a ≤ i+1 by omega)).one (by unfold i; omega)
  have h3 := cap (s := s) (show a ≤ b by omega) x
  have h4 := bound s a x
  unfold i at *
  omega

theorem fast (h : Span s a b) (hm : M s a < 2*N s a)
    (solo : ∀ j, a ≤ j → j < b → Solo s j) : b ≤ a + 6*(N s a+1)^2 := by
  by_cases hab : a + N s a + 3 ≤ b
  · have hab' : a < b := by omega
    have lin := h.linear hab'.le le_rfl
    have small : ∀ x ∈ S s (a+1), x < N s a + N s a := by
      intro x hx
      rw [h.only le_rfl hab', mem_insert] at hx
      rcases hx with e|ho
      · omega
      · have := h.ready.below x ho; omega
    have z := cover h.ready hab'.le (u := N s a) (by omega) h.ready.stepN small
    have few : (∑ x ∈ S s (a+1), (N s b - (visitors s b x).card)) ≤
        (N s a+1)*(5*N s a+4) := by
      calc
        _ ≤ ∑ _ ∈ S s (a+1), (5*N s a+4) :=
          sum_le_sum fun _ hx => h.few_misses hm solo hab hx
        _ = _ := by
          rw [sum_const, smul_eq_mul, ← N, h.unit _ le_rfl hab']
    have hl : b - a = N s b - N s a := by omega
    rw [← hl] at z
    nlinarith [Nat.sub_add_cancel hab'.le]
  · nlinarith

/-- A sufficiently long span must eventually have a tie for the maximum. -/
theorem tie (h : Span s a b) (hm : M s a < 2*N s a)
    (long : a + 6*(N s a+1)^2 < b) :
    ∃ i, a ≤ i ∧ i ≤ a + 6*(N s a+1)^2 ∧ ¬ Solo s i := by
  by_contra! hn
  let stop := a + 6*(N s a+1)^2 + 1
  have bound := (h.part le_rfl (show stop ≤ b from long)).fast hm
    (fun i hi hs => hn i hi (by unfold stop at hs; omega))
  unfold stop at bound
  omega

end Span

end Inventory
