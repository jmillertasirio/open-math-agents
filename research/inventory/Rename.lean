import Growth

/-!
A permutation of the initial label has no effect on the counts until
one of the moved values is reported as a count.
-/

namespace Inventory

open Finset

variable {p q b x : ℕ} (e : Equiv.Perm ℕ)

theorem singleton_present (p i : ℕ) : p ∈ S [p] i :=
  monoS (Nat.zero_le i) (by simp [S, run])

theorem singleton_ne (p i : ℕ) : (S [p] i).Nonempty := ⟨p, singleton_present p i⟩

theorem singleton_max (p i : ℕ) : i < M [p] i := by
  have h := age (singleton_present p 0) (Nat.zero_le i)
  have he : C [p] 0 p = 1 := by simp [C, run]
  have := bound [p] i p
  omega

theorem perm_support (h : ∀ y, C [e p] b (e y) = C [p] b y) :
    S [e p] b = (S [p] b).image e := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [active, h, ← active]
  simp

theorem perm_hits (h : ∀ y, C [e p] b (e y) = C [p] b y)
    (fix : ∀ z ≤ M [p] b, e z = z) :
    hits [e p] b (e x) = (hits [p] b x).image e := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [hits, mem_filter, active, h, ← active]
  have he : C [p] b w = e x ↔ C [p] b w = x := by
    calc
      _ ↔ e (C [p] b w) = e x := by rw [fix _ (bound ..)]
      _ ↔ _ := e.injective.eq_iff
  simp [hits, he]

theorem perm_counts (p b : ℕ)
    (fix : ∀ i < b, ∀ z ≤ M [p] i, e z = z) :
    ∀ x, C [e p] b (e x) = C [p] b x := by
  induction b with
  | zero => intro x; simp [C, run, List.count_cons]
  | succ i ih =>
    intro x
    have h := ih (fun j hj => fix j (by omega))
    have hx : e x ∈ S [e p] i ↔ x ∈ S [p] i := by rw [active, active, h]
    rw [step, step, h, perm_hits e h (fix i (by omega)), card_image_of_injective _ e.injective]
    simp only [hx]

theorem perm_size (p b : ℕ)
    (fix : ∀ i < b, ∀ z ≤ M [p] i, e z = z) :
    N [e p] b = N [p] b := by
  rw [N, perm_support e (perm_counts e p b fix), card_image_of_injective _ e.injective, N]

set_option maxHeartbeats 800000 in
theorem large_seed (hq : 12 ≤ q) : N [q] 7 = 11 := by
  have init : M [12] 6 = 11 ∧ N [12] 7 = 11 := by decide +kernel
  have mono : StrictMono (M [12]) := strictMono_nat_of_lt_succ fun i =>
    increase (singleton_ne 12 i)
  have eq := perm_size (Equiv.swap 12 q) 12 7 (by
    intro i hi z hz
    have hl : z ≤ 11 := (hz.trans (mono.monotone (show i ≤ 6 by omega))).trans init.1.le
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  rw [Equiv.swap_apply_left] at eq
  exact eq.trans init.2

end Inventory
