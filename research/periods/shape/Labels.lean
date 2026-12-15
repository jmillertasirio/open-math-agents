import Template

/-!
# Assigning the old prefix lengths independently

The inverse to relabelling reads off the index of each reach. Restrict
assignments to the allowed ones to get the fibre over a template.
-/

namespace Gaps
namespace Script
open Finset

abbrev Labels (f m : ℕ) := Fin f → Fin (m+1)

variable {f m d i : ℕ} {l : List ℕ} {s t : Script}

def val (x : Labels f m) (i : ℕ) : ℕ :=
  if h : i < f then (x ⟨i,h⟩).val else 0

theorem value (x : Labels f m) (h : i < f) :
    val x i = (x ⟨i,h⟩).val := dif_pos h

theorem bound (x : Labels f m) (i : ℕ) (h : i < f) : val x i ≤ m := by
  rw [value x h]
  exact Nat.le_of_lt_succ (x ⟨i,h⟩).isLt

instance (E : Finset ℕ) (u : ℕ → ℕ) : Decidable (Avoid E u) := by
  unfold Avoid
  infer_instance

theorem label_mem (h : t ∈ templates d) (x : Labels t.marks l.length) :
    t.rename (val x) ∈ plans d l.length ↔ Avoid t.links (val x) := by
  obtain ⟨b,c,e⟩ := mem_templates.mp h
  rw [mem_plans,allowed_labels,same_core]
  exact ⟨fun w => w.2.1,fun a => ⟨fit_labels b (bound x),a,c,e⟩⟩

theorem label_inj (x y : Labels t.marks m) (h : t.rename (val x) = t.rename (val y)) :
    x = y := by
  funext i
  apply Fin.ext
  have w := congrArg (fun r => entry r i.val) h
  change (t.rename (val x)).entry i.val = (t.rename (val y)).entry i.val at w
  rwa [recover_label t _ i.isLt,recover_label t _ i.isLt,value x i.isLt,value y i.isLt] at w

theorem label_surj (fit : s.Fit l) (e : s.erase = t) :
    ∃ x : Labels t.marks l.length, t.rename (val x) = s := by
  have h : t.marks = s.marks := by rw [← e,erase,mark_count]
  let x : Labels t.marks l.length := fun i =>
    ⟨s.entry i.val,Nat.lt_succ_of_le (valid_entry fit (by rw [← h];exact i.isLt))⟩
  have eq : ∀ i < s.marks, val x i = s.entry i := by
    intro i a
    rw [value x (h.symm ▸ a : i < t.marks)]
  refine ⟨x,?_⟩
  have w : t.rename (val x) = s.rename (val x) := by
    generalize val x = y
    rw [← e,erase,replaced]
  exact w.trans ((restricted s eq).trans (restore s))

theorem label_fibre {M : Type*} [AddCommMonoid M] (l : List ℕ) (h : t ∈ templates d)
    (g : Script → M) :
    ∑ s ∈ plans d l.length with s.erase = t, g s =
      ∑ x : Labels t.marks l.length with Avoid t.links (val x), g (t.rename (val x)) := by
  symm
  apply sum_bij (fun x _ => t.rename (val x))
  · intro x a
    refine mem_filter.mpr ⟨(label_mem h x).mpr (mem_filter.mp a).2,?_⟩
    rw [erase,replaced]
    exact erase_empty (mem_templates.mp h).1
  · intro x _ y _ e
    exact label_inj x y e
  · intro s a
    obtain ⟨r,w⟩ := mem_filter.mp a
    obtain ⟨x,rfl⟩ := label_surj (mem_plans.mp r).1 w
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(label_mem h x).mp r⟩,rfl⟩
  · intros
    rfl

theorem label_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (l : List ℕ) (g : Script → M) :
    ∑ s ∈ plans d l.length, g s =
      ∑ t ∈ templates d,
        ∑ x : Labels t.marks l.length with Avoid t.links (val x), g (t.rename (val x)) := by
  rw [← sum_fiberwise_of_maps_to (g := erase) (fun _ h => maps (l := l) h) g]
  exact sum_congr rfl (fun _ h => label_fibre l h g)

end Script
end Gaps
