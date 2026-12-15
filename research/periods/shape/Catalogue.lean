import Contributions

/-!
# An exact finite domain for summing over nonempty lists

Truncate the step, old length and offset separately. The resulting
domain covers every nonempty legal list through the cutoff. Larger
lists in it will give zero in all the required coefficients.
-/

namespace Gaps
namespace Borders
open Finset Script

abbrev Record := Σ _ : ℕ, Σ _ : List ℕ, Σ _ : ℕ, Script

def records (b : ℕ) : Finset Record :=
  (Icc 1 b).sigma fun d => (tails b).sigma fun l =>
    (range b).sigma fun _ => plans d l.length

def grow (a : Record) := (a.2.2.2.lift a.2.1).eval a.2.2.1

variable {b d q : ℕ} {l : List ℕ} {s : Script}

theorem record_mem :
    (⟨d,l,q,s⟩ : Record) ∈ records b ↔
      d ∈ Icc 1 b ∧ l ∈ tails b ∧ q < b ∧ s ∈ plans d l.length := by
  simp only [records,mem_sigma,mem_range]

theorem valid_record (h : (⟨d,l,q,s⟩ : Record) ∈ records b) :
    (s.lift l).Accepted ∧ (s.lift l).step = d ∧ s.Fit l := by
  obtain ⟨_,a,_,e⟩ := record_mem.mp h
  obtain ⟨f,u,v,t⟩ := mem_plans.mp e
  exact ⟨(accepted f).mpr ⟨(mem_tails.mp a).1,v,u⟩,(step f).trans t,f⟩

theorem grow_inj (u v : Record) (hu : u ∈ records b) (hv : v ∈ records b)
    (e : grow u = grow v) : u = v := by
  obtain ⟨d,l,q,s⟩ := u
  obtain ⟨g,a,r,t⟩ := v
  obtain ⟨p,i,h⟩ := valid_record hu
  obtain ⟨z,j,k⟩ := valid_record hv
  obtain ⟨w,m⟩ := Form.unique (x := q) (y := r) p z e
  have same := congrArg decode w
  rw [decode_lift h,decode_lift k] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rw [← i,← j,m]

theorem grow_surj (h : l ∈ (tails b).erase []) :
    ∃ x ∈ records b, grow x = l := by
  obtain ⟨u,h⟩ := mem_erase.mp h
  obtain ⟨v,k⟩ := mem_tails.mp h
  obtain ⟨q,g,e⟩ := spec_form v u
  obtain ⟨a,s,f,t⟩ := Script.encode g.1
  rw [← t] at g e
  obtain ⟨legal,core_ok,allow⟩ := (accepted f).mp g
  have m : ((s.lift a).eval q).sum ≤ b := by rw [e];exact k
  rw [Form.affine] at m
  have p := Form.width (s.lift a)
  have c := step_le (s.lift a)
  have r := start f
  have y : q ≤ (s.lift a).step*q := by
    simpa using Nat.mul_le_mul_right q (show 1 ≤ (s.lift a).step from p)
  refine ⟨⟨(s.lift a).step,a,q,s⟩,record_mem.mpr ⟨mem_Icc.mpr ⟨p,by omega⟩,
    mem_tails.mpr ⟨legal,by omega⟩,by omega,?_⟩,e⟩
  exact mem_plans.mpr ⟨f,allow,core_ok,(step f).symm⟩

theorem grow_mem (x : Record) (h : x ∈ records b) (a : (grow x).sum ≤ b) :
    grow x ∈ (tails b).erase [] := by
  obtain ⟨d,l,q,s⟩ := x
  exact mem_erase.mpr ⟨Form.nonempty _ _,mem_tails.mpr
    ⟨Form.valid (valid_record h).1 q,a⟩⟩

theorem nonempty_sum {M : Type*} [AddCommMonoid M] (b : ℕ) (g : List ℕ → M)
    (small : ∀ l, b < l.sum → g l = 0) :
    ∑ l ∈ (tails b).erase [], g l =
      ∑ d ∈ Icc 1 b, ∑ l ∈ tails b, ∑ q ∈ range b, ∑ s ∈ plans d l.length,
        g ((s.lift l).eval q) := by
  let good := (records b).filter fun x => (grow x).sum ≤ b
  have e : ∑ x ∈ records b, g (grow x) = ∑ x ∈ good, g (grow x) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x u v
    exact small _ (lt_of_not_ge (fun a => v (mem_filter.mpr ⟨u,a⟩)))
  have w : ∑ x ∈ good, g (grow x) = ∑ l ∈ (tails b).erase [], g l := by
    apply sum_bij (fun x _ => grow x)
    · exact fun x h => grow_mem x (mem_filter.mp h).1 (mem_filter.mp h).2
    · exact fun x h y k => grow_inj x y (mem_filter.mp h).1 (mem_filter.mp k).1
    · intro l a
      obtain ⟨x,k,rfl⟩ := grow_surj a
      exact ⟨x,mem_filter.mpr ⟨k,(mem_tails.mp (mem_erase.mp a).2).2⟩,rfl⟩
    · intros
      rfl
  rw [← w,← e]
  simp only [records,sum_sigma,grow]

end Borders
end Gaps
