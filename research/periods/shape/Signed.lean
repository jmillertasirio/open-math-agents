import Contraction

/-!
# The signed expansion for each old list

Contraction adds the weights of the affected marks. All remaining
choices are independent, so ordinary distributivity turns the sum
into a product of one-mark sums.
-/

namespace Gaps
namespace Script
open Finset

variable {R : Type*} [CommRing R] {J : Finset ℕ} {f : ℕ}

theorem distribute (U : Finset ℕ) (m : ℕ) (g : ℕ → ℕ → R) :
    ∑ x : ↥U → Fin (m+1), ∏ r : ↥U, g r.val (x r).val =
      ∏ r ∈ U, ∑ j ∈ range (m+1), g r j := by
  rw [← prod_finset_coe _ U]
  rw [← Fintype.prod_sum (κ := fun _ : ↥U => Fin (m+1))
    (fun r j => g r.val j.val)]
  exact prod_congr rfl (fun r _ => Fin.sum_univ_eq_sum_range (g r.val) (m+1))

def factor (z : R) (l : List ℕ) (a : ℕ) : R :=
  ∑ j ∈ range (l.length+1), z^(a * part l j)

theorem product_formula (z : R) (l : List ℕ) (w : ℕ → ℕ)
    (h : 0 ∉ J) (small : J ⊆ range f) :
    ∑ y : Labels f l.length with Tied J (val y),
      z^(∑ i ∈ range f, w i * part l (val y i)) =
    ∏ r ∈ roots f J, factor z l (mass w f J r) := by
  unfold factor
  rw [← distribute _ l.length (fun r j => z ^ (mass w f J r * part l j))]
  symm
  apply sum_bij (fun x _ => pull h x)
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,pull_tied h small x⟩
  · exact fun x _ y _ a => pull_inj h x y a
  · intro y a
    obtain ⟨x,b⟩ := pull_surj h y (mem_filter.mp a).2
    exact ⟨x,mem_univ _,b⟩
  · intro x _
    rw [collapse w (part l) f h (pull_tied h small x),← prod_pow_eq_pow_sum,
      ← prod_finset_coe _ (roots f J)]
    apply prod_congr rfl
    intro i _
    rw [pull_free h x i.property]

def term (z : R) (l : List ℕ) (s : Script) (J : Finset ℕ) : R :=
  (-1:R)^J.card * ∏ r ∈ roots s.marks J, factor z l (mass s.weight s.marks J r)

theorem per_template (z : R) (l : List ℕ) (s : Script) :
    ∑ x : Labels s.marks l.length with Avoid s.links (val x),
      z^(∑ i ∈ range s.marks, s.weight i * part l (val x i)) =
    ∑ J ∈ s.links.powerset, term z l s J := by
  rw [expand]
  apply sum_congr rfl
  intro J a
  have b := mem_powerset.mp a
  have h : 0 ∉ J := fun c => Nat.lt_irrefl _ (link_range (b c)).1
  have t : J ⊆ range s.marks := fun _ c => mem_range.mpr (link_range (b c)).2
  rw [product_formula z l s.weight h t]
  rfl

def signed (d : ℕ) (z : R) (l : List ℕ) : R :=
  z^((d+1)*l.sum+d) *
    ∑ s ∈ templates d, ∑ J ∈ s.links.powerset, term z l s J

theorem signed_sum (d : ℕ) (z : R) (l : List ℕ) :
    ∑ s ∈ plans d l.length, z^(origin d l s) = signed d z l := by
  rw [label_sum d l,signed,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← per_template,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [label_origin,pow_add]

end Script
end Gaps
