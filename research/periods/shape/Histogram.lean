import Bins

/-!
# The one-mark estimate used in a histogram

Use a times the actual prefix on the left. On the right the value in
bin k is k times the total weight times the length. The choice
a = B times the mark weight gives B bins plus the right endpoint.
-/

namespace Gaps
namespace Rank
open Finset

def mass (H r a V L W : ℕ) (t : ℕ → ℕ) (k : ℕ) :=
  units a W * hits r t k + H * overlap (a*L) (a*(L+W)) (V*(L+W)) k

variable {a V L W r B : ℕ} {l : List ℕ}

theorem raise (p : 0 < L+W) {y m x : ℕ}
    (e : y*m ≤ (a*L+a*W)*x) :
    y/(V*(L+W))*V*m ≤ a*x := by
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = (y/(V*(L+W))*(V*(L+W)))*m := by ring
    _ ≤ y*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := e.trans_eq (by ring)

theorem rebin (p : 0 < L+W) (v : 0 < V) (z : a ≤ B*V) (g : ℕ → ℕ) :
    ∑ j ∈ range (a*W), g ((a*L+j)/(V*(L+W))) =
      ∑ k ∈ range (B+1), overlap (a*L) (a*(L+W)) (V*(L+W)) k * g k := by
  have e : a*(L+W) ≤ (B+1)*(V*(L+W)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans z (by rw [Nat.succ_mul];omega))
  rw [← aggregate (Nat.mul_pos v p) e g,sum_Ico_eq_sum_range]
  rw [Nat.mul_add a L W,Nat.add_sub_cancel_left]

theorem histogram (h : Legal l) (k : r ≤ l.length) (p : 0 < L+W) (v : 0 < V)
    (z : a ≤ B*V) (e : L*l.sum ≤ (L+W)*part l r)
    (t : ℕ → ℕ) (u : ∀ i ≤ r, t i ≤ B) (j : ∀ i ≤ r, t i*V*l.sum ≤ a*part l i)
    (g : ℕ → ℕ) (m : Antitone g) :
    units a W * (∑ i ∈ range (l.length+1), g (a*part l i)) ≤
      ∑ i ∈ range (B+1), mass (l.length-r) r a V L W t i * g (i*V*l.sum) := by
  let f (i : ℕ) := g (i*V*l.sum)
  have b : (a*L)*l.sum ≤ (a*L+a*W)*part l r := by
    rw [← Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ e
  have d := uniform h k b (fun x => g (a*x)) (fun x => f (x/(V*(L+W))))
    (fun i => f (t i)) (fun _ _ y => m (raise p y)) (fun i c => m (j i c))
  apply le_trans d
  rw [group_front t f u,rebin p v z f]
  simp only [mass,units,Nat.add_mul,Nat.mul_assoc,mul_sum,sum_add_distrib,f]
  exact le_rfl

end Rank
end Gaps
