import Independent

/-!
# A cumulative assignment bound for any number of marks

For total weight V and B bins, an assignment of bin numbers with
total k uses the test (B*c + k*V)*length ≤ B*N. This comparison is
made with integers, including for a list of length zero.
-/

namespace Gaps
namespace Rank
open Finset Borders

variable {α : Type} [Fintype α] [DecidableEq α]

def denominator (p : Profile) (B : ℕ) (w : α → ℕ) :=
  ∏ i, p.scale (B*w i)

def binWeight (p : Profile) (B V : ℕ) (w : α → ℕ) (h : ℕ) (y : α → Fin (B+1)) :=
  ∏ i, p.weight h (B*w i) V (y i).val

def estimate (p : Profile) (B V : ℕ) (w : α → ℕ) (c N m h : ℕ) :=
  ∑ y : α → Fin (B+1), binWeight p B V w h y *
    if (B*c+(∑ i, (y i).val)*V)*m ≤ B*N then 1 else 0

theorem test (B c m N : ℕ) : Antitone (fun x : ℕ => if B*c*m+x ≤ B*N then 1 else 0) := by
  intro x y v
  dsimp only
  split <;> split <;> omega

theorem scale_in {B : ℕ} (b : 0 < B) (w : α → ℕ) (c N : ℕ) (l : List ℕ) :
    ((univ : Finset (Places α l)).filter fun x => exponent c w l x ≤ N).card =
      ∑ x : Places α l, if B*c*l.sum+(∑ i, B*w i*part l (x i).val) ≤ B*N then 1 else 0 := by
  rw [card_filter]
  apply sum_congr rfl
  intro x _
  simp only [exponent,Nat.mul_assoc,← mul_sum,← Nat.mul_add,Nat.mul_le_mul_left_iff b]
  rfl

theorem scale_out (p : Profile) (B V : ℕ) (w : α → ℕ) (c N m h : ℕ) :
    estimate p B V w c N m h =
      ∑ y : α → Fin (B+1), binWeight p B V w h y *
        if B*c*m+(∑ i, (y i).val*V*m) ≤ B*N then 1 else 0 := by
  unfold estimate
  simp only [Nat.add_mul,sum_mul]

theorem estimate_row {p : Profile} {l : List ℕ} {B V : ℕ} {w : α → ℕ}
    (b : 0 < B) (v : 0 < V) (k : ∀ i, w i ≤ V) (c N : ℕ)
    (h : Legal l) (f : p.Fits l) :
    denominator p B w *
        ((univ : Finset (Places α l)).filter fun x => exponent c w l x ≤ N).card ≤
      estimate p B V w c N l.sum l.length := by
  rw [scale_in b,scale_out]
  exact independent (fun i => p.scale (B*w i))
    (fun i (j : Fin (l.length+1)) => B*w i*part l j.val)
    (fun _ (j : Fin (B+1)) => j.val*V*l.sum)
    (fun i (j : Fin (B+1)) => p.weight l.length (B*w i) V j.val)
    (fun i g a => Profile.estimate h f v (Nat.mul_le_mul_left B (k i)) g a)
    _ (test B c l.sum N)

theorem estimate_set {p : Profile} {B V : ℕ} {w : α → ℕ}
    (b : 0 < B) (v : 0 < V) (k : ∀ i, w i ≤ V) (c N : ℕ)
    (s : Finset (List ℕ)) (h : ∀ l ∈ s, Legal l) (f : ∀ l ∈ s, p.Fits l) :
    denominator p B w * demand s c w N ≤
      ∑ l ∈ s, estimate p B V w c N l.sum l.length := by
  rw [demand,mul_sum]
  exact sum_le_sum (fun l z => estimate_row b v k c N (h l z) (f l z))

end Rank
end Gaps
