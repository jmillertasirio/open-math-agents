import Histogram

/-!
# Lower locations for the precise ranks

All data in a profile are fixed before the length is known. A lower
location with numerator u and width w means the fraction u / (u+w).
-/

namespace Gaps
namespace Rank
open Finset

structure Profile where
  r : ℕ
  num : ℕ → ℕ
  width : ℕ
  pos : 0 < width

namespace Profile

def Fits (p : Profile) (l : List ℕ) :=
  p.r ≤ l.length ∧ ∀ i ≤ p.r, p.num i*l.sum ≤ (p.num i+p.width)*part l i

def singletons (r : ℕ) : Profile := ⟨r,fun i => fib i-2,2,by decide⟩
def free : Profile := ⟨1,id,1,by decide⟩

theorem fib_min (i : ℕ) : 2 ≤ fib i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact le_rfl
    | 1 => exact Nat.le_succ _
    | j+2 =>
      rw [fib]
      exact le_trans (ih (j+1) (by omega)) (Nat.le_add_right _ _)

theorem age_fit {l : List ℕ} {r : ℕ} (h : Legal l) (a : Age r l) :
    (singletons r).Fits l := by
  refine ⟨age_length a,?_⟩
  intro i e
  simp only [singletons,Nat.sub_add_cancel (fib_min i)]
  exact age_prefix h a e

theorem general (l : List ℕ) : (singletons 0).Fits l := by
  simp [Fits,singletons,fib,part_zero]

theorem free_fit {l : List ℕ} {p : ℕ} (v : l.sum < p) : free.Fits (p::l) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro i a
  change i ≤ 1 at a
  interval_cases i
  · simp [free]
  simpa [free] using free_prefix v

def point (p : Profile) (a V i : ℕ) :=
  bin a V (p.num i+p.width) (p.num i)

def weight (p : Profile) (h a V i : ℕ) :=
  mass (h-p.r) p.r a V (p.num p.r) p.width (p.point a V) i

def scale (p : Profile) (a : ℕ) := units a p.width

theorem scale_pos (p : Profile) {a : ℕ} (v : 0 < a) : 0 < p.scale a :=
  Nat.mul_pos v p.pos

theorem estimate {p : Profile} {l : List ℕ} {a B V : ℕ}
    (h : Legal l) (f : p.Fits l) (v : 0 < V) (z : a ≤ B*V)
    (g : ℕ → ℕ) (m : Antitone g) :
    p.scale a * (∑ i : Fin (l.length+1), g (a*part l i.val)) ≤
      ∑ i : Fin (B+1), p.weight l.length a V i.val * g (i.val*V*l.sum) := by
  have s (i : ℕ) : 0 < p.num i+p.width := Nat.add_pos_right _ p.pos
  rw [Fin.sum_univ_eq_sum_range (fun i => g (a*part l i)),
    Fin.sum_univ_eq_sum_range (fun i => p.weight l.length a V i * g (i*V*l.sum))]
  exact histogram h f.1 (s p.r) v z (f.2 _ le_rfl) (p.point a V)
    (fun i _ => bin_max (s i) v z (Nat.le_add_right _ _))
    (fun i e => bin_le (s i) (f.2 i e)) g m

end Profile
end Rank
end Gaps
