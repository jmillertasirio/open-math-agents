import Tracks

/-!
# The first three steps

A free gap has step one. Step two is obtained by copying the free gap
together with any prefix of its tail. Step three necessarily copies
the most recent gap once more.
-/

namespace Gaps
namespace Form

variable {s : Form} {l : List ℕ} {i j : ℕ}

theorem initial : (beginAt l).Accepted ↔ Legal l := by
  simp [Accepted,Fits,eval,Legal,Possible]

theorem first_slope (a : s.Fits) (v : 0< i) : 0< part s.slopes i := by
  cases i with
  | zero => omega
  | succ i =>
    induction s generalizing i with
    | beginAt l =>
      rw [slopes,part_succ]
      omega
    | add j s ih =>
      obtain ⟨h,b,_⟩ := a
      rw [slopes,part_succ]
      cases j with
      | zero => omega
      | succ j => have := ih h (i:=j) (by omega);omega

theorem step_add (j : ℕ) (s : Form) :
    (add j s).step=part s.slopes j+s.step := by
  simp only [step,slopes,List.sum_cons]

theorem step_grow (a : (add j s).Accepted) : s.step< (add j s).step := by
  have := first_slope a.1.1 a.1.2.1
  rw [step_add]
  omega

theorem one (a : s.Accepted) (h : s.step=1) : ∃ l, s=beginAt l ∧ Legal l := by
  cases s with
  | beginAt l => exact ⟨l,rfl,initial.mp a⟩
  | add j s =>
    have := step_grow a
    have := width s
    omega

theorem free_step (l : List ℕ) : (beginAt l).step=1 := by simp [step,slopes]

theorem free_start (l : List ℕ) : (beginAt l).start=2*l.sum+1 := by
  simp [start,eval];omega

def double (l : List ℕ) (i : ℕ) := add (i+1) (beginAt l)

def triple (l : List ℕ) (i : ℕ) := add 1 (double l i)

theorem double_ok (v : Legal l) (t : i≤ l.length) : (double l i).Accepted := by
  have u := (initial.mpr v).2
  rw [eval,Nat.add_zero] at u
  have b := part_le l i
  have f : l.sum+1+part l i∈cuts ((l.sum+1)::l) :=
    shift_in.mpr (.inr ⟨part l i,part_mem _ _,rfl⟩)
  refine ⟨by simp [double,Fits,eval,t],?_⟩
  simp only [double,eval,part_succ,Nat.add_zero]
  apply (grow u (by omega)).mpr
  refine .inr ⟨f,?_⟩
  rw [small_dvd (by omega) (by omega)]
  omega

theorem copy_one (a : s.Accepted) : (add 1 s).Accepted := by
  refine ⟨⟨a.1,by decide,?_⟩,?_⟩
  · have e := nonempty s 0
    cases h : s.eval 0 <;> simp_all
  have e := nonempty s 0
  have u := a.2
  rw [eval]
  cases h : s.eval 0 with
  | nil => contradiction
  | cons p l =>
    rw [h] at u
    rw [part_succ,part_zero,Nat.add_zero]
    exact (grow u u.2.1).mpr (.inr ⟨head_cut p l,.inl rfl⟩)

theorem double_step (l : List ℕ) (i : ℕ) : (double l i).step=2 := by
  rw [double,step_add,free_step,slopes,part_succ]
  simp [part,List.take_replicate]

theorem double_start (l : List ℕ) (i : ℕ) :
    (double l i).start=3*l.sum+2+part l i := by
  simp only [double,start,eval,List.sum_cons,part_succ]
  omega

theorem triple_step (l : List ℕ) (i : ℕ) : (triple l i).step=3 := by
  rw [triple,step_add,double_step,double,slopes,part_succ,part_zero,slopes,part_succ]
  simp [part,List.take_replicate]

theorem triple_start (l : List ℕ) (i : ℕ) :
    (triple l i).start=4*l.sum+3+2*part l i := by
  simp only [triple,double,start,eval,List.sum_cons,part_succ,part_zero]
  omega

theorem two (a : s.Accepted) (h : s.step=2) :
    ∃ l i, s=double l i ∧ Legal l ∧ i≤ l.length := by
  cases s with
  | beginAt l => rw [free_step] at h;omega
  | add j s =>
    have := step_grow a
    have := width s
    obtain ⟨l,rfl,u⟩ := one (tail a) (by omega)
    obtain ⟨_,v,e⟩ := a.1
    simp only [eval,List.length_cons] at e
    exact ⟨l,j-1,by rw [double,show j-1+1=j by omega],u,by omega⟩

theorem three (a : s.Accepted) (h : s.step=3) :
    ∃ l i, s=triple l i ∧ Legal l ∧ i≤ l.length := by
  cases s with
  | beginAt l => rw [free_step] at h;omega
  | add j s =>
    have g := step_grow a
    have v := width s
    have p := a.1.2.1
    by_cases w : s.step=1
    · obtain ⟨l,rfl,_⟩ := one (tail a) w
      have e := double_step l (j-1)
      rw [double,show j-1+1=j by omega] at e
      omega
    obtain ⟨l,i,rfl,u,b⟩ := two (tail a) (by omega)
    refine ⟨l,i,?_,u,b⟩
    have eq : j=1 := by
      by_contra f
      rw [step_add,double_step] at h
      obtain ⟨r,rfl⟩ : ∃ r, j=r+1+1 := ⟨j-2,by omega⟩
      rw [double,slopes,part_succ,slopes,part_succ,part_succ] at h
      omega
    rw [eq,triple]

end Form
end Gaps
