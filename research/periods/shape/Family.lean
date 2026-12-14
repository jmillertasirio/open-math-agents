import Chain

/-!
# Counting the lists of successive gaps

A direct enumeration that uses only additions, comparisons, and
divisibility tests on natural numbers, without word search.
-/

namespace Gaps

open Finset OMA.S_oeis_a005434

def allowed (p : ℕ) : List ℕ → Bool
  | [] => decide (0<p)
  | q::l => decide (0<p ∧ ((q::l).sum<p ∨ (p∈cuts (q::l) ∧ (p=q ∨ ¬q∣p))))

theorem append_criterion {p : ℕ} {l : List ℕ} (v : Legal l) :
    allowed p l = true ↔ Legal (p::l) := by
  cases l with
  | nil => simp [allowed,Legal,Possible,cuts];omega
  | cons q l =>
    by_cases h : 0<p
    · simpa [allowed,h] using (grow v h).symm
    simp [allowed,h,Legal,Possible]

def generate : ℕ → ℕ → Finset (List ℕ)
  | 0,n => if n=0 then {[]} else ∅
  | k+1,n =>
      if n=0 then {[]} else
      (Icc 1 n).biUnion fun p =>
        ((generate k (n-p)).filter (fun l => allowed p l = true)).image (p::·)

def family (n : ℕ) := generate n n

theorem enumerated (k n : ℕ) (v : n≤k) (l : List ℕ) :
    l∈generate k n ↔ Legal l ∧ l.sum=n := by
  induction k generalizing l n with
  | zero =>
    have : n=0 := by omega
    subst n
    cases l with
    | nil => simp [generate,Legal]
    | cons p l =>
      simp only [generate,↓reduceIte,mem_singleton,List.cons_ne_nil,false_iff,
        List.sum_cons]
      exact fun h => (ne_of_gt (show 0<p+l.sum by have := h.1.2.1;omega)) h.2
  | succ k ih =>
    by_cases h : n=0
    · subst n
      cases l with
      | nil => simp [generate,Legal]
      | cons p l =>
        simp only [generate,↓reduceIte,mem_singleton,List.cons_ne_nil,false_iff,
          List.sum_cons]
        exact fun h => (ne_of_gt (show 0<p+l.sum by have := h.1.2.1;omega)) h.2
    rw [generate,if_neg h]
    simp only [mem_biUnion,mem_Icc,mem_image,mem_filter]
    constructor
    · rintro ⟨p,⟨a,b⟩,l,⟨i,j⟩,rfl⟩
      obtain ⟨z,r⟩ := (ih (n-p) (by omega) l).mp i
      exact ⟨(append_criterion z).mp j,by rw [List.sum_cons,r];omega⟩
    rintro ⟨z,r⟩
    cases l with
    | nil => simp at r;omega
    | cons p l =>
      have u := z.2.1
      rw [List.sum_cons] at r
      exact ⟨p,⟨u,by omega⟩,l,⟨(ih (n-p) (by omega) l).mpr ⟨z.1,by omega⟩,
        (append_criterion z.1).mpr z⟩,rfl⟩

theorem member {l : List ℕ} {n : ℕ} : l∈family n ↔ Legal l ∧ l.sum=n :=
  enumerated n n le_rfl l

theorem original (w : ℕ → Bool) (n : ℕ) :
    (spec w n).erase n=autocorrelation (fun i : Fin n => w i) := by
  ext p
  simp only [mem_erase,spec,autocorrelation,mem_filter,mem_range]
  exact ⟨fun ⟨a,b,c⟩ => ⟨by omega,c⟩,fun ⟨b,c⟩ => ⟨by omega,by omega,c⟩⟩

theorem equality (n : ℕ) : a n=(family n).card := by
  let f (l : List ℕ) := (cuts l).erase n
  have e : (family n).image f=univ.image (@autocorrelation n) := by
    ext t
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨l,h,rfl⟩
      obtain ⟨a,b⟩ := member.mp h
      obtain ⟨w,r⟩ := realize a
      rw [b] at r
      refine ⟨fun i => w i,?_⟩
      rw [←original,r]
    rintro ⟨w,rfl⟩
    let u : ℕ → Bool := fun i => if h : i<n then w ⟨i,h⟩ else false
    obtain ⟨l,a,b,c⟩ := encode u n
    refine ⟨l,member.mpr ⟨a,b⟩,?_⟩
    have s : (fun i : Fin n => u i)=w := by
      funext i
      simp [u,i.isLt]
    unfold f
    rw [c,original,s]
  unfold a
  rw [←e]
  apply card_image_of_injOn
  intro l h k j d
  obtain ⟨x,y⟩ := member.mp h
  obtain ⟨u,v⟩ := member.mp j
  have g {l : List ℕ} (z : Legal l) (b : l.sum=n) : insert n (f l)=cuts l := by
    apply insert_erase
    obtain ⟨w,s⟩ := realize z
    rw [←s,←b]
    exact (endpoints w _).2
  apply recover (positive x) (positive u)
  exact (g x y).symm.trans ((congrArg (insert n) d).trans (g u v))

end Gaps
