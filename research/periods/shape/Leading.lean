import Seed

/-!
# Exact counts of new progressions

The formula for step two counts pairs (L,i) with total length m
and a distinguished period u (including either endpoint) in L.
The first length on their progression is 3 m + 2 + u.
For step three the same pair contributes at 4 m + 3 + 2 u.
-/

namespace Gaps

open Finset Form OMA.S_oeis_a005434

variable {n d m i : ℕ} {l : List ℕ}

theorem births_one (m : ℕ) : births 1 (2*m+1)=a m := by
  rw [births,equality]
  have e : starts 1 (2*m+1)=(family m).image beginAt := by
    ext s
    simp only [mem_starts,mem_image,member]
    constructor
    · rintro ⟨v,u,b⟩
      obtain ⟨l,rfl,q⟩ := one v u
      rw [free_start] at b
      exact ⟨l,⟨q,by omega⟩,rfl⟩
    rintro ⟨l,⟨v,rfl⟩,rfl⟩
    exact ⟨initial.mpr v,free_step _,free_start _⟩
  rw [e,card_image_of_injective _ (by intro a b h;exact beginAt.inj h)]

theorem births_even (m : ℕ) : births 1 (2*m)=0 := by
  rw [births,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro s h
  obtain ⟨v,q,b⟩ := mem_starts.mp h
  obtain ⟨l,rfl,_⟩ := one v q
  rw [free_start] at b
  omega

theorem sum_one (n : ℕ) : total 1 n=∑ m∈range ((n+1)/2), a m := by
  induction n with
  | zero => exact (within (by decide)).trans (by simp)
  | succ n ih =>
    rw [increment,ih]
    rcases Nat.even_or_odd n with ⟨m,t⟩|⟨m,t⟩
    · rw [show (n+1+1)/2=m+1 by omega,show (n+1)/2=m by omega,
        show n+1=2*m+1 by omega,births_one,sum_range_succ]
    rw [show (n+1+1)/2=(n+1)/2 by omega,show n+1=2*(m+1) by omega,
      births_even,Nat.add_zero]

/-- Finite pairs of a list and a chosen prefix index. -/
def tagged (n : ℕ) : Finset (List ℕ × ℕ) :=
  (range (n+1)).biUnion fun m => (family m).biUnion fun l =>
    (range (l.length+1)).image fun i => (l,i)

theorem mem_tagged : (l,i) ∈ tagged n ↔ Legal l ∧ i≤ l.length ∧ l.sum≤ n := by
  simp only [tagged,mem_biUnion,mem_range,member,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨m,h,k,⟨v,b⟩,j,a,rfl,rfl⟩
    exact ⟨v,by omega,by omega⟩
  exact fun ⟨v,h,a⟩ => ⟨l.sum,by omega,l,⟨v,rfl⟩,i,by omega,rfl,rfl⟩

def time (d : ℕ) (z : List ℕ × ℕ) :=
  (d+1)*z.1.sum+d+(d-1)*part z.1 z.2

def startsAt (d n : ℕ) := ((tagged n).filter fun z => time d z=n).card

theorem births_two (n : ℕ) : births 2 n=startsAt 2 n := by
  let f (z : List ℕ × ℕ) := double z.1 z.2
  have e : starts 2 n=((tagged n).filter fun z => time 2 z=n).image f := by
    ext s
    rw [mem_starts,mem_image]
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨l,i,rfl,c,u⟩ := two v h
      rw [double_start] at b
      refine ⟨(l,i),mem_filter.mpr ⟨mem_tagged.mpr ⟨c,u,by omega⟩,?_⟩,rfl⟩
      simpa [time] using b
    rintro ⟨⟨l,i⟩,a,rfl⟩
    obtain ⟨u,h⟩ := mem_filter.mp a
    obtain ⟨q,r,_⟩ := mem_tagged.mp u
    exact ⟨double_ok q r,double_step l i,(double_start l i).trans (by simpa [time] using h)⟩
  have g : Function.Injective f := by
    rintro ⟨l,i⟩ ⟨k,j⟩ e
    simp [f,double] at e
    rw [e.1,e.2]
  rw [births,e,card_image_of_injective _ g,startsAt]

theorem births_three (n : ℕ) : births 3 n=startsAt 3 n := by
  let f (z : List ℕ × ℕ) := triple z.1 z.2
  have e : starts 3 n=((tagged n).filter fun z => time 3 z=n).image f := by
    ext s
    rw [mem_starts,mem_image]
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨l,i,rfl,c,u⟩ := three v h
      rw [triple_start] at b
      refine ⟨(l,i),mem_filter.mpr ⟨mem_tagged.mpr ⟨c,u,by omega⟩,?_⟩,rfl⟩
      simpa [time] using b
    rintro ⟨⟨l,i⟩,a,rfl⟩
    obtain ⟨u,h⟩ := mem_filter.mp a
    obtain ⟨q,r,_⟩ := mem_tagged.mp u
    exact ⟨copy_one (double_ok q r),triple_step l i,
      (triple_start l i).trans (by simpa [time] using h)⟩
  have g : Function.Injective f := by
    rintro ⟨l,i⟩ ⟨k,j⟩ e
    simp [f,triple,double] at e
    rw [e.1,e.2]
  rw [births,e,card_image_of_injective _ g,startsAt]

end Gaps
