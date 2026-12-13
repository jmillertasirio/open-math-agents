import Intervals
import Classify

namespace CubicResidues.Interval

def ratio (x : Item) : ℚ := ((den x : ℚ) + err x)/den x

def remaining (f : ℕ → ℕ) (xs : List Item) : ℚ :=
  (xs.map fun x => ratio (x.1,f x.1)).prod

def Fits (f : ℕ → ℕ) (xs : List Item) : Prop :=
  ∀ x ∈ xs, 1 < x.1 ∧ x.2 ≤ f x.1

theorem den_pos {x : Item} (hp : 1 < x.1) : 0 < den x := by
  unfold den
  have : 0 < x.1 := by omega
  positivity

theorem ratio_ge {x : Item} (hp : 1 < x.1) : 1 ≤ ratio x := by
  have := den_pos hp
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  simp

theorem ratio_step {p : ℕ} (hp : 1 < p) (e : ℕ) :
    ratio (p,e+1) ≤ ratio (p,e) ∧ (e%3=0 → ratio (p,e+1)=ratio (p,e)) := by
  have pos : 0 < p := by omega
  have eq : den (p,e+1) = den (p,e)*p := by
    simp only [den,Nat.pow_succ]
  have a : err (p,e+1) ≤ err (p,e)*p := by
    unfold err
    dsimp only
    split_ifs <;> first | omega | nlinarith
  have b : e%3=0 → err (p,e+1) = err (p,e)*p := by
    intro h
    simp only [err,show (e+1)%3=1 by omega,h,reduceCtorEq,if_true,if_false]
    ring
  have hd : 0 < den (p,e) := den_pos hp
  unfold ratio
  rw [eq,Nat.cast_mul]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (den (p,e)*p+err (p,e+1))*den (p,e) ≤
        (den (p,e)+err (p,e))*(den (p,e)*p) by
      linarith only [Nat.mul_le_mul_right (den (p,e)) a])
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity),b h,Nat.cast_mul]
    ring

theorem ratio_le {p : ℕ} (hp : 1 < p) {e k : ℕ} (h : e ≤ k) : ratio (p,k) ≤ ratio (p,e) :=
  (show Antitone (fun i => ratio (p,i)) from
    antitone_nat_of_succ_le (fun i => (ratio_step hp i).1)) h

theorem choice {f : ℕ → ℕ} {x : Item} (hp : 1 < x.1) (h : x.2 ≤ f x.1) :
    ratio (x.1,f x.1) = ratio x ∨ (advance x).2 ≤ f x.1 := by
  rcases x with ⟨p,e⟩
  dsimp only [advance] at *
  by_cases equal : f p=e
  · left; rw [equal]
  by_cases extra : e%3=0 ∧ f p=e+1
  · left
    rw [extra.2]
    exact (ratio_step hp e).2 extra.1
  right
  split <;> omega

theorem perm_place (x : Item) (xs : List Item) : (place x xs).Perm (x::xs) := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

theorem same (f : ℕ → ℕ) (x : Item) (xs : List Item) :
    remaining f (place x xs) = ratio (x.1,f x.1) * remaining f xs := by
  unfold remaining
  rw [((perm_place x xs).map _).prod_eq,List.map_cons,List.prod_cons]

theorem bounds {f : ℕ → ℕ} {xs : List Item} (fit : Fits f xs) :
    1 ≤ remaining f xs ∧ 0 < (upper xs).2 ∧
    remaining f xs * (upper xs).2 ≤ (upper xs).1 := by
  induction xs with
  | nil => simp [remaining,upper]
  | cons x xs ih =>
    obtain ⟨hp,h⟩ := fit x (by simp)
    have high := ratio_le hp h
    have low := ratio_ge (x:=(x.1,f x.1)) hp
    have denpos := den_pos hp
    obtain ⟨a,b,c⟩ := ih (fun r hr => fit r (by simp [hr]))
    have up : ratio (x.1,f x.1) * den x ≤ (den x : ℚ) + err x :=
      (le_div_iff₀ (by positivity)).mp high
    have eq : remaining f (x::xs) = ratio (x.1,f x.1)*remaining f xs := by
      simp [remaining]
    rw [eq,upper]
    refine ⟨one_le_mul_of_one_le_of_one_le low a,Nat.mul_pos denpos b,?_⟩
    simp only [Nat.cast_mul,Nat.cast_add]
    have z := mul_le_mul up c
      (mul_nonneg (by linarith only [a]) (by positivity)) (by positivity)
    linarith only [z]


/-- A branch marked true has no assignment of arbitrary exponents
with density strictly above one and at most 1 + 2/10^29 after scaling. -/
theorem sound {f : ℕ → ℕ} {xs : List Item} {d A B : ℕ} (fit : Fits f xs)
    (lo : (B:ℚ) < (A:ℚ)*remaining f xs)
    (hi : (A:ℚ)*remaining f xs*10^29 ≤ (B:ℚ)*(10^29+2))
    (checked : branch d A B xs = true) : False := by
  induction d generalizing xs A B with
  | zero => simp [branch] at checked
  | succ d ih =>
    obtain ⟨r,b,u⟩ := bounds fit
    rw [branch.eq_def,Bool.or_eq_true,Bool.or_eq_true] at checked
    rcases checked with (above|below)|part
    · have high : (B:ℚ)*(10^29+2) < (A:ℚ)*10^29 := by
        exact_mod_cast of_decide_eq_true above
      have large : (A:ℚ)*10^29 ≤ (A:ℚ)*remaining f xs*10^29 := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (A:ℚ))) (by positivity : (0:ℚ) ≤ 10^29)
      exact high.not_ge (large.trans hi)
    · have small : (A:ℚ)*(upper xs).1 ≤ (B:ℚ)*(upper xs).2 := by
        exact_mod_cast of_decide_eq_true below
      have t := mul_lt_mul_of_pos_right lo (by exact_mod_cast b : (0:ℚ) < (upper xs).2)
      linarith only [t,small,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (A:ℚ))]
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have both := Bool.and_eq_true_iff.mp part
      obtain ⟨hp,h⟩ := fit x (by simp)
      have tail : Fits f xs := fun y hy => fit y (by simp [hy])
      have eq : remaining f (x::xs) = ratio (x.1,f x.1) * remaining f xs := by
        simp [remaining]
      rw [eq] at lo hi
      rcases choice hp h with eqn|next
      · have dp : (0:ℚ) < den x := by exact_mod_cast den_pos hp
        rw [eqn,ratio,div_mul_eq_mul_div,← mul_div_assoc] at lo hi
        rw [lt_div_iff₀ dp] at lo
        rw [div_mul_eq_mul_div,div_le_iff₀ dp] at hi
        refine ih tail ?_ ?_ both.1
        · push_cast
          linarith only [lo]
        · push_cast
          linarith only [hi]
      · have fit' : Fits f (place (advance x) xs) := by
          intro y hy
          rw [(perm_place _ _).mem_iff,List.mem_cons] at hy
          rcases hy with rfl|mem
          · exact ⟨hp,next⟩
          · exact tail y mem
        exact ih fit' (by rw [same]; exact lo) (by rw [same]; exact hi) both.2


theorem extract {xs acc : List ℕ} {s : Finset ℕ} (sub : ∀ p ∈ s, p ∈ xs)
    (disj : ∀ p ∈ s, p ∉ acc) (nd : acc.Nodup)
    (checked : checkSets xs s.card acc=true) :
    ∃ ps : List ℕ, ps.Nodup ∧ ps.toFinset=s ∪ acc.toFinset ∧ safe ps=true := by
  induction xs generalizing acc s with
  | nil =>
    have eq : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      simpa using sub p hp
    subst s
    exact ⟨acc,nd,by simp,by simpa [checkSets] using checked⟩
  | cons p ps ih =>
    by_cases empty : s=∅
    · subst s
      exact ⟨acc,nd,by simp,by simpa [checkSets] using checked⟩
    have h : s.card≠0 := by simpa using empty
    rw [checkSets,if_neg h,Bool.and_eq_true] at checked
    by_cases mem : p ∈ s
    · have sub' : ∀ q ∈ s.erase p, q ∈ ps := by
        intro q hq
        obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (sub q inS)).resolve_left ne
      have disj' : ∀ q ∈ s.erase p, q ∉ p::acc := by
        intro q hq
        obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hq
        simp [ne,disj q inS]
      obtain ⟨zs,zn,ze,ok⟩ := ih sub' disj' (List.nodup_cons.mpr ⟨disj p mem,nd⟩)
        (by rw [Finset.card_erase_of_mem mem]; exact checked.1)
      refine ⟨zs,zn,?_,ok⟩
      rw [ze]
      ext q
      by_cases eqn : q=p <;> simp [eqn,mem]
    · exact ih (fun q hq => (List.mem_cons.mp (sub q hq)).resolve_left
        (by intro h; rw [h] at hq; contradiction)) disj nd checked.2

theorem initial_fits {f : ℕ → ℕ} {s : List ℕ}
    (ok : ∀ p ∈ s, 1 < p ∧ (if p=2 then 1 else 2) ≤ f p) : Fits f (initial s) := by
  induction s with
  | nil => simp [Fits,initial]
  | cons p ps ih =>
    intro x hx
    rw [initial,(perm_place _ _).mem_iff,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact ok p (by simp)
    · exact ih (fun q hq => ok q (by simp [hq])) x h

end CubicResidues.Interval
