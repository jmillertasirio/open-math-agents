import Classifier

/-!
# Exact counts for both branches

The input is affine in n. Each individual test is periodic and its
cardinality can be checked at the small prime itself. The Chinese
remainder theorem lets us evaluate all 128 patterns with their weights.
-/

namespace Coupled.Count

open Finset

def Classes (m : ℕ) (P : ℕ → Prop) (v : ℕ) : Prop :=
  ∃ S : Finset (ZMod m), S.card=v ∧ ∀ n : ℕ, (n:ZMod m) ∈ S ↔ P n

theorem replace {m a : ℕ} {P Q : ℕ → Prop} (r : Classes m P a)
    (h : ∀ n, P n ↔ Q n) : Classes m Q a := by
  obtain ⟨S,s,t⟩ := r
  exact ⟨S,s,fun n => (t n).trans (h n)⟩

theorem complement {m a : ℕ} [NeZero m] {P : ℕ → Prop} (r : Classes m P a) :
    Classes m (fun n => ¬P n) (m-a) := by
  obtain ⟨S,rfl,t⟩ := r
  refine ⟨univ \ S,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  intro n
  simp only [mem_sdiff,mem_univ,true_and,t]

theorem add {m a b : ℕ} [NeZero m] {P Q : ℕ → Prop}
    (r : Classes m P a) (s : Classes m Q b) (d : ∀ n, P n → Q n → False) :
    Classes m (fun n => P n ∨ Q n) (a+b) := by
  obtain ⟨R,rfl,u⟩ := r
  obtain ⟨S,rfl,v⟩ := s
  have dis : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro x i j
    apply d x.val
    · exact (u _).mp (by rwa [ZMod.natCast_zmod_val])
    exact (v _).mp (by rwa [ZMod.natCast_zmod_val])
  exact ⟨R ∪ S,card_union_of_disjoint dis,fun n => by rw [mem_union,u,v]⟩

theorem product {m k a b : ℕ} {P Q : ℕ → Prop} (h : Nat.Coprime m k)
    (A : Classes m P a) (B : Classes k Q b) :
    Classes (m*k) (fun n => P n ∧ Q n) (a*b) := by
  obtain ⟨R,rfl,r⟩ := A
  obtain ⟨S,rfl,s⟩ := B
  let e := ZMod.chineseRemainder h
  refine ⟨(R ×ˢ S).map e.symm.toEquiv.toEmbedding,by rw [card_map,card_product],?_⟩
  intro n
  dsimp only
  rw [mem_map,←r,←s]
  constructor
  · rintro ⟨v,hv,hv'⟩
    change e.symm v=n at hv'
    have eq : v=((n:ZMod m),(n:ZMod k)) := by rw [←e.apply_symm_apply v,hv',map_natCast];rfl
    rw [eq,mem_product] at hv
    exact hv
  intro z
  refine ⟨((n:ZMod m),(n:ZMod k)),mem_product.mpr z,?_⟩
  change e.symm (n : ZMod m × ZMod k)=n
  rw [map_natCast]

theorem local_test {p : ℕ} [NeZero p] (h :
    (univ.filter fun x : ZMod p => raw p x.val = true).card=(p-1)/2) :
    Classes p (fun n => test p n) ((p-1)/2) := by
  refine ⟨_,h,?_⟩
  intro n
  simp only [mem_filter,mem_univ,true_and,ZMod.val_natCast,test]

theorem individual {p : ℕ} (h : p ∈ primes) :
    Classes p (fun n => test p n) ((p-1)/2) := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact local_test (by decide +kernel)

def weight : List ℕ → (List Bool → Bool) → ℕ
  | [], f => if f [] then 1 else 0
  | p::L, f =>
    (p-1)/2 * weight L (fun x => f (true::x)) +
      (p-(p-1)/2) * weight L (fun x => f (false::x))

def valid : List ℕ → Bool
  | [] => true
  | p::L => primes.contains p && decide (0<p) && decide (Nat.Coprime p L.prod) && valid L

theorem pos {L : List ℕ} (h : valid L) : 0<L.prod := by
  induction L with
  | nil => decide
  | cons a t ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.prod_cons]
    exact Nat.mul_pos h.1.1.2 (ih h.2)

theorem count {L : List ℕ} (h : valid L) (f : List Bool → Bool) :
    Classes L.prod (fun n => f (signals L n)) (weight L f) := by
  induction L generalizing f with
  | nil =>
    change Classes 1 (fun _ => f []) (if f [] then 1 else 0)
    by_cases hf : f []
    · exact ⟨univ,by simp [hf],fun _ => iff_of_true (mem_univ _) hf⟩
    exact ⟨∅,by simp [hf],fun n => by simp [hf]⟩
  | cons p L ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    obtain ⟨⟨⟨u,l⟩,cop⟩,r⟩ := h
    let _ : NeZero p := ⟨l.ne'⟩
    let _ : NeZero L.prod := ⟨(pos r).ne'⟩
    have a := individual u
    have x := product cop a (ih r (fun t => f (true::t)))
    have y := product cop (complement a) (ih r (fun t => f (false::t)))
    rw [List.prod_cons,weight]
    apply replace (add x y (fun _ i j => j.1 i.1))
    intro n
    cases t : test p n <;> simp [signals,t]

theorem first : Classes 230529299 FirstTest 227626259 := by
  have w : weight primes positive = 227626259 := by decide +kernel
  rw [←w]
  exact replace (count (L:=primes) (by decide) positive) matches_first

theorem second : Classes 230529299 PairTest 178020755 := by
  have w : weight primes pair = 178020755 := by decide +kernel
  rw [←w]
  exact replace (count (L:=primes) (by decide) pair) matches_pair

theorem branch1 : Classes 9 (fun n => n%3=2) 3 := by
  refine ⟨{2,5,8},by decide +kernel,?_⟩
  intro n
  have u : ∀ i : ZMod 9, i ∈ ({2,5,8} : Finset (ZMod 9)) ↔ i.val%3=2 := by decide +kernel
  rw [u,ZMod.val_natCast]
  omega

theorem branch2 : Classes 9 (fun n => n%9=4 ∨ n%9=7) 2 := by
  refine ⟨{4,7},by decide +kernel,?_⟩
  intro n
  have u : ∀ i : ZMod 9, i ∈ ({4,7} : Finset (ZMod 9)) ↔ i.val=4 ∨ i.val=7 := by decide +kernel
  rw [u,ZMod.val_natCast]

theorem exact_classes : Classes 2074763691 Condition 1038920287 :=
  add (product (by decide) branch1 first) (product (by decide) branch2 second)
    (by intro n a b; have := a.1; have := b.1;omega)

theorem majority : 2*1038920287>2074763691 := by decide

end Coupled.Count
