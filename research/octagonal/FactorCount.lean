import Signatures
import Diagonal

/-!
# Counting after including prime squares

When working modulo p², there are p copies of each nonzero
class at p. The zero class has only p-1 permissible lifts in
a counterexample, since p² dividing the norm suffices by itself.
-/

namespace Oct.Shift.Network.Second

open Finset

theorem finval {m : ℕ} [NeZero m] (n : ℕ) :
    ((ZMod.finEquiv m).symm (n : ZMod m)).val=n%m := by
  cases m with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ m => exact ZMod.val_natCast (m+1) n

theorem lift {P : ℕ → Prop} {p a : ℕ} [NeZero p] (A : Size P p a) :
    Size P (p^2) (a*p) := by
  obtain ⟨R,rfl,r⟩ := A
  rw [sq]
  let e : ZMod (p*p) ≃ Fin p × ZMod p :=
    (ZMod.finEquiv (p*p)).symm.toEquiv.trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv p).toEquiv))
  have low (n : ℕ) : (e n).2=(n:ZMod p) := by
    apply (ZMod.finEquiv p).symm.injective
    change (ZMod.finEquiv p).symm ((ZMod.finEquiv p)
      (((ZMod.finEquiv (p*p)).symm (n : ZMod (p*p))).modNat))=_
    rw [RingEquiv.symm_apply_apply]
    apply Fin.ext
    change ((ZMod.finEquiv (p*p)).symm (n : ZMod (p*p))).val%p=_
    rw [finval,finval,Nat.mod_mod_of_dvd _ (dvd_mul_left p p)]
  refine ⟨(univ ×ˢ R).map e.symm.toEmbedding,?_,fun n => ?_⟩
  · rw [card_map,card_product,card_univ,Fintype.card_fin,mul_comm]
  rw [mem_map]
  constructor
  · rintro ⟨x,h,g⟩
    change e.symm x=n at g
    rw [←e.apply_symm_apply x,g,mem_product,low] at h
    exact (r n).mp h.2
  intro h
  exact ⟨e n,mem_product.mpr ⟨mem_univ _,by rw [low,r];exact h⟩,e.symm_apply_apply _⟩

theorem once (p : ℕ) [NeZero p] : Size (fun d => p∣d ∧ ¬p^2∣d) (p^2) (p-1) := by
  obtain ⟨S,k,h⟩ := lift (zero p)
  rw [one_mul] at k
  have f : 0∈S := by simpa using (h 0).mpr (dvd_zero p)
  refine ⟨S.erase 0,by rw [card_erase_of_mem f,k],?_⟩
  intro d
  rw [mem_erase,ne_eq,ZMod.natCast_eq_zero_iff,h,and_comm]

def marked : List Row → List ℕ → ℕ
  | [], _ => 1
  | (p,S)::L, B =>
    if p∈B then (p-1)/2*p * marked L B
    else (p-1)/2*p * marked L B + (p-1) * marked L (S++B)

def Thin (L : List Row) (B : List ℕ) (d : ℕ) :=
  Free L B d ∧ ∀ r ∈ L, ¬r.1^2∣d

theorem split {p d : ℕ} {S B : List ℕ} {L : List Row} :
    Thin ((p,S)::L) B d ↔
      if p∈B then Cold p d ∧ Thin L B d
      else (Cold p d ∧ Thin L B d) ∨ ((p∣d ∧ ¬p^2∣d) ∧ Thin L (S++B) d) := by
  have avoid (h : Cold p d) : ¬p^2∣d := fun e => h.2 (dvd_trans (dvd_pow_self p (by decide : 2≠0)) e)
  simp only [Thin,Free,List.forall_mem_cons]
  split
  · exact ⟨fun ⟨⟨t,h⟩,_,q⟩ => ⟨t,h,q⟩,fun ⟨t,h,q⟩ => ⟨⟨t,h⟩,avoid t,q⟩⟩
  constructor
  · rintro ⟨(⟨t,h⟩|⟨t,h⟩),b,q⟩
    · exact Or.inl ⟨t,h,q⟩
    exact Or.inr ⟨⟨t,b⟩,h,q⟩
  rintro (⟨t,h,q⟩|⟨⟨t,b⟩,h,q⟩)
  · exact ⟨Or.inl ⟨t,h⟩,avoid t,q⟩
  exact ⟨Or.inr ⟨t,h⟩,b,q⟩

theorem counted {L : List Row} (e : legal L=true) (B : List ℕ) :
    Size (Thin L B) ((L.map Prod.fst).prod^2) (marked L B) := by
  induction L generalizing B with
  | nil =>
    change Size _ 1 1
    exact ⟨{0},card_singleton _,fun n => by
      simp only [Thin,Free,List.not_mem_nil,false_implies,implies_true,and_true,mem_singleton]
      exact iff_of_true (Subsingleton.elim _ _) trivial⟩
  | cons h L ih =>
    obtain ⟨p,S⟩ := h
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨a,g,c⟩,k⟩ := e
    have co : 0<(L.map Prod.fst).prod := by
      by_contra! z
      have eq : (L.map Prod.fst).prod=0 := by omega
      simp [eq] at c
      omega
    let _ : NeZero p := ⟨by omega⟩
    have w : Nat.Coprime (p^2) ((L.map Prod.fst).prod^2) :=
      (c.pow_left 2).pow_right 2
    let _ : NeZero (p^2*(L.map Prod.fst).prod^2) := ⟨by positivity⟩
    have d := times w (lift (half a g)) (ih k B)
    simp only [List.map_cons,List.prod_cons,marked,mul_pow]
    by_cases f : p∈B
    · rw [if_pos f,show Thin ((p,S)::L) B=(fun d => Cold p d ∧ Thin L B d) from
        funext fun _ => propext (by rw [split,if_pos f])]
      exact d
    rw [if_neg f]
    have r := times w (once p) (ih k (S++B))
    rw [show Thin ((p,S)::L) B=(fun d =>
      (Cold p d ∧ Thin L B d) ∨ ((p∣d ∧ ¬p^2∣d) ∧ Thin L (S++B) d)) from
        funext fun _ => propext (by rw [split,if_neg f])]
    exact plus (fun _ u v => u.1.2 v.1.1) d r

def omitted : ℕ :=
  393503846204857751642139956935805630667066101469662754205077798637707594242780409321528455250521376143976273077162398953419188268433408000000000000

def covered : ℕ :=
  1379564259780547524457563084309324834417476850213590122313743583640643026985028559697579780257629411448340645775995296396346705982083505167726493643569493805321

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem evaluate : marked rows [23]=omitted := by decide +kernel

theorem proportion :
    3505846951906*omitted < Count.modulus^2 ∧
    Count.modulus^2 < 3505846951907*omitted ∧
    100*omitted < 97*remaining*Count.modulus := by decide +kernel

def Accepts (d : ℕ) := Applies d ∨ ∃ p ∈ primes, p^2∣d

theorem meaning (d : ℕ) : ¬Thin rows [23] d ↔ Accepts d := by
  unfold Thin Accepts Applies
  rw [read sorted valid,←labels]
  rw [not_and_or]
  apply or_congr Iff.rfl
  push Not
  constructor
  · rintro ⟨r,i,h⟩
    exact ⟨r.1,List.mem_map_of_mem i,h⟩
  rintro ⟨p,i,h⟩
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp i
  exact ⟨r,t,h⟩

theorem exact_classes :
    ∃ S : Finset (ZMod (Count.modulus^2)), S.card=covered ∧
      ∀ n : ℕ, (n:ZMod (Count.modulus^2)) ∈ S ↔ Accepts (210*n+211) := by
  have a := counted valid [23]
  rw [modulus,evaluate] at a
  let _ : NeZero Count.modulus := ⟨by decide⟩
  obtain ⟨S,c,h⟩ := shift (by decide) a
  rw [show Count.modulus^2-omitted=covered by decide +kernel] at c
  exact ⟨S,c,fun n => (h n).trans (meaning _)⟩

theorem reduce {d : ℕ} (h : Eligible d) (t : Accepts d) : Applies d ∨ Equation d := by
  rcases t with a|⟨p,hp,e⟩
  · exact Or.inl a
  apply Or.inr
  apply Lattice.Similitude.repeated h
  intro s
  rw [interval,List.mem_filter,decide_eq_true_eq] at hp
  exact Nat.squarefree_iff_prime_squarefree.mp s p hp.2.2 (by rw [←sq];exact e)

end Oct.Shift.Network.Second
