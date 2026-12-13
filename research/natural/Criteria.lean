import Original

/-!
# Independent congruence tests

The argument of the quadratic-character test is −(12n+2). A zero
residue does not count as a success. Count the classes that miss every
test by pairing their remainders with the Chinese remainder theorem.
-/

namespace NaturalIndices

def Hit (p n : ℕ) : Prop :=
  12*(n:ZMod p)+2 ≠ 0 ∧ IsSquare (-(12*(n:ZMod p)+2))

def squares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image (fun x => x*x)

theorem square_mem {p : ℕ} [NeZero p] {x : ZMod p} : x∈squares p ↔ IsSquare x := by
  simp only [squares,Finset.mem_image,Finset.mem_univ,true_and,IsSquare]
  exact exists_congr (fun _ => eq_comm)

def misses (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun i => ¬(12*i+2 ≠ 0 ∧ -(12*i+2)∈squares p))

theorem mem_misses (p n : ℕ) [NeZero p] : (n:ZMod p)∈misses p ↔ ¬Hit p n := by
  simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and,square_mem,Hit]

theorem transfer {p n : ℕ} [NeZero p] {L : List ℤ}
    (table : ∀ i : Fin p, (i.val:ZMod p)∉misses p → (12*(i.val:ℤ)+2)%p∈L)
    (h : Hit p n) : (12*(n:ℤ)+2)%p∈L := by
  have f := table ⟨n%p,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
  dsimp only at f
  rw [ZMod.natCast_mod,mem_misses,not_not] at f
  have e : ((n%p:ℕ):ℤ) ≡ n [ZMOD (p:ℤ)] := by rw [Int.ModEq,Int.natCast_emod,Int.emod_emod]
  have eq : (12*((n%p:ℕ):ℤ)+2)%p=(12*(n:ℤ)+2)%p := (e.mul_left 12).add_right 2
  rw [←eq]
  exact f h

structure Window (m : ℕ) where
  tests : List ℕ
  rest : Finset (ZMod m)
  omitted : ∀ n : ℕ, (n:ZMod m)∈rest ↔ ∀ p ∈ tests, ¬Hit p n

def single (p : ℕ) [NeZero p] : Window p :=
  ⟨[p],misses p,by intro n; simp [mem_misses]⟩

def join {m k : ℕ} (A : Window m) (B : Window k) (h : Nat.Coprime m k) : Window (m*k) where
  tests := A.tests ++ B.tests
  rest := (A.rest ×ˢ B.rest).map (ZMod.chineseRemainder h).symm.toEquiv.toEmbedding
  omitted := by
    intro n
    let e := ZMod.chineseRemainder h
    have combine : (n:ZMod (m*k))∈(A.rest ×ˢ B.rest).map e.symm.toEquiv.toEmbedding ↔
        (n:ZMod m)∈A.rest ∧ (n:ZMod k)∈B.rest := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨v,hv,hv'⟩
        change e.symm v=n at hv'
        have eq : v=((n:ZMod m),(n:ZMod k)) := by rw [←e.apply_symm_apply v,hv',map_natCast];rfl
        rw [eq,Finset.mem_product] at hv
        exact hv
      intro s
      refine ⟨((n:ZMod m),(n:ZMod k)),Finset.mem_product.mpr s,?_⟩
      change e.symm (n : ZMod m × ZMod k)=n
      rw [map_natCast]
    rw [combine,A.omitted,B.omitted]
    simp only [List.mem_append]
    exact ⟨fun x p hp => hp.elim (x.1 p) (x.2 p),fun f =>
      ⟨fun p h => f p (Or.inl h),fun p h => f p (Or.inr h)⟩⟩

theorem join_card {m k : ℕ} (A : Window m) (B : Window k) (h : Nat.Coprime m k) :
    (join A B h).rest.card=A.rest.card*B.rest.card := by
  rw [join,Finset.card_map,Finset.card_product]

def Window.proved {m : ℕ} (A : Window m) := ∀ n : ℕ, (n:ZMod m)∉A.rest → 0<OeisA160324.a n

theorem Window.of_hit {m : ℕ} {A : Window m} (H : A.proved)
    {n : ℕ} (h : ∃ p ∈ A.tests, Hit p n) : 0<OeisA160324.a n := by
  obtain ⟨p,hp,k⟩ := h
  exact H n (fun x => (A.omitted n).mp x _ hp k)

theorem single_ok {p : ℕ} [NeZero p] (H : ∀ {n : ℕ}, Hit p n → 0<OeisA160324.a n) :
    (single p).proved := by
  intro n h
  change (n:ZMod p)∉misses p at h
  rw [mem_misses,not_not] at h
  exact H h

theorem join_ok {m k : ℕ} {A : Window m} {B : Window k} {h : Nat.Coprime m k}
    (x : A.proved) (y : B.proved) : (join A B h).proved := by
  intro n g
  by_cases a : (n:ZMod m)∈A.rest
  · apply y
    intro b
    apply g
    rw [(join A B h).omitted]
    intro p hp
    exact (List.mem_append.mp hp).elim ((A.omitted n).mp a p) ((B.omitted n).mp b p)
  exact x _ a

theorem size_of {m : ℕ} [NeZero m] (A : Window m) :
    (Finset.univ \ A.rest).card=m-A.rest.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ZMod.card]

theorem Window.distinct_classes {m : ℕ} [NeZero m] {A : Window m} (H : A.proved) {n : ℕ} (h : (n:ZMod m) ∈ Finset.univ \ A.rest) :
    Ordinary n := (counted_iff n).mp (H n (Finset.mem_sdiff.mp h).2)

theorem Window.left_over {m : ℕ} {A : Window m} (proved : A.proved) : (∀ n, 0<OeisA160324.a n) ↔
    ∀ n : ℕ, 1000000000<n → (n:ZMod m)∈A.rest →
      ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
        (|a-b|=1 ∨ |a-b|%4=3) := by
  constructor
  · exact fun H n _ _ => (norm_iff n).mp (H n)
  intro H n
  by_cases l : 1000000000<n
  · by_cases r : (n:ZMod m)∈A.rest
    · exact (norm_iff n).mpr (H n l r)
    exact proved _ r
  exact initial (by omega)

end NaturalIndices
