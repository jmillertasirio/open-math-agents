import All

/-!
# Size of the class set for the parity criterion

The nonzero squares have two preimages in a field of odd prime
order. Pairing the missed classes by CRT then gives the exact
count at the product modulus. The affine change of variable
from n to 210n+211 is a permutation there.
-/

namespace Oct.Shift.Count

open Finset

def Miss (L : List ℕ) (m k : ℕ) :=
  ∃ R : Finset (ZMod m), R.card=k ∧
    ∀ d : ℕ, (d:ZMod m)∈R ↔ ∀ p ∈ L, ¬Root p d

theorem one {p : ℕ} (a : p.Prime) (b : 2<p) :
    Miss [p] p ((p+1)/2) := by
  have : Fact p.Prime := ⟨a⟩
  have two : (2:ZMod p)≠0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp (show ¬p ∣ 2 by
      intro k; have := Nat.le_of_dvd (by decide) k; omega)
    simpa using h
  let f := fun x : ZMod p => x^2/(-2)
  let S : Finset (ZMod p) := univ.erase 0
  let T := S.image f
  have mem (x : ZMod p) : x∈S ↔ x≠0 := by simp [S]
  have fiber (y : ZMod p) (hy : y∈T) : (S.filter (fun x => f x=y)).card=2 := by
    obtain ⟨x,w,rfl⟩ := mem_image.mp hy
    have n := (mem x).mp w
    have ne : x ≠ -x := by
      intro e
      exact mul_ne_zero two n (by rw [two_mul,← eq_neg_iff_add_eq_zero];exact e)
    have eq : S.filter (fun z => f z=f x) = {x,-x} := by
      ext z
      rw [mem_filter,mem,mem_insert,mem_singleton]
      have h : f z=f x ↔ z^2=x^2 := by
        unfold f
        exact div_left_inj' (neg_ne_zero.mpr two)
      rw [h,sq_eq_sq_iff_eq_or_eq_neg]
      refine and_iff_right_of_imp ?_
      rintro (rfl|rfl)
      · exact n
      exact neg_ne_zero.mpr n
    rw [eq,card_pair ne]
  have s : S.card=p-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have count : S.card=T.card*2 := by
    calc
      S.card = ∑ y ∈ T, (S.filter (fun x => f x=y)).card :=
        card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)
      _ = ∑ _ ∈ T, 2 := sum_congr rfl fiber
      _ = _ := by simp
  refine ⟨univ \ T,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  intro d
  simp only [mem_sdiff,mem_univ,true_and,T,mem_image,mem,List.mem_singleton,forall_eq]
  unfold Root
  push_cast
  simp_rw [f,div_eq_iff (neg_ne_zero.mpr two),mul_comm (d:ZMod p)]

theorem join {L J : List ℕ} {m k a b : ℕ} (h : Nat.Coprime m k)
    (A : Miss L m a) (B : Miss J k b) : Miss (L++J) (m*k) (a*b) := by
  obtain ⟨R,rfl,r⟩ := A
  obtain ⟨S,rfl,s⟩ := B
  let e := ZMod.chineseRemainder h
  refine ⟨(R ×ˢ S).map e.symm.toEquiv.toEmbedding,by rw [card_map,card_product],?_⟩
  intro n
  have combine : (n:ZMod (m*k))∈(R ×ˢ S).map e.symm.toEquiv.toEmbedding ↔
      (n:ZMod m)∈R ∧ (n:ZMod k)∈S := by
    rw [mem_map]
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
  rw [combine,r,s]
  simp only [List.mem_append]
  exact ⟨fun x p hp => hp.elim (x.1 p) (x.2 p),fun f =>
    ⟨fun p h => f p (Or.inl h),fun p h => f p (Or.inr h)⟩⟩

theorem affine {L : List ℕ} {m k : ℕ} [NeZero m] (h : Nat.Coprime 210 m)
    (a : Miss L m k) :
    ∃ S : Finset (ZMod m), S.card=m-k ∧
      ∀ n : ℕ, (n:ZMod m) ∈ S ↔ ∃ p ∈ L, Root p (210*n+211) := by
  obtain ⟨R,rfl,r⟩ := a
  let e := (Units.mulLeft (ZMod.unitOfCoprime 210 h)).trans (Equiv.addRight 211)
  refine ⟨(univ \ R).map e.symm.toEmbedding,?_,?_⟩
  · rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  intro n
  have eq : e n= ((210*n+211:ℕ):ZMod m) := by
    change (↑(ZMod.unitOfCoprime 210 h) : ZMod m)*n+211=_
    rw [ZMod.coe_unitOfCoprime]
    push_cast
    rfl
  have test : (n:ZMod m)∈(univ \ R).map e.symm.toEmbedding ↔ e n∉R := by
    simp only [mem_map,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,u⟩
      change e.symm x=n at u
      rwa [←u,e.apply_symm_apply]
    intro v
    exact ⟨_,v,e.symm_apply_apply n⟩
  rw [test,eq,r]
  push Not
  rfl

def modulus : ℕ := 37142485912778388348805710030141970841371413285255004500443011785088150172212861

def omitted : ℕ := 18029808028877424083796820062887891250839053994783932416000000000000

set_option maxRecDepth 8192 in
theorem total : Miss primes modulus omitted := by
  have p11 := one (p:=11) (by decide +kernel) (by decide)
  have p13 := one (p:=13) (by decide +kernel) (by decide)
  have t11_13 := join (by decide) p11 p13
  have p17 := one (p:=17) (by decide +kernel) (by decide)
  have t11_17 := join (by decide) t11_13 p17
  have p19 := one (p:=19) (by decide +kernel) (by decide)
  have p23 := one (p:=23) (by decide +kernel) (by decide)
  have t19_23 := join (by decide) p19 p23
  have p29 := one (p:=29) (by decide +kernel) (by decide)
  have t19_29 := join (by decide) t19_23 p29
  have t11_29 := join (by decide) t11_17 t19_29
  have p31 := one (p:=31) (by decide +kernel) (by decide)
  have p37 := one (p:=37) (by decide +kernel) (by decide)
  have t31_37 := join (by decide) p31 p37
  have p41 := one (p:=41) (by decide +kernel) (by decide)
  have t31_41 := join (by decide) t31_37 p41
  have p43 := one (p:=43) (by decide +kernel) (by decide)
  have p47 := one (p:=47) (by decide +kernel) (by decide)
  have t43_47 := join (by decide) p43 p47
  have t31_47 := join (by decide) t31_41 t43_47
  have t11_47 := join (by decide) t11_29 t31_47
  have p53 := one (p:=53) (by decide +kernel) (by decide)
  have p59 := one (p:=59) (by decide +kernel) (by decide)
  have t53_59 := join (by decide) p53 p59
  have p61 := one (p:=61) (by decide +kernel) (by decide)
  have t53_61 := join (by decide) t53_59 p61
  have p67 := one (p:=67) (by decide +kernel) (by decide)
  have p71 := one (p:=71) (by decide +kernel) (by decide)
  have t67_71 := join (by decide) p67 p71
  have t53_71 := join (by decide) t53_61 t67_71
  have p73 := one (p:=73) (by decide +kernel) (by decide)
  have p79 := one (p:=79) (by decide +kernel) (by decide)
  have t73_79 := join (by decide) p73 p79
  have p83 := one (p:=83) (by decide +kernel) (by decide)
  have t73_83 := join (by decide) t73_79 p83
  have p89 := one (p:=89) (by decide +kernel) (by decide)
  have p97 := one (p:=97) (by decide +kernel) (by decide)
  have t89_97 := join (by decide) p89 p97
  have t73_97 := join (by decide) t73_83 t89_97
  have t53_97 := join (by decide) t53_71 t73_97
  have t11_97 := join (by decide) t11_47 t53_97
  have p101 := one (p:=101) (by decide +kernel) (by decide)
  have p103 := one (p:=103) (by decide +kernel) (by decide)
  have t101_103 := join (by decide) p101 p103
  have p107 := one (p:=107) (by decide +kernel) (by decide)
  have t101_107 := join (by decide) t101_103 p107
  have p109 := one (p:=109) (by decide +kernel) (by decide)
  have p113 := one (p:=113) (by decide +kernel) (by decide)
  have t109_113 := join (by decide) p109 p113
  have p127 := one (p:=127) (by decide +kernel) (by decide)
  have t109_127 := join (by decide) t109_113 p127
  have t101_127 := join (by decide) t101_107 t109_127
  have p131 := one (p:=131) (by decide +kernel) (by decide)
  have p137 := one (p:=137) (by decide +kernel) (by decide)
  have t131_137 := join (by decide) p131 p137
  have p139 := one (p:=139) (by decide +kernel) (by decide)
  have t131_139 := join (by decide) t131_137 p139
  have p149 := one (p:=149) (by decide +kernel) (by decide)
  have p151 := one (p:=151) (by decide +kernel) (by decide)
  have t149_151 := join (by decide) p149 p151
  have t131_151 := join (by decide) t131_139 t149_151
  have t101_151 := join (by decide) t101_127 t131_151
  have p157 := one (p:=157) (by decide +kernel) (by decide)
  have p163 := one (p:=163) (by decide +kernel) (by decide)
  have t157_163 := join (by decide) p157 p163
  have p167 := one (p:=167) (by decide +kernel) (by decide)
  have t157_167 := join (by decide) t157_163 p167
  have p173 := one (p:=173) (by decide +kernel) (by decide)
  have p179 := one (p:=179) (by decide +kernel) (by decide)
  have t173_179 := join (by decide) p173 p179
  have t157_179 := join (by decide) t157_167 t173_179
  have p181 := one (p:=181) (by decide +kernel) (by decide)
  have p191 := one (p:=191) (by decide +kernel) (by decide)
  have t181_191 := join (by decide) p181 p191
  have p193 := one (p:=193) (by decide +kernel) (by decide)
  have t181_193 := join (by decide) t181_191 p193
  have p197 := one (p:=197) (by decide +kernel) (by decide)
  have p199 := one (p:=199) (by decide +kernel) (by decide)
  have t197_199 := join (by decide) p197 p199
  have t181_199 := join (by decide) t181_193 t197_199
  have t157_199 := join (by decide) t157_179 t181_199
  have t101_199 := join (by decide) t101_151 t157_199
  have t11_199 := join (by decide) t11_97 t101_199
  exact t11_199

theorem proportion : 2060059976971*omitted < modulus ∧ modulus < 2060059976972*omitted := by
  decide +kernel

theorem exact_classes :
    ∃ S : Finset (ZMod modulus), S.card=37142485912760358540776832606058174021308525394004165446448227852672150172212861 ∧
      ∀ n : ℕ, (n:ZMod modulus) ∈ S ↔ ∃ p ∈ primes, Root p (210*n+211) := by
  have : NeZero modulus := ⟨by decide⟩
  exact affine (by decide) total

theorem guaranteed :
    ∃ S : Finset (ZMod modulus), S.card=37142485912760358540776832606058174021308525394004165446448227852672150172212861 ∧
      ∀ n : ℕ, (n:ZMod modulus) ∈ S →
        ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  obtain ⟨S,c,h⟩ := exact_classes
  refine ⟨S,c,?_⟩
  intro n q
  obtain ⟨p,g,r⟩ := (h n).mp q
  exact at_index (checked (eligible_at n) p g r)

end Oct.Shift.Count
