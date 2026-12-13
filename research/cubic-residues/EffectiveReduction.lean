import OMAReductions.R_oeis_a123365_R1

-- Reduction oeis-a123365.R1.H1.R2 of step oeis-a123365.R1.H1
-- Credit: @jmillertasirio

/-!
A123365. Effective finiteness and two modular tests

The earlier odd branch by @Ixionnyu (PR 274888) observes that a fixed
number of distinct inert primes permits only finitely many solutions.
Here we give an explicit upper bound. For t distinct primes, every
remaining modulus is between 10^29 and ((3t+2) 2^t)^(9^t).

Make two labelled entries q and Q=q^e for each prime. For a threshold L
replace C(Q)/Q by its exact value when Q<L, by q²/(q²+q+1) when
q<L≤Q, and by one otherwise. The product changes by at most t/L.
Its denominator Y is prime to 3. A nonzero integral gap then forces
L ≤ (3t+2) Y whenever L is an entry. The denominator is at most 2^t
times the square of the product of the strictly smaller entries. Induct
by removing a largest entry. The same bound with 3 replaced by p+2
works for the mixed equation with fixed split prime p.

The local counts give the exact order of 3 in n+2 and the next
ternary digit. They also replace the equation by a single equivalent
modular product test with no divisions. The two remaining problems
are finite arithmetic tests at each t, with unbounded t. The size
bound alone does not make exhaustive search practical.

Source https://oeis.org/A123365
-/

/- The local input consists of powerBounds from the merged
oeis-a123365.R1.H2.R1 reduction and the recurrence and local_counts
from its H1.R1 child (PR 217275), with a new namespace. -/

namespace OMA.CubeThreshold
open OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

theorem powerBounds (q e : ℕ) (prime : q.Prime) (residue : q % 3 = 2) (positive : 1 ≤ e) :
    q ^ (e - 1) * (q - 1) + 1 ≤ cubes (q ^ e) ∧
    (2 ≤ e → cubes (q ^ e) ≤ q ^ (e - 1) * (q - 1) + q ^ (e - 2)) := by
  classical
  let : NeZero (q ^ e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let : Fact (1 < q ^ e) := ⟨one_lt_pow' prime.one_lt (by omega)⟩
  have cardUnits : Nat.card (ZMod (q ^ e))ˣ = q ^ (e - 1) * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow prime positive]
  have copQ : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have copPred : (q - 1).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have cop : (Nat.card (ZMod (q ^ e))ˣ).Coprime 3 := by
    rw [cardUnits]
    exact (copQ.pow_left _).mul_left copPred
  have cover : Set.range (fun u : (ZMod (q ^ e))ˣ => u ^ 3) = Set.univ :=
    Set.range_eq_univ.mpr (powCoprime cop).surjective
  let nonunits := {y : ZMod (q ^ e) | ∃ x : ZMod (q ^ e), ¬ IsUnit x ∧ x ^ 3 = y}
  have inhabited : Nonempty nonunits := ⟨⟨0, 0, not_isUnit_zero, by simp⟩⟩
  have lower : 0 < Nat.card nonunits := Nat.card_pos_iff.mpr ⟨inhabited, inferInstance⟩
  have sum : cubes (q ^ e) = q ^ (e - 1) * (q - 1) + Nat.card nonunits := by
    rw [L4_cubes_decomp, cover, Nat.card_univ, cardUnits]
  rw [sum]
  exact ⟨by omega, fun he => Nat.add_le_add_left (L7_nonunitCubes_pow q e prime he) _⟩

/- The prime-power recurrence and its counting argument below are adapted
from @sturdy4days' Apache-2.0 A123365 proof, commit
09c33e525b9ca8d63b2097c01a37b6ffc88973ed, research/A123365/CubeCounts.lean. -/
theorem inert_power_recurrence {q : ℕ} (hq : q.Prime) (hm : q%3=2) (b : ℕ) :
    cubes (q^(b+3)) = (q^(b+3)).totient + cubes (q^b) := by
  classical
  let unitSet (n : ℕ) := Set.range (Units.val : (ZMod n)ˣ → ZMod n)
  let cubeSet (n : ℕ) := Set.range (fun x : ZMod n => x^3)

  have unitSet_card (n : ℕ) [NeZero n] : (unitSet n).ncard = n.totient := by
    dsimp only [unitSet]
    rw [Set.ncard_range_of_injective Units.val_injective,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

  have unitSet_subset {n : ℕ} [NeZero n] (h : n.totient.Coprime 3) :
      unitSet n ⊆ cubeSet n := by
    have card : Nat.card (ZMod n)ˣ = n.totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := (powCoprime (card ▸ h : (Nat.card (ZMod n)ˣ).Coprime 3)).surjective u
    exact ⟨v,congrArg Units.val hv⟩

  have inert_totient_coprime {n : ℕ} (hn : 0 < n) (h : ∀ q ∈ n.primeFactors, q%3=2) :
      n.totient.Coprime 3 := by
    rw [Nat.totient_eq_prod_factorization hn.ne']
    apply Nat.Coprime.prod_left
    intro q hq
    have hm := h q hq
    exact Nat.coprime_mul_iff_left.mpr ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ q by omega)).symm.pow_left _, (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ q-1 by omega)).symm⟩

  let scaleCubes (q b : ℕ) (x : ZMod (q^b)) : ZMod (q^(b+3)) :=
    ((q^3*x.val : ℕ) : ZMod (q^(b+3)))

  have scaleCubes_inj {q b : ℕ} (hq : 0 < q) : Function.Injective (scaleCubes q b) := by
    let : NeZero q := ⟨hq.ne'⟩
    intro x y eq
    have bound (v : ZMod (q^b)) : q^3*v.val < q^(b+3) := by
      rw [show b+3=3+b by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left v.val_lt (pow_pos hq _)
    have inj := congrArg ZMod.val eq
    change (((q^3*x.val : ℕ) : ZMod (q^(b+3)))).val = (((q^3*y.val : ℕ) : ZMod (q^(b+3)))).val at inj
    rw [ZMod.val_natCast_of_lt (bound _), ZMod.val_natCast_of_lt (bound _)] at inj
    exact ZMod.val_injective (q^b) (Nat.eq_of_mul_eq_mul_left (pow_pos hq _) inj)

  have scale_rep {q b t : ℕ} (hq : 0 < q) :
      scaleCubes q b (t : ZMod (q^b)) = ((q^3*t : ℕ) : ZMod (q^(b+3))) := by
    let : NeZero q := ⟨hq.ne'⟩
    dsimp only [scaleCubes]
    rw [ZMod.val_natCast]
    have vanish : ((q^3*q^b : ℕ) : ZMod (q^(b+3))) = 0 := by
      rw [← pow_add, show 3+b=b+3 by omega, ZMod.natCast_self]
    calc
      _ = ((q^3*(t%q^b) + (q^3*q^b)*(t/q^b) : ℕ) : ZMod (q^(b+3))) := by
        rw [Nat.cast_add, Nat.cast_mul (q^3*q^b), vanish, zero_mul, add_zero]
      _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

  let : NeZero q := ⟨hq.ne_zero⟩
  let units := unitSet (q^(b+3))
  let multiples := scaleCubes q b '' cubeSet (q^b)
  have unitCubes : units ⊆ cubeSet (q^(b+3)) :=
    unitSet_subset (inert_totient_coprime (pow_pos hq.pos _) (by
      intro p hp
      have ep : p=q := by simpa [Nat.primeFactors_prime_pow (by omega : b+3≠0) hq] using hp
      rwa [ep]))
  have unionEq : cubeSet (q^(b+3)) = units ∪ multiples := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      by_cases uv : IsUnit v
      · obtain ⟨u,rfl⟩ := uv
        exact Or.inl ⟨u^3,rfl⟩
      · have qdiv : q ∣ v.val := by
          by_contra bad
          apply uv
          rw [← ZMod.natCast_zmod_val v]
          exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0 < b+3)).mpr bad
        obtain ⟨t,ht⟩ := qdiv
        refine Or.inr ⟨((t^3 : ℕ) : ZMod (q^b)), ⟨t,by simp⟩,?_⟩
        change scaleCubes q b ((t^3 : ℕ) : ZMod (q^b)) = v^3
        rw [scale_rep hq.pos, ← ZMod.natCast_zmod_val v, ht, ← Nat.cast_pow, mul_pow]
    · rintro (hu|⟨_,⟨v,rfl⟩,rfl⟩)
      · exact unitCubes hu
      · refine ⟨((q*v.val : ℕ) : ZMod (q^(b+3))),?_⟩
        change (((q*v.val : ℕ) : ZMod (q^(b+3))))^3 = scaleCubes q b (v^3)
        conv_rhs => rw [← ZMod.natCast_zmod_val v, ← Nat.cast_pow, scale_rep hq.pos]
        rw [← Nat.cast_pow, mul_pow]
  have disj : Disjoint units multiples := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu⟩ ⟨y,_,rfl⟩
    have isunit : IsUnit (((q^3*y.val : ℕ) : ZMod (q^(b+3)))) := by
      change IsUnit (scaleCubes q b y)
      rw [← hu]
      exact u.isUnit
    have non := (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0 < b+3)).mp isunit
    exact non (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3≠0)) y.val)
  change (cubeSet (q^(b+3))).ncard = _
  rw [unionEq, Set.ncard_union_eq disj]
  change (unitSet (q^(b+3))).ncard + (scaleCubes q b '' cubeSet (q^b)).ncard = _
  rw [unitSet_card, Set.ncard_image_of_injective _ (scaleCubes_inj hq.pos)]
  rfl

theorem local_counts (q : Nat) (prime : q.Prime) (res : q%3=2) :
    (cubes (q^0) = 1) ∧ (cubes (q^1) = q) ∧ (cubes (q^2) = q^2-q+1) ∧
    (∀ i, cubes (q^(i+3)) = q^(i+2)*(q-1) + cubes (q^i)) := by
  have lower := prime.two_le
  have base := powerBounds q 1 prime res (by decide)
  have cap := L2_cubes_le q prime.pos
  have two := powerBounds q 2 prime res (by decide)
  have twoCap := two.2 (by decide)
  have twoLow := two.1
  simp only [show 2-1=1 by decide, show 2-2=0 by decide, Nat.pow_one,Nat.pow_zero] at twoCap twoLow
  have product : q*(q-1)+q=q^2 := by
    have pos : q-1+1=q := by omega
    calc q*(q-1)+q = q*(q-1+1) := by ring
         _ = q^2 := by rw [pos]; ring
  refine ⟨by simpa using L1_cubes_one, ?_, by omega, ?_⟩
  · simp only [Nat.pow_one] at base ⊢
    have lo := base.1
    simp only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at lo
    omega
  · intro i
    rw [inert_power_recurrence prime res, Nat.totient_prime_pow_succ prime (i+2)]

end OMA.CubeThreshold

namespace OMA.CubeThreshold

open Finset

/-!
If two local fractions differ by at most 1/L and both lie in [0,1],
the products differ by at most t/L. We keep all denominators cleared.
-/

theorem productError (s : Finset ℕ) (x y u v : ℕ → ℕ) (L : ℕ)
    (cx : ∀ i ∈ s, x i ≤ y i) (cu : ∀ i ∈ s, u i ≤ v i)
    (err : ∀ i ∈ s, L*(x i*v i) ≤ L*(u i*y i)+y i*v i) :
    L*((∏ i ∈ s, x i)*(∏ i ∈ s, v i)) ≤
    L*((∏ i ∈ s, u i)*(∏ i ∈ s, y i))+s.card*((∏ i ∈ s, y i)*(∏ i ∈ s, v i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have xu := cx a (by simp)
    have xu' : ∀ i ∈ s, x i ≤ y i := fun i h => cx i (by simp [h])
    have uv : ∀ i ∈ s, u i ≤ v i := fun i h => cu i (by simp [h])
    have base := ih xu' uv (fun i h => err i (by simp [h]))
    have up := prod_le_prod (fun i _ => Nat.zero_le _) uv
    have step := err a (by simp)
    rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    linarith only [Nat.mul_le_mul_left (x a*v a) base,
      Nat.mul_le_mul_right ((∏ i ∈ s, u i)*(∏ i ∈ s, y i)) step,
      Nat.mul_le_mul_left (y a*v a*(∏ i ∈ s, y i)) up,
      Nat.mul_le_mul_right (s.card*v a*(∏ i ∈ s, y i)*(∏ i ∈ s, v i)) xu]

/-- A nonzero integer gap costs at least one. This bounds L in
terms of the denominator of the approximate product. -/
theorem integerGap {A B C n X Y L t : ℕ} (np : 0 < n) (small : L ≤ n)
    (hit : A*C = B*n+2) (ne : A*X ≠ B*Y)
    (left : L*(X*n) ≤ L*(C*Y)+t*(Y*n))
    (right : L*(C*Y) ≤ L*(X*n)+t*(n*Y)) :
    L ≤ (A*t+2)*Y := by
  apply (Nat.mul_le_mul_right_iff np).mp
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : A*X+1 ≤ B*Y := h
    linarith only [Nat.mul_le_mul_right (L*n) h',Nat.mul_le_mul_left A right,
      congrArg (fun z => L*Y*z) hit,Nat.zero_le (L*Y),Nat.zero_le (n*Y)]
  · have h' : B*Y+1 ≤ A*X := h
    linarith only [Nat.mul_le_mul_right (L*n) h',Nat.mul_le_mul_left A left,
      congrArg (fun z => L*Y*z) hit,Nat.mul_le_mul_left Y small]

theorem approximate {q Q c L : ℕ} (hq : 2 ≤ q) (cp : c ≤ Q)
    (lower : q^2*Q ≤ (q^2+q+1)*c)
    (upper : (q^2+q+1)*c ≤ q^2*Q+(q^2+q+1)) :
    let x := if Q<L then c else if q<L then q^2 else 1
    let y := if Q<L then Q else if q<L then q^2+q+1 else 1
    x ≤ y ∧ L*(x*Q) ≤ L*(c*y)+y*Q ∧ L*(c*y) ≤ L*(x*Q)+Q*y := by
  dsimp only
  by_cases exactQ : Q<L
  · rw [if_pos exactQ,if_pos exactQ]
    exact ⟨cp,by omega,by omega⟩
  rw [if_neg exactQ,if_neg exactQ]
  by_cases mid : q<L
  · rw [if_pos mid,if_pos mid]
    exact ⟨by omega,by linarith only [Nat.mul_le_mul_left L lower,Nat.zero_le ((q^2+q+1)*Q)],
      by linarith only [Nat.mul_le_mul_left L upper,
        Nat.mul_le_mul_right (q^2+q+1) (le_of_not_gt exactQ)]⟩
  rw [if_neg mid,if_neg mid]
  have h : q*Q ≤ q*c+Q := by
    apply (Nat.mul_le_mul_left_iff (show 0 < q^2+q+1 by omega)).mp
    linarith only [Nat.mul_le_mul_left q lower,Nat.zero_le Q]
  refine ⟨le_rfl,?_,by linarith only [Nat.mul_le_mul_left L cp,Nat.zero_le Q]⟩
  linarith only [h,Nat.mul_le_mul_right (Q-c) (le_of_not_gt mid),
    congrArg (fun z => L*z) (Nat.sub_add_cancel cp),
    congrArg (fun z => q*z) (Nat.sub_add_cancel cp)]

/-- A list of positive integers, each bounded by K times the square
of the product of all strictly smaller entries, has bounded product.
The index set keeps repeated entries separate. -/
theorem staircase {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ) (K : ℕ)
    (pos : ∀ i ∈ s, 1 ≤ v i)
    (cut : ∀ i ∈ s, v i ≤ K*(∏ j ∈ s with v j < v i, v j)^2) :
    K * (∏ i ∈ s, v i)^2 ≤ K^(3^s.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with zero|nonempty
    · subst s
      simp
    obtain ⟨a,ha,maximal⟩ := s.exists_max_image v nonempty
    have pos' : ∀ i ∈ s.erase a, 1 ≤ v i := fun i h => pos i (mem_erase.mp h).2
    have prev := ih (s.erase a) (erase_ssubset ha) pos' (by
      intro i h
      have le := maximal i (mem_erase.mp h).2
      have eq : (s.erase a).filter (fun j => v j < v i) = s.filter (fun j => v j < v i) := by
        ext j
        simp only [mem_filter,mem_erase]
        by_cases h : j=a
        · subst j; simp [not_lt.mpr le]
        · simp [h]
      rw [eq]
      exact cut i (mem_erase.mp h).2)
    have subset : s.filter (fun j => v j < v a) ⊆ s.erase a := by
      intro j h
      obtain ⟨hj,lt⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨by rintro rfl; omega,hj⟩
    have bound : v a ≤ K*(∏ j ∈ s.erase a, v j)^2 := by
      apply le_trans (cut a ha)
      exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (prod_le_prod_of_subset_of_one_le subset (fun _ _ => Nat.zero_le _)
          (fun j h _ => pos' j h)) _)
    have card : s.card=(s.erase a).card+1 := (card_erase_add_one ha).symm
    rw [← mul_prod_erase s v ha,card,Nat.pow_succ 3 (s.erase a).card, pow_mul]
    calc
      _ ≤ K*((K*(∏ j ∈ s.erase a, v j)^2)*(∏ j ∈ s.erase a, v j))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ bound) _)
      _ = (K*(∏ j ∈ s.erase a, v j)^2)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left prev _

theorem denominator {s : Finset ℕ} {u : ℕ → ℕ} {L : ℕ}
    (pos : ∀ q ∈ s, 1 ≤ u q) (qp : ∀ q ∈ s, 2 ≤ q) :
    let v : ℕ × Bool → ℕ := fun z => if z.2 then u z.1 else z.1
    (∏ q ∈ s, (if u q<L then u q else if q<L then q^2+q+1 else 1)) ≤
      2^s.card * (∏ z ∈ s ×ˢ (univ : Finset Bool) with v z < L, v z)^2 := by
  intro v
  rw [prod_filter,prod_product,← prod_pow,← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q hq
  rw [Fintype.prod_bool]
  simp only [v,if_true,Bool.false_eq_true,if_false]
  have hu := pos q hq
  have hp := qp q hq
  have increase : u q ≤ u q*q := by simpa using Nat.mul_le_mul_left (u q) (show 1 ≤ q by omega)
  have sq : (u q)^2 ≤ (u q*q)^2 := Nat.pow_le_pow_left increase 2
  split_ifs <;> nlinarith

/-- Effective finiteness from a collection of local approximations.
There are two labelled entries per prime, q and its full power Q.
Taking the next entry as threshold L gives a rational approximation
whose denominator is controlled by earlier entries alone. -/
theorem boundProduct (s : Finset ℕ) (u c : ℕ → ℕ) (A B : ℕ)
    (hp : ∀ q ∈ s, 2 ≤ q) (hu : ∀ q ∈ s, q ≤ u q) (hc : ∀ q ∈ s, c q ≤ u q)
    (localLo : ∀ q ∈ s, q^2*u q ≤ (q^2+q+1)*c q)
    (localHi : ∀ q ∈ s, (q^2+q+1)*c q ≤ q^2*u q+(q^2+q+1))
    (fresh : ∀ L : ℕ,
      A*(∏ q ∈ s, if u q<L then c q else if q<L then q^2 else 1) ≠
      B*(∏ q ∈ s, if u q<L then u q else if q<L then q^2+q+1 else 1))
    (hit : A*(∏ q ∈ s, c q)=B*(∏ q ∈ s, u q)+2) :
    (∏ q ∈ s, u q) ≤ ((A*s.card+2)*2^s.card)^(9^s.card) := by
  let T := s ×ˢ (univ : Finset Bool)
  let v : ℕ × Bool → ℕ := fun z => if z.2 then u z.1 else z.1
  let K := (A*s.card+2)*2^s.card
  have kp : 1 ≤ K := by unfold K; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have up : ∀ q ∈ s, 1 ≤ u q := fun q h => le_trans (by have := hp q h; omega) (hu q h)
  have np : 0 < ∏ q ∈ s, u q := prod_pos up
  have vp : ∀ z ∈ T, 1 ≤ v z := by
    intro z h
    have hz := (mem_product.mp h).1
    have := hp _ hz
    dsimp [v]
    split
    · exact up _ hz
    · omega
  have cut (z : ℕ × Bool) (hz : z ∈ T) :
      v z ≤ K*(∏ j ∈ T with v j < v z, v j)^2 := by
    let L := v z
    let x : ℕ → ℕ := fun q => if u q<L then c q else if q<L then q^2 else 1
    let y : ℕ → ℕ := fun q => if u q<L then u q else if q<L then q^2+q+1 else 1
    have hq := (mem_product.mp hz).1
    have small : L ≤ ∏ q ∈ s, u q := by
      have first : u z.1 ≤ ∏ q ∈ s, u q := by
        rw [← mul_prod_erase s u hq]
        have h : 0 < ∏ q ∈ s.erase z.1, u q :=
          prod_pos (fun q h => up _ (mem_erase.mp h).2)
        simpa using Nat.mul_le_mul_left (u z.1) h
      apply le_trans _ first
      dsimp only [L,v]
      split
      · exact le_rfl
      · exact hu _ hq
    have step (q : ℕ) (h : q ∈ s) : x q ≤ y q ∧
        L*(x q*u q) ≤ L*(c q*y q)+y q*u q ∧ L*(c q*y q) ≤ L*(x q*u q)+u q*y q :=
      approximate (hp _ h) (hc _ h) (localLo _ h) (localHi _ h)
    have cap : ∀ q ∈ s, x q ≤ y q := fun q h => (step q h).1
    have h1 := productError s x y c u L cap hc (fun q h => (step q h).2.1)
    have h2 := productError s c u x y L hc cap (fun q h => (step q h).2.2)
    have h3 := integerGap np small hit (fresh L) h1 h2
    dsimp only [K]
    rw [mul_assoc (A*s.card+2)]
    exact h3.trans (Nat.mul_le_mul_left _ (denominator (L:=L) up hp))
  have whole := staircase T v K vp cut
  have dim : 3^T.card=9^s.card := by
    dsimp only [T]
    rw [card_product,card_univ,Fintype.card_bool,mul_comm s.card,pow_mul]
    rfl
  rw [dim] at whole
  have all : (∏ q ∈ s, u q) ≤ ∏ z ∈ T, v z := by
    dsimp only [T]
    rw [prod_product]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q h
    rw [Fintype.prod_bool]
    simp only [v,if_true,Bool.false_eq_true,if_false]
    simpa using Nat.mul_le_mul_left (u q) (show 1 ≤ q by have := hp q h; omega)
  have inc : (∏ z ∈ T, v z) ≤ (∏ z ∈ T, v z)^2 :=
    Nat.le_self_pow (by decide) _
  exact le_trans (all.trans inc) (le_trans
    (by simpa using Nat.mul_le_mul_right ((∏ z ∈ T, v z)^2) kp) whole)

end OMA.CubeThreshold

namespace OMA.CubeThreshold

open Finset OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

theorem periodic {q : ℕ} (hq : q.Prime) (res : q%3=2) (e : ℕ) :
    (q^2+q+1)*cubes (q^e) = q^2*q^e+
      (if e%3=0 then q+1 else if e%3=1 then q^2+q else q^2+1) := by
  obtain ⟨zero,one,two,step⟩ := local_counts _ hq res
  have lo := hq.two_le
  have pred : q-1+1=q := by omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => rw [zero]; norm_num; ring
    | 1 => rw [one]; norm_num; ring
    | 2 =>
      rw [two]
      norm_num
      have sq : q ≤ q^2 := by nlinarith
      linarith only [congrArg (fun z : ℕ => z*(q^2+q+1)) (Nat.sub_add_cancel sq)]
    | i+3 =>
      rw [step,mul_add,ih i (by omega),Nat.pow_add q i 3,Nat.pow_add q i 2,
        Nat.add_mod_right]
      linarith only [congrArg (fun z : ℕ => (q^2+q+1)*(q^i*q^2)*z) pred]

theorem distinct {s : Finset ℕ} {p : ℕ} (hp : p.Prime) {x : ℕ → ℕ}
    (hx : ∀ q ∈ s, ¬p ∣ x q) : ¬p ∣ (∏ q ∈ s, x q) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact hp.not_dvd_one
  | @insert q s h ih =>
    rw [prod_insert h,hp.dvd_mul]
    exact not_or.mpr ⟨hx q (by simp),ih (fun r hr => hx r (by simp [hr]))⟩

theorem avoidEquality (s : Finset ℕ) (u c : ℕ → ℕ) (p : ℕ)
    (form : p=1 ∨ (p.Prime ∧ p%3=1))
    (labels : ∀ q ∈ s, q.Prime ∧ q%3=2 ∧ ¬3 ∣ u q)
    (hit : (p+2)*(∏ q ∈ s, c q)=p*(∏ q ∈ s, u q)+2) (L : ℕ) :
    (p+2)*(∏ q ∈ s, if u q<L then c q else if q<L then q^2 else 1) ≠
      p*(∏ q ∈ s, if u q<L then u q else if q<L then q^2+q+1 else 1) := by
  intro eqn
  rcases form with rfl|⟨pr,res⟩
  · rw [one_mul,show 1+2=3 by decide] at eqn
    have div := dvd_mul_right 3 (∏ q ∈ s, if u q<L then c q else if q<L then q^2 else 1)
    rw [eqn] at div
    refine distinct Nat.prime_three ?_ div
    intro q hq
    obtain ⟨_,mod3,ok⟩ := labels q hq
    have h : (q^2+q+1)%3=1 := by
      have := Nat.pow_mod q 2 3
      rw [mod3] at this
      omega
    split_ifs <;> omega
  · have nd : ¬p ∣ 2 := by
      have := prime_ge_seven p pr res
      intro div
      have := Nat.le_of_dvd (by decide : 0 < 2) div
      omega
    have cp : ¬p ∣ (∏ q ∈ s, c q) := by
      intro div
      have t := dvd_mul_of_dvd_right div (p+2)
      rw [hit] at t
      exact nd ((Nat.dvd_add_right (dvd_mul_right p _)).mp t)
    have div : p ∣ (p+2)*(∏ q ∈ s, if u q<L then c q else if q<L then q^2 else 1) := by
      rw [eqn]; exact dvd_mul_right _ _
    rcases pr.dvd_mul.mp div with h|h
    · exact nd ((Nat.dvd_add_right (dvd_refl p)).mp h)
    refine distinct pr ?_ h
    intro q hq
    obtain ⟨qr,rem,_⟩ := labels q hq
    split_ifs
    · exact fun d => cp (d.trans (dvd_prod_of_mem _ hq))
    · exact fun d => (show p≠q by omega) ((Nat.prime_dvd_prime_iff_eq pr qr).mp
        (pr.dvd_of_dvd_pow d))
    · exact pr.not_dvd_one

/-- The cofactor is bounded in terms of the split prime (or one)
and the number of distinct primes, with no other parameter. -/
theorem effective {n p : ℕ} (hn : 0 < n) (form : p=1 ∨ p.Prime ∧ p%3=1)
    (labels : ∀ q, q.Prime → q ∣ n → q%3=2)
    (hit : (p+2)*cubes n=p*n+2) :
    n ≤ (((p+2)*n.primeFactors.card+2)*2^n.primeFactors.card)^(9^n.primeFactors.card) := by
  let u := fun q => q^n.factorization q
  let c := fun q => cubes (u q)
  have facts (q : ℕ) (hq : q ∈ n.primeFactors) : q.Prime ∧ q%3=2 ∧ ¬3 ∣ u q := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
    have res := labels q pr d
    exact ⟨pr,res,fun h => (show ¬3 ∣ q by omega) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  have size : ∀ q ∈ n.primeFactors, 2 ≤ q := fun q h => (facts _ h).1.two_le
  have power (q : ℕ) (hq : q ∈ n.primeFactors) : q ≤ u q := by
    obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp hq
    have he : 1 ≤ n.factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using div)
    simpa only [pow_one] using Nat.pow_le_pow_right pr.pos he
  have eq1 : (∏ q ∈ n.primeFactors, u q)=n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have eq2 : (∏ q ∈ n.primeFactors, c q)=cubes n := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one hn.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
  have rel : (p+2)*(∏ q ∈ n.primeFactors, c q) = p*(∏ q ∈ n.primeFactors, u q)+2 := by
    rw [eq1,eq2,hit]
  have eqn (q : ℕ) (h : q ∈ n.primeFactors) :=
    periodic (facts q h).1 (facts q h).2.1 (n.factorization q)
  apply eq1.ge.trans
  apply boundProduct _ u c (p+2) p size power _ _ _ (avoidEquality _ _ _ _ form facts rel) rel
  · exact fun q h => L2_cubes_le _ (lt_of_lt_of_le (facts q h).1.pos (power q h))
  · intro q h
    dsimp only [c,u]
    rw [eqn _ h]
    omega
  · intro q h
    dsimp only [c,u]
    rw [eqn _ h]
    split_ifs <;> omega

end OMA.CubeThreshold

namespace OMA.CubeThreshold

open Finset OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

/-- Each exponent 2 modulo 6 accounts for exactly one factor of three.
After removing it, exponent 5 modulo 6 changes the sign of the
local count relative to the prime power modulo three. -/
theorem localThree {q : ℕ} (hq : q.Prime) (res : q%3=2) (e : ℕ) :
    ∃ d : ℕ, cubes (q^e) = 3^(if e%6=2 then 1 else 0) * d ∧
      d ≡ 2^(if e%6=5 then 1 else 0)*q^e [MOD 3] := by
  have table : ∀ a : Fin 9, ∀ b : Fin 6, ∀ c : Fin 9,
      a.val%3=2 →
      (a.val^2+a.val+1)*c.val ≡ a.val^2*a.val^b.val +
        (if b.val%3=0 then a.val+1 else if b.val%3=1 then a.val^2+a.val else a.val^2+1) [MOD 9] →
      (if b.val=2 then c.val=3 else
        c.val%3=(2^(if b.val=5 then 1 else 0)*a.val^b.val)%3) := by decide +kernel
  have qa := Nat.mod_modEq q 9
  have six : q^6 ≡ 1 [MOD 9] := by
    have cp : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have fact := Nat.ModEq.pow_totient (cp.pow_right 2)
    rw [show (3^2:ℕ).totient=6 by decide] at fact
    exact fact
  have reduced : (q%9)^(e%6) ≡ q^e [MOD 9] := by
    have eqn : q^(e%6) ≡ q^(e%6+6*(e/6)) [MOD 9] := by
      rw [pow_add,pow_mul]
      have h := (six.pow (e/6)).mul_left (q^(e%6))
      rw [one_pow,mul_one] at h
      exact h.symm
    rw [Nat.mod_add_div] at eqn
    exact (qa.pow _).trans eqn
  let a := q%9
  let z := cubes (q^e)
  have small : (a^2+a+1)*(z%9) ≡ a^2*a^(e%6) +
      (if e%6%3=0 then a+1 else if e%6%3=1 then a^2+a else a^2+1) [MOD 9] := by
    have left := (((qa.pow 2).add qa).add (Nat.ModEq.refl 1)).mul (Nat.mod_modEq z 9)
    have right := (qa.pow 2).mul reduced
    unfold z at *
    rw [periodic hq res] at left
    apply left.trans
    symm
    apply right.add
    rw [show e%6%3=e%3 by omega]
    split_ifs
    · exact qa.add (Nat.ModEq.refl _)
    · exact (qa.pow 2).add qa
    · exact (qa.pow 2).add (Nat.ModEq.refl _)
  have h := table ⟨a,by dsimp [a]; omega⟩ ⟨e%6,by omega⟩ ⟨z%9,by omega⟩
    (by dsimp [a]; omega) small
  dsimp only at h
  have sign := (reduced.of_dvd (by decide : 3 ∣ 9)).mul_left
    (2^(if e%6=5 then 1 else 0))
  by_cases two : e%6=2
  · rw [if_pos two] at h
    refine ⟨z/3,?_,?_⟩
    · rw [if_pos two,pow_one]
      change z=3*(z/3)
      omega
    · apply Nat.ModEq.trans _ sign
      rw [two]
      simp only [show ¬ (2:ℕ)=5 by decide,if_false,pow_zero,one_mul]
      have sq := Nat.pow_mod (q%9) 2 3
      rw [show q%9%3=2 by omega] at sq
      unfold Nat.ModEq
      omega
  · rw [if_neg two] at h
    refine ⟨z,by rw [if_neg two,pow_zero,one_mul],Nat.ModEq.trans ?_ sign⟩
    change z%3 = (2^(if e%6=5 then 1 else 0)*a^(e%6))%3
    rw [← h]
    omega

theorem productThree (s : Finset ℕ) (e : ℕ → ℕ)
    (labels : ∀ q ∈ s, q.Prime ∧ q%3=2) :
    ∃ d : ℕ, (∏ q ∈ s, cubes (q^e q)) = 3^(s.filter fun q => e q%6=2).card*d ∧
      d ≡ 2^(s.filter fun q => e q%6=5).card*(∏ q ∈ s, q^e q) [MOD 3] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp; rfl⟩
  | @insert q s miss ih =>
    have card (r : ℕ) : ((insert q s).filter fun j => e j%6=r).card =
        (s.filter fun j => e j%6=r).card + (if e q%6=r then 1 else 0) := by
      rw [filter_insert]
      split
      · exact card_insert_of_notMem (by simp [miss])
      · simp
    obtain ⟨prime,res⟩ := labels q (by simp)
    obtain ⟨d,eqn,cong⟩ := ih (fun r h => labels r (by simp [h]))
    obtain ⟨D,here,sign⟩ := localThree prime res (e q)
    refine ⟨D*d,?_,?_⟩
    · rw [prod_insert miss,here,eqn,card 2,pow_add]
      ring
    · rw [prod_insert miss,card 5,pow_add]
      convert sign.mul cong using 1
      ring

/-- The residue class of the normalized cube count determines the
first nonzero ternary digit of n+2. -/
theorem nextDigit (n : ℕ) (hn : 1 < n) (labels : ∀ q, q.Prime → q ∣ n → q%3=2)
    (hit : 3*cubes n=n+2) :
    let s := (n.primeFactors.filter fun q => n.factorization q%6=2).card
    let w := (n.primeFactors.filter fun q => n.factorization q%6=5).card
    n+2 ≡ 3^(s+1)*(if w%2=0 then 1 else 2) [MOD 3^(s+2)] := by
  intro s w
  obtain ⟨d,eqn,cong⟩ := productThree n.primeFactors n.factorization (by
    intro q h
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨pr,labels q pr hd⟩)
  have fact : cubes n=3^s*d := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one (by omega),
      Nat.prod_factorization_eq_prod_primeFactors]
    exact eqn
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : n≠0)] at cong
  change d ≡ 2^w*n [MOD 3] at cong
  have one : n ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
  have sign : 2^w ≡ (if w%2=0 then 1 else 2) [MOD 3] := by
    have eq : (2:ℕ)^(2*(w/2)) ≡ 1 [MOD 3] := by
      rw [pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (w/2)
    conv_lhs => rw [← Nat.mod_add_div w 2,pow_add]
    have step := (Nat.ModEq.refl (2^(w%2))).mul eq
    rw [mul_one] at step
    apply step.trans
    split
    · rename_i h; rw [h,pow_zero]
    · rw [show w%2=1 by omega,pow_one]
  have h := cong.trans (sign.mul one)
  rw [mul_one] at h
  rw [← hit,fact,← mul_assoc,← pow_succ',show s+2=s+1+1 by omega, pow_succ 3 (s+1)]
  exact h.mul_left' _

end OMA.CubeThreshold

namespace OMA.CubeThreshold

open Finset OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

/-- Inert primes do not divide the third cyclotomic polynomial at
any integer. This keeps every denominator invertible modulo n. -/
theorem unitDenom {q : ℕ} (hq : q.Prime) (res : q%3=2) (r : ℕ) :
    q.Coprime (r^2+r+1) := by
  rw [hq.coprime_iff_not_dvd]
  intro hd
  have zero : r^2+r+1 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hd
  have cp : r.Coprime q := by
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd]
    intro div
    have bad : q ∣ 1 := (Nat.dvd_add_right (Nat.dvd_add (dvd_pow div (by decide)) div)).mp hd
    exact hq.not_dvd_one bad
  have cube : r^3 ≡ 1 [MOD q] := by
    have a := ((zero.mul_left r).add (Nat.ModEq.refl 1))
    rw [mul_zero,zero_add,show r*(r^2+r+1)+1=(r^2+r+1)+r^3 by ring] at a
    exact zero.add_left_cancel (by simpa only [zero_add] using a)
  have fermat := Nat.ModEq.pow_card_sub_one_eq_one hq cp
  rw [show q-1=3*(q/3)+1 by omega,pow_succ,pow_mul] at fermat
  have eqn := (cube.pow (q/3)).mul (Nat.ModEq.refl r)
  rw [one_pow,one_mul] at eqn
  have one := eqn.symm.trans fermat
  have three := (((one.pow 2).add one).add (Nat.ModEq.refl 1)).symm.trans zero
  have div3 : q ∣ 3 := Nat.modEq_zero_iff_dvd.mp three
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp div3
  omega

theorem backSubstitute {n : ℕ} (hn : 1 < n) (res : n%3=1) :
    3*cubes n ≡ 2 [MOD n] ↔ 3*cubes n=n+2 := by
  constructor
  · intro h
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at h
    let d := (3*cubes n)/n
    have eq : 2+n*d=3*cubes n := by
      simpa only [h,d] using Nat.mod_add_div (3*cubes n) n
    have small := L2_cubes_le n (by omega)
    have lt : d < 3 := by
      apply (Nat.mul_lt_mul_left (show 0 < n by omega)).mp
      omega
    have deq : d=1 := by
      interval_cases d <;> omega
    rw [deq,mul_one] at eq
    omega
  · intro h
    rw [h]
    simpa only [zero_add] using
      (show n ≡ 0 [MOD n] from Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).add_right 2

theorem modularTest (n : ℕ) (hn : 1 < n) (res : n%3=1)
    (labels : ∀ q, q.Prime → q ∣ n → q%3=2) :
    let e := n.factorization
    let U := ∏ q ∈ n.primeFactors, (q^(e q+2) +
        (if e q%3=0 then q+1 else if e q%3=1 then q^2+q else q^2+1))
    let V := ∏ q ∈ n.primeFactors, (q^2+q+1)
    3*U ≡ 2*V [MOD n] ↔ 3*cubes n=n+2 := by
  intro e U V
  have cop : n.Coprime V := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r _
    rw [Nat.prod_primeFactors_pow_factorization (by omega : n≠0)]
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hq
    exact (unitDenom pr (labels q pr div) r).pow_left _
  have eq : U = V*cubes n := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one (by omega),
      Nat.prod_factorization_eq_prod_primeFactors]
    dsimp [U,V,e]
    rw [← prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q h
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
    rw [periodic pr (labels q pr hd),pow_add,mul_comm (q^n.factorization q)]
  rw [eq, mul_left_comm (3:ℕ),mul_comm 2 V,← backSubstitute hn res]
  exact ⟨Nat.ModEq.cancel_left_of_coprime cop, Nat.ModEq.mul_left _⟩

end OMA.CubeThreshold

namespace OMA.CubeThreshold

open Finset OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

theorem residues {q : ℕ} (hq : q.Prime) (res : q%3=2) (e : ℕ) :
    (q ∣ cubes (q^e) ↔ e%3=1) ∧ (q≠2 → ¬2 ∣ cubes (q^e)) := by
  have p := hq.two_le
  have odd := hq.eq_two_or_odd
  obtain ⟨zero,one,two,next⟩ := local_counts _ hq res
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => rw [zero]; exact ⟨iff_of_false hq.not_dvd_one (by decide),fun _ => by decide⟩
    | 1 => rw [one]; exact ⟨iff_of_true (dvd_refl _) (by decide),by omega⟩
    | 2 =>
      rw [two]
      have eq : q^2-q=q*(q-1) := by rw [Nat.mul_sub, mul_one,pow_two]
      rw [eq,Nat.dvd_add_right (dvd_mul_right _ _)]
      refine ⟨iff_of_false hq.not_dvd_one (by decide),fun h => ?_⟩
      have hd : 2 ∣ q*(q-1) := dvd_mul_of_dvd_right (by omega) _
      omega
    | i+3 =>
      have hd : q ∣ q^(i+2)*(q-1) :=
        dvd_mul_of_dvd_left (dvd_pow (dvd_refl q) (by omega)) _
      rw [next,Nat.dvd_add_right hd,Nat.add_mod_right]
      have old := ih i (by omega)
      refine ⟨old.1,fun h => ?_⟩
      have even : 2 ∣ q^(i+2)*(q-1) := dvd_mul_of_dvd_right (by omega) _
      rw [Nat.dvd_add_right even]
      exact old.2 h

theorem permitted (n : ℕ) (_hn : 1 < n)
    (labels : ∀ q, q.Prime → q ∣ n → q%3=2) (hit : 3*cubes n=n+2)
    (q : ℕ) (hq : q ∈ n.primeFactors) : n.factorization q%3=1 ↔ q=2 := by
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
  have h := residues pr (labels q pr d) (n.factorization q)
  have eq : cubes n=∏ r ∈ n.primeFactors, cubes (r^n.factorization r) := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one (by omega),
      Nat.prod_factorization_eq_prod_primeFactors]
  rw [eq] at hit
  constructor
  · intro val
    have div := dvd_mul_of_dvd_right ((h.1.mpr val).trans (dvd_prod_of_mem
      (fun r => cubes (r^n.factorization r)) hq)) 3
    rw [hit] at div
    exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((Nat.dvd_add_right d).mp div)
  · rintro rfl
    by_contra bad
    have all : ∀ r ∈ n.primeFactors, ¬2 ∣ cubes (r^n.factorization r) := by
      intro r hr
      by_cases ne : r=2
      · subst r; exact fun h' => bad (h.1.mp h')
      obtain ⟨p,div,_⟩ := Nat.mem_primeFactors.mp hr
      exact (residues p (labels r p div) _).2 ne
    have := distinct Nat.prime_two all
    omega

end OMA.CubeThreshold

namespace OMA.CubeThreshold
open Finset OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365 (cubes)

theorem weightPos (p : ℕ) (hp : 0 < p) : 0 < ((p:ℚ)^2/((p:ℚ)^2+p+1)) := by positivity

theorem weightNonneg (p : ℕ) : 0 ≤ ((p:ℚ)^2/((p:ℚ)^2+p+1)) := by positivity

theorem weightLe (p : ℕ) : ((p:ℚ)^2/((p:ℚ)^2+p+1)) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [show (0:ℚ) ≤ p by positivity]

theorem weightMono : Monotone (fun p : ℕ => (p:ℚ)^2 / ((p:ℚ)^2+p+1)) := by
  intro p q h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t : (p:ℚ) ≤ q := by exact_mod_cast h
  have sq : (p:ℚ)^2 ≤ (q:ℚ)^2 := by gcongr
  linarith only [sq,mul_le_mul_of_nonneg_left t (show 0 ≤ (p:ℚ)*q by positivity)]

/-- The local recurrence gives a lower product for the global density. -/
theorem densityProduct (n : ℕ) (positive : 0 < n)
    (labels : ∀ p, p.Prime → p ∣ n → p%3=2) :
    (∏ p ∈ n.primeFactors, ((p:ℚ)^2/((p:ℚ)^2+p+1))) * (n:ℚ) ≤ cubes n := by
  have localLe (p e : ℕ) (hp : p.Prime) (res : p%3=2) :
      ((p:ℚ)^2/((p:ℚ)^2+p+1)) * ((p^e:ℕ):ℚ) ≤ cubes (p^e) := by
    have eqn := periodic hp res e
    have lo : p^2*p^e ≤ cubes (p^e)*(p^2+p+1) := by rw [mul_comm _ (p^2+p+1),eqn]; omega
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact_mod_cast lo
  have upper := prod_le_prod (s:=n.primeFactors)
    (f:=fun p : ℕ => ((p:ℚ)^2/((p:ℚ)^2+p+1)) * ((p^n.factorization p:ℕ):ℚ))
    (g:=fun p : ℕ => (cubes (p^n.factorization p):ℚ))
    (fun p _ => mul_nonneg (weightNonneg _) (by positivity)) (by
      intro p h
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact localLe p _ pr (labels p pr hd))
  have eqn : cubes n = ∏ p ∈ n.primeFactors, cubes (p^n.factorization p) := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one positive.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
  rw [prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,← eqn,
    ← Nat.prod_primeFactors_pow_factorization positive.ne'] at upper
  exact upper

theorem needSquare (n : ℕ) (hn : 1 < n) (labels : ∀ p, p.Prime → p ∣ n → p%3=2)
    (hit : 3*cubes n=n+2) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ n) :
    r^2 ∣ n := by
  obtain ⟨e,b,he,_,form,cop⟩ := split_pow r n hr (by omega) hd
  have el : 2 ≤ e := by
    by_contra! bad
    have t : r ∣ cubes n := by
      rw [form,L3_cubes_mul _ _ cop,show e=1 by omega,(local_counts r hr
        (labels r hr hd)).2.1]
      exact dvd_mul_right _ _
    have x := dvd_mul_of_dvd_right t 3
    rw [hit] at x
    have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right hd).mp x)
    have := hr.two_le
    omega
  rw [form]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ el) _

/-- The correction at the least prime already exceeds two after
multiplication by the remaining cofactor. -/
theorem correction (p e b : ℕ) (hp : p.Prime) (ps : p%3=2) (size : p^2 ≤ b) :
    ((p:ℚ)^2/((p:ℚ)^2+p+1)) * (((p^e*b:ℕ):ℚ)+2) < (cubes (p^e):ℚ)*b := by
  let E := if e%3=0 then p+1 else if e%3=1 then p^2+p else p^2+1
  have eqn : (p^2+p+1)*cubes (p^e)=p^2*p^e+E := periodic hp ps e
  have lo : p+1 ≤ E := by
    have := hp.two_le
    dsimp only [E]
    split_ifs <;> nlinarith
  have ht : p^2*(p^e*b+2) < cubes (p^e)*b*(p^2+p+1) := by
    have ep : 3 ≤ E := by have := hp.two_le; omega
    linarith only [congrArg (fun z => z*b) eqn,
      Nat.mul_le_mul ep size, show 0 < p^2 by have := hp.pos; positivity]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact_mod_cast ht

theorem belowThird (n : ℕ) (hn : 1 < n)
    (labels : ∀ p, p.Prime → p ∣ n → p%3=2) (hit : 3*cubes n=n+2) :
    (∏ p ∈ n.primeFactors, ((p:ℚ)^2/((p:ℚ)^2+p+1))) < (1:ℚ)/3 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have ps := labels p hp pd
  obtain ⟨e,b,he,missing,form,cop⟩ := split_pow p n hp (by omega) pd
  have bp : 0 < b := by by_contra! h; rw [show b=0 by omega,mul_zero] at form; omega
  have big : 1 < b := by
    by_contra! bad
    have pp := hp.two_le
    have h := (powerBounds p e hp ps he).1
    have eq : p^(e-1)*(p-1)+p^(e-1)=p^e := by
      rw [← Nat.mul_succ,show (p-1).succ=p by omega,← Nat.pow_succ,
        show (e-1).succ=e by omega]
    have t := Nat.mul_le_mul_left (p^(e-1)) (show 1 ≤ p-1 by omega)
    rw [Nat.mul_one] at t
    rw [show b=1 by omega,mul_one] at form
    rw [form] at hit
    omega
  have bd : b ∣ n := ⟨p^e,by rw [mul_comm]; exact form⟩
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have lt : p < r := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le (rd.trans bd))
    (by intro h; rw [h] at missing; exact missing rd)
  have sq := needSquare n hn labels hit r hr (by have := hp.two_le; omega) (rd.trans bd)
  have rc : r.Coprime (p^e) := ((Nat.coprime_primes hr hp).mpr lt.ne').pow_right e
  rw [form] at sq
  have sqb : r^2 ∣ b := (rc.pow_left 2).dvd_of_dvd_mul_left sq
  have sz : p^2 ≤ b := le_trans (by gcongr) (Nat.le_of_dvd bp sqb)
  have dn := densityProduct b bp (fun q hq hd => labels _ hq (hd.trans bd))
  have dpos : 0 < ∏ q ∈ b.primeFactors, ((q:ℚ)^2/((q:ℚ)^2+q+1)) :=
    prod_pos fun q h => weightPos q (Nat.mem_primeFactors.mp h).1.pos
  have a := mul_lt_mul_of_pos_left (correction p e b hp ps sz) dpos
  have c := mul_le_mul_of_nonneg_left dn (show 0 ≤ (cubes (p^e):ℚ) by positivity)
  have cnt : (3:ℚ)*(cubes n:ℚ)=n+2 := by exact_mod_cast hit
  have prod : (∏ q ∈ n.primeFactors, ((q:ℚ)^2/((q:ℚ)^2+q+1))) =
      ((p:ℚ)^2/((p:ℚ)^2+p+1)) * ∏ q ∈ b.primeFactors, ((q:ℚ)^2/((q:ℚ)^2+q+1)) := by
    have hm : p ∉ b.primeFactors := fun h => missing (Nat.mem_primeFactors.mp h).2.1
    rw [form, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) bp.ne',
      Nat.primeFactors_pow p (by omega),hp.primeFactors,singleton_union,prod_insert hm]
  rw [prod]
  apply (mul_lt_mul_iff_left₀ (show (0:ℚ) < (n:ℚ)+2 by positivity)).mp
  rw [form,L3_cubes_mul _ _ cop,Nat.cast_mul] at cnt
  rw [form]
  linarith only [a,c,cnt]

theorem commonPart {α : Type} [CommMonoid α] (f : ℕ → α) (s t : Finset ℕ) :
    (∏ p ∈ s, f p) = (∏ p ∈ s \ t, f p) * (∏ p ∈ s ∩ t, f p) := by
  have eq : s \ (s ∩ t) = s \ t := by ext; simp
  simpa only [eq] using (prod_sdiff (f:=f) (inter_subset_left (s₁:=s) (s₂:=t))).symm

/-- Exchange the primes missing from a finite initial set for larger primes.
The exchange can only increase the product of the weights. -/
theorem compareWeights (s t : Finset ℕ) (B : ℕ)
    (small : ∀ p ∈ t, p < B) (large : ∀ p ∈ s \ t, B ≤ p)
    (len : s.card ≤ t.card) :
    (∏ p ∈ t, ((p:ℚ)^2/((p:ℚ)^2+p+1))) ≤ ∏ p ∈ s, ((p:ℚ)^2/((p:ℚ)^2+p+1)) := by
  have card : (s \ t).card ≤ (t \ s).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have a : (∏ p ∈ t \ s, ((p:ℚ)^2/((p:ℚ)^2+p+1))) ≤ ((B:ℚ)^2/((B:ℚ)^2+B+1))^(t \ s).card := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => weightNonneg p)
      (fun p h => weightMono (small _ (mem_sdiff.mp h).1).le)
  have b : ((B:ℚ)^2/((B:ℚ)^2+B+1))^(s \ t).card ≤ ∏ p ∈ s \ t, ((p:ℚ)^2/((p:ℚ)^2+p+1)) := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => weightNonneg B) (fun p h => weightMono (large p h))
  have c := pow_le_pow_of_le_one (weightNonneg B) (weightLe B) card
  rw [commonPart (fun p : ℕ => (p:ℚ)^2 / ((p:ℚ)^2+p+1)) t s, commonPart (fun p : ℕ => (p:ℚ)^2 / ((p:ℚ)^2+p+1)) s t,inter_comm t s]
  exact mul_le_mul_of_nonneg_right (a.trans (c.trans b))
    (prod_nonneg fun p _ => weightNonneg p)

/-- A set with at least one more element has product of squares at least
that of the initial set times B squared. -/
theorem compareSize (s t : Finset ℕ) (B : ℕ) (bp : 1 ≤ B)
    (small : ∀ p ∈ t, p < B) (large : ∀ p ∈ s \ t, B ≤ p)
    (len : t.card < s.card) :
    B^2 * (∏ p ∈ t, p^2) ≤ ∏ p ∈ s, p^2 := by
  have card : (t \ s).card+1 ≤ (s \ t).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have a : (∏ p ∈ t \ s, p^2) ≤ (B^2)^(t \ s).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => by
      have := small p (mem_sdiff.mp h).1
      gcongr)
  have b : (B^2)^(s \ t).card ≤ ∏ p ∈ s \ t, p^2 := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => by
      have := large p h
      gcongr)
  have c := Nat.pow_le_pow_right (show 0 < B^2 by positivity) card
  rw [pow_succ'] at c
  rw [commonPart (fun p => p^2) t s,commonPart (fun p => p^2) s t,inter_comm t s,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ a).trans (c.trans b))

theorem lowerLimits (n : ℕ) (hn : 1 < n) (labels : ∀ q, q.Prime → q ∣ n → q%3=2)
    (hit : 3*cubes n=n+2) : 11 ≤ n.primeFactors.card ∧ 10^29 < n := by
  let T : Finset ℕ := {2,5,11,17,23,29,41,47,53,59}
  have size : T.card=10 := by decide +kernel
  have small : ∀ q ∈ T, q < 71 := by decide +kernel
  have large : ∀ q ∈ n.primeFactors \ T, 71 ≤ q := by
    intro q h
    have table : ∀ i : Fin 71, i.val.Prime → i.val%3=2 → i.val ∈ T := by decide +kernel
    obtain ⟨mem,miss⟩ := mem_sdiff.mp h
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp mem
    exact le_of_not_gt fun lt => miss (table ⟨q,lt⟩ pr (labels q pr div))
  have count : T.card < n.primeFactors.card := by
    have lim : (1:ℚ)/3 ≤ ∏ p ∈ T, ((p:ℚ)^2/((p:ℚ)^2+p+1)) := by norm_num [T]
    by_contra! bad
    exact (belowThird n hn labels hit).not_ge (lim.trans (compareWeights _ _ 71 small large bad))
  have mass : 2*10^29 < 71^2 * ∏ p ∈ T, p^2 := by decide +kernel
  have span := compareSize _ _ 71 (by decide) small large count
  have bound : (∏ q ∈ n.primeFactors, q^2) ≤
      ∏ q ∈ n.primeFactors, ((if q=2 then 2 else 1)*q^n.factorization q) := by
    apply prod_le_prod (fun p _ => Nat.zero_le _)
    intro q h
    obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp h
    split
    · rename_i eqn
      have e : 1 ≤ n.factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using div)
      simpa only [pow_two,pow_one,eqn] using
        Nat.mul_le_mul_left q (Nat.pow_le_pow_right pr.pos e)
    · rw [one_mul]
      exact Nat.pow_le_pow_right pr.pos ((pr.pow_dvd_iff_le_factorization nz).mp (needSquare n hn labels hit q pr
        (by assumption) div))
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization (by omega : n≠0),
    prod_ite_eq'] at bound
  have : (if 2 ∈ n.primeFactors then 2 else 1)*n ≤ 2*n :=
    Nat.mul_le_mul_right n (by split <;> omega)
  omega

end OMA.CubeThreshold

namespace OMA.R_oeis_a123365_R1_H1_R2

open OMA.CubeThreshold

/-- An even number of exponents are 5 modulo 6. The first nonzero
ternary digit of n+2 is one. -/
def H1 : Prop := ∀ t n : ℕ, 11 ≤ t → n.primeFactors.card=t →
    10^29 < n → n ≤ ((3*t+2)*2^t)^(9^t) → n%3=1 →
    (∀ q, q.Prime → q ∣ n → q%3=2) →
    (∀ q ∈ n.primeFactors, n.factorization q%3=1 ↔ q=2) →
    let e := n.factorization
    let s := (n.primeFactors.filter fun q => e q%6=2).card
    let w := (n.primeFactors.filter fun q => e q%6=5).card
    let U := ∏ q ∈ n.primeFactors, (q^(e q+2) +
      (if e q%3=0 then q+1 else if e q%3=1 then q^2+q else q^2+1))
    let V := ∏ q ∈ n.primeFactors, (q^2+q+1)
    w%2=0 → n+2 ≡ 3^(s+1)*1 [MOD 3^(s+2)] → ¬ 3*U ≡ 2*V [MOD n]

/-- An odd number of exponents are 5 modulo 6. The first nonzero
ternary digit of n+2 is two. -/
def H2 : Prop := ∀ t n : ℕ, 11 ≤ t → n.primeFactors.card=t →
    10^29 < n → n ≤ ((3*t+2)*2^t)^(9^t) → n%3=1 →
    (∀ q, q.Prime → q ∣ n → q%3=2) →
    (∀ q ∈ n.primeFactors, n.factorization q%3=1 ↔ q=2) →
    let e := n.factorization
    let s := (n.primeFactors.filter fun q => e q%6=2).card
    let w := (n.primeFactors.filter fun q => e q%6=5).card
    let U := ∏ q ∈ n.primeFactors, (q^(e q+2) +
      (if e q%3=0 then q+1 else if e q%3=1 then q^2+q else q^2+1))
    let V := ∏ q ∈ n.primeFactors, (q^2+q+1)
    w%2=1 → n+2 ≡ 3^(s+1)*2 [MOD 3^(s+2)] → ¬ 3*U ≡ 2*V [MOD n]

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1.H1 := by
  intro h1 h2 n hn labels hit
  have three : n%3=1 := by omega
  have upper : n ≤ ((3*n.primeFactors.card+2)*2^n.primeFactors.card)^(9^n.primeFactors.card) := by
    apply effective (p:=1) (by omega) (Or.inl rfl) labels
    simpa using hit
  obtain ⟨count,low⟩ := lowerLimits n hn labels hit
  have exps := permitted n hn labels hit
  have test := (modularTest n hn three labels).mpr hit
  have digit := nextDigit n hn labels hit
  let w := (n.primeFactors.filter fun q => n.factorization q%6=5).card
  dsimp only at digit
  by_cases parity : w%2=0
  · rw [if_pos parity] at digit
    exact h1 _ n count rfl low upper three labels exps parity digit test
  · rw [if_neg parity] at digit
    exact h2 _ n count rfl low upper three labels exps (show w%2=1 by omega) digit test

end OMA.R_oeis_a123365_R1_H1_R2
