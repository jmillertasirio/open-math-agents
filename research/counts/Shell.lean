import Fibre

/-!
# Large representation counts in every sufficiently late short interval

The progression is arbitrary and the factor multiplying the square root
can be as large as desired. The interval constant and threshold depend
only on the modulus and the requested factor.
-/
namespace Peaks

open SunRatio

variable {q M : ℕ} [NeZero q] [NeZero M]

theorem collect {X k c b : ℕ} (cop : (4*q).Coprime M)
    (multi : 512*(4*q)^3*c*M^2<Nat.card (Zeros (ZMod M))) (k0 : 0<k)
    (lo : 2*(4*q*M*k)≤X.sqrt) (hi : X.sqrt≤4*(4*q*M)*k) :
    ∃ n, X<n ∧ n<X+8*(4*q*M)*X.sqrt ∧ n ≡ b [MOD q] ∧ c*X.sqrt<OeisA160324.a n := by
  classical
  obtain ⟨r,hr⟩ := seed b q
  let A := Zeros (ZMod M) × Fin k × Fin k
  let : Fintype (Zeros (ZMod M)) := Fintype.ofFinite _
  let t : A → Triple ℕ := fun u => point cop r X u.1.val u.2.1.val u.2.2.val
  let z := fun u => value (t u)
  have pairs (u : A) : z u ≡ b [MOD q] ∧ M ∣ 4*z u+1 :=
    in_class cop hr X u.1 u.2.1 u.2.2
  have inside (u : A) : X<z u ∧ z u<X+8*(4*q*M)*X.sqrt :=
    point_bound cop r X u.1.val u.2.1.isLt u.2.2.isLt lo
  have word (u : A) : bucket M X (z u) < 32*(4*q)*X.sqrt := by
    rw [bucket,Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne M))]
    rw [show 32*(4*q)*X.sqrt*M=4*(8*(4*q*M)*X.sqrt) by ring]
    have g := inside u
    omega
  let key (u : A) : Fin (32*(4*q)*X.sqrt) := ⟨_,word u⟩
  have size : Fintype.card (Fin (32*(4*q)*X.sqrt)) * (c*X.sqrt) < Fintype.card A := by
    simp only [A,Fintype.card_prod,Fintype.card_fin,←Nat.card_eq_fintype_card (α:=Zeros (ZMod M))]
    exact enough multi k0 hi
  obtain ⟨d,hd⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card key size
  let F := {u : A // key u = d}
  have wide : c*X.sqrt < Nat.card F := by
    simpa only [F,Nat.card_eq_fintype_card,Fintype.card_subtype] using hd
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp (Nat.zero_lt_of_lt wide)).1
  let n := z w.val
  have same (v : F) : z v.val = n :=
    unique (inside v.val).1 (inside w.val).1 (pairs v.val).2 (pairs w.val).2
      (congrArg Fin.val (v.property.trans w.property.symm))
  let into : F → Reps n := fun v => ⟨t v.val,same v⟩
  have inj : Function.Injective into := by
    intro u v h
    have e : t u.val=t v.val := congrArg Subtype.val h
    have g := point_injective e
    exact Subtype.ext (Prod.ext (Subtype.ext g.1) (Prod.ext (Fin.ext g.2.1) (Fin.ext g.2.2)))
  refine ⟨n,(inside w.val).1,(inside w.val).2,(pairs w.val).1,?_⟩
  rw [←agrees]
  exact wide.trans_le (Nat.card_le_card_of_injective into inj)

theorem size_near {n X w : ℕ} (h : n<X+8*w*X.sqrt) (hw : 0<w) (s : 2*w≤X.sqrt) :
    n.sqrt ≤ 3*X.sqrt := by
  have a := Nat.lt_succ_sqrt X
  rw [Nat.succ_eq_add_one] at a
  have t : 2≤X.sqrt := by omega
  have g : n<(3*X.sqrt)^2 := by
    nlinarith [Nat.mul_le_mul_right X.sqrt s,Nat.pow_le_pow_left t 2]
  by_contra! l
  have f := Nat.pow_le_pow_left l.le 2
  have u := Nat.sqrt_le n
  nlinarith

/-- For any q and c there is one interval constant for all q residue classes. -/
theorem short_intervals (q c : ℕ) (hq : 0<q) :
    ∃ D : ℕ, 0<D ∧ ∀ b X : ℕ, D^2 ≤ X →
      ∃ n, X<n ∧ n<X+D*X.sqrt ∧ n ≡ b [MOD q] ∧ c*n.sqrt<OeisA160324.a n := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨M,hM,g,h⟩ := dense_away (4*q) (512*(4*q)^3*(c*3)) (by omega)
  let : NeZero M := ⟨hM.ne'⟩
  let w := 4*q*M
  have hw : 0<w := by dsimp [w];positivity
  refine ⟨8*w,by omega,?_⟩
  intro b X large
  have l : 8*w≤X.sqrt := Nat.le_sqrt.mpr (by rw [←pow_two];exact large)
  obtain ⟨f,e,k⟩ := scale hw (t:=X.sqrt) (by omega)
  obtain ⟨n,r,s,t,u⟩ := collect (b:=b) (X:=X) g h k f e
  have x := size_near s hw (by change 2*w≤X.sqrt;omega)
  refine ⟨n,r,s,t,lt_of_le_of_lt ?_ u⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c x

end Peaks
