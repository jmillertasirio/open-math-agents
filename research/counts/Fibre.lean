import Coordinates

/-! Relating integer fibres to OEIS counts and the size of a short interval. -/
namespace Peaks

open SunRatio Finset

theorem agrees (n : ℕ) : SunRatio.count n = OeisA160324.a n := by
  let m := n.sqrt+2
  let A := range m ×ˢ (range m ×ˢ range m)
  have mem {t : Triple ℕ} (h : value t=n) : t∈A := by
    apply OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.Counts.member (n:=n)
    · change t.1^2+OeisA160324.pentagonal t.2.1+OeisA160324.hexagonal t.2.2=n
      simpa only [value,triangle_formula,add_assoc,OeisA160324.pentagonal,
        OeisA160324.hexagonal,OeisA160324.polygonalNumber] using h
    dsimp [m]
    nlinarith [Nat.lt_succ_sqrt n]
  let F := A.filter (fun t => value t=n)
  have eq : F.card=SunRatio.count n := by
    let e : F ≃ Reps n := {
      toFun := fun t => ⟨t.val,(mem_filter.mp t.property).2⟩
      invFun := fun t => ⟨t.val,mem_filter.mpr ⟨mem t.property,t.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    simpa [count] using Nat.card_congr e
  have g := Finset.sum_boole (R:=ℕ) (fun t => value t=n) A
  simp only [Nat.cast_id] at g
  rw [←eq,show F.card = _ from g.symm]
  simp only [A,m,sum_product,value,triangle_formula,add_assoc,OeisA160324.a,
    OeisA160324.pentagonal,OeisA160324.hexagonal,OeisA160324.polygonalNumber]

theorem cast_value3 (Q : ℕ) (t : Triple ℕ) :
    poly (cast3 Q t)=↑(4*value t+1:ℕ) := cast_value Q t.1 t.2.1 t.2.2

variable {q M : ℕ} [NeZero q] [NeZero M]

theorem in_class (h : (4*q).Coprime M) {r : Triple (ZMod (4*q))} {b : ℕ}
    (g : poly r=↑(4*b+1 : ℕ)) (X : ℕ) (v : Zeros (ZMod M)) (i j : ℕ) :
    value (point h r X v.val i j) ≡ b [MOD q] ∧ M ∣ 4*value (point h r X v.val i j)+1 := by
  have f := coordinates h r X v.val i j
  constructor
  · apply Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ)≠0)
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rw [←ZMod.natCast_eq_natCast_iff,←cast_value3,f.1,g]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [←cast_value3,f.2]
  exact v.property

/-- A value is determined by its offset in units of M. -/
def bucket (M X n : ℕ) := 4*(n-X)/M

theorem unique {X m n : ℕ} (sm : X < m) (sn : X<n) (u : M∣4*m+1) (v : M∣4*n+1)
    (e : bucket M X m=bucket M X n) : m=n := by
  wlog h : m≤n generalizing m n
  · exact (this sn sm v u e.symm (by omega)).symm
  have d := Nat.dvd_sub v u
  rw [show 4*n+1-(4*m+1)=4*(n-m) by omega] at d
  obtain ⟨k,hk⟩ := d
  have f : 4*(n-X)=4*(m-X)+M*k := by omega
  rw [bucket,bucket,f,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne M))] at e
  rw [show k=0 by omega,mul_zero] at hk
  omega

theorem scale {W t : ℕ} (hW : 0<W) (ht : 2*W≤t) :
    2*(W*(t/(2*W)))≤t ∧ t≤4*W*(t/(2*W)) ∧ 0<t/(2*W) := by
  let k := t/(2*W)
  have g := Nat.lt_div_mul_add (a:=t) (show 0<2*W by omega)
  rw [mul_comm (t/(2*W))] at g
  have f := Nat.mul_div_le t (2*W)
  have e : 1≤k := (Nat.le_div_iff_mul_le (by omega : 0<2*W)).mpr (by omega)
  have l := Nat.mul_le_mul_left W e
  rw [mul_one] at l
  change 2*(W*k)≤t ∧ t≤4*W*k ∧ 0<k
  change t<2*W*k+2*W at g
  change 2*W*k≤t at f
  rw [mul_assoc] at g f
  rw [mul_assoc 4]
  omega

theorem enough {Q M t k c d : ℕ}
    (large : 512*Q^3*c*M^2<d) (k0 : 0<k) (g : t≤4*(Q*M)*k) :
    32*Q*t*(c*t) < d*(k*k) := by
  calc
    32*Q*t*(c*t) = (32*Q*c)*t^2 := by ring
    _ ≤ (32*Q*c)*(4*(Q*M)*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)
    _ = 512*Q^3*c*M^2*(k*k) := by ring
    _ < d*(k*k) := Nat.mul_lt_mul_of_pos_right large (by positivity)

end Peaks
