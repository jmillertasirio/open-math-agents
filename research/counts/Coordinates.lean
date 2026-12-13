import Local

/-! Three residues give a point just outside a given ellipsoid. -/
namespace Peaks
open SunRatio

variable {Q M : ℕ} [NeZero Q] [NeZero M]

def joint (h : Q.Coprime M) (r : ZMod Q) (v : ZMod M) : ℕ :=
  ((ZMod.chineseRemainder h).symm (r,v)).val

theorem joint_lt (h : Q.Coprime M) (r : ZMod Q) (v : ZMod M) : joint h r v < Q*M :=
  ZMod.val_lt _

theorem cast_pair (h : Q.Coprime M) (r : ZMod Q) (v : ZMod M) (i : ℕ) :
    let t := Q*M*i + joint h r v
    ((t:ZMod Q),(t:ZMod M))=(r,v) := by
  let e := ZMod.chineseRemainder h
  have f : Q*M*i+joint h r v ≡ joint h r v [MOD Q*M] := Nat.mul_add_mod _ _ _
  have z := congrArg e ((ZMod.natCast_eq_natCast_iff _ _ _).mpr f)
  rw [map_natCast] at z
  unfold joint at z
  rw [ZMod.natCast_zmod_val] at z
  exact z.trans (e.apply_symm_apply _)

def yz (y z : ℕ) := value (0,y,z)

theorem yz_bound {y z s : ℕ} (a : y<s) (b : z<s) : yz y z < (2*s)^2 := by
  have f := clear_value 0 y z
  unfold yz
  nlinarith [Nat.pow_lt_pow_left a (by decide : (2:ℕ)≠0),Nat.pow_lt_pow_left b (by decide : (2:ℕ)≠0)]

def next (X d W r : ℕ) := W*((X-d).sqrt/W+1)+r

theorem near {X d W r : ℕ} (hW : 0<W) (r0 : r<W) (hd : d≤X) (l : W≤X.sqrt) :
    X < (next X d W r)^2+d ∧ (next X d W r)^2+d < X+8*W*X.sqrt := by
  let s := (X-d).sqrt
  have below : s < next X d W r := by
    have e := Nat.lt_div_mul_add (a:=s) hW
    change s < W*(s/W+1)+r
    rw [mul_add,mul_comm W (s/W),mul_one]
    omega
  have above : next X d W r < s+2*W := by
    have e := Nat.mul_div_le s W
    change W*(s/W+1)+r<s+2*W
    rw [mul_add,mul_one]
    omega
  constructor
  · have e : X-d<(s+1)*(s+1) := Nat.lt_succ_sqrt _
    have g := Nat.pow_le_pow_left below 2
    rw [Nat.succ_eq_add_one, pow_two (s+1)] at g
    omega
  have e : s*s≤X-d := Nat.sqrt_le _
  have f := Nat.pow_lt_pow_left above (by decide : (2:ℕ)≠0)
  have g : s≤X.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
  have h : s*s+d≤X := by omega
  nlinarith only [h,f,Nat.mul_le_mul_left W g,Nat.mul_le_mul_left W l]

def point (h : Q.Coprime M) (r : Triple (ZMod Q)) (X : ℕ) (v : Triple (ZMod M)) (i j : ℕ) :
    Triple ℕ :=
  let y := Q*M*i+joint h r.2.1 v.2.1
  let z := Q*M*j+joint h r.2.2 v.2.2
  (next X (yz y z) (Q*M) (joint h r.1 v.1),y,z)

def cast3 (q : ℕ) (t : Triple ℕ) : Triple (ZMod q) := (t.1,t.2.1,t.2.2)

theorem coordinates (h : Q.Coprime M) (r : Triple (ZMod Q)) (X : ℕ)
    (v : Triple (ZMod M)) (i j : ℕ) :
    cast3 Q (point h r X v i j)=r ∧ cast3 M (point h r X v i j)=v := by
  let y := Q*M*i+joint h r.2.1 v.2.1
  let z := Q*M*j+joint h r.2.2 v.2.2
  let a := (X-yz y z).sqrt/(Q*M)+1
  have g := Prod.mk.inj (cast_pair h r.1 v.1 a)
  have f := Prod.mk.inj (cast_pair h r.2.1 v.2.1 i)
  have e := Prod.mk.inj (cast_pair h r.2.2 v.2.2 j)
  exact ⟨Prod.ext g.1 (Prod.ext f.1 e.1),Prod.ext g.2 (Prod.ext f.2 e.2)⟩

theorem point_injective {h : Q.Coprime M} {r : Triple (ZMod Q)} {X : ℕ}
    {v w : Triple (ZMod M)} {i j a b : ℕ} (e : point h r X v i j=point h r X w a b) :
    v=w ∧ i=a ∧ j=b := by
  have z := (coordinates h r X v i j).2
  rw [e,(coordinates h r X w a b).2] at z
  subst w
  have t := congrArg Prod.snd e
  simp only [point,Prod.mk.injEq,add_left_inj] at t
  have pm : 0<Q*M := Nat.pos_of_ne_zero (NeZero.ne _)
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pm t.1,Nat.eq_of_mul_eq_mul_left pm t.2⟩

theorem point_bound (h : Q.Coprime M) (r : Triple (ZMod Q)) (X : ℕ) (v : Triple (ZMod M))
    {i j k : ℕ} (hi : i<k) (hj : j<k) (size : 2*(Q*M*k)≤X.sqrt) :
    X<value (point h r X v i j) ∧ value (point h r X v i j)<X+8*(Q*M)*X.sqrt := by
  let y := Q*M*i+joint h r.2.1 v.2.1
  let z := Q*M*j+joint h r.2.2 v.2.2
  have a : y<Q*M*k := by
    have z1 := Nat.mul_le_mul_left (Q*M) hi
    rw [Nat.mul_succ] at z1
    exact lt_of_lt_of_le (Nat.add_lt_add_left (joint_lt h _ _) _) z1
  have b : z<Q*M*k := by
    have z2 := Nat.mul_le_mul_left (Q*M) hj
    rw [Nat.mul_succ] at z2
    exact lt_of_lt_of_le (Nat.add_lt_add_left (joint_lt h _ _) _) z2
  have u : yz y z ≤ X := (yz_bound a b).le.trans (by
    rw [pow_two]
    exact Nat.le_sqrt.mp size)
  have l : Q*M≤X.sqrt := by
    have g := Nat.mul_le_mul_left (Q*M) (show 1≤k by omega)
    rw [mul_one] at g
    omega
  have f := near (Nat.pos_of_ne_zero (NeZero.ne _)) (joint_lt h r.1 v.1) u l
  have e : value (point h r X v i j) = (next X (yz y z) (Q*M) (joint h r.1 v.1))^2+yz y z := by
    change value (next X (yz y z) (Q*M) (joint h r.1 v.1),y,z) = _
    simp [yz,value,add_assoc]
  rw [e]
  exact f

end Peaks
