import Catalog

/-!
# The four directions at a ramified 3

Assume that 3 divides the norm exactly once. The four possible
projective directions are (1,0,±1), (0,1,±1). The last coordinate
in a tag is stored as 1 or 2. A matrix with denominator 3 times a
unit acts on this data without branching, even when its numerator
is singular modulo 3. Test it on the generator of a line and on
three times the standard basis.
-/

namespace Coupled.Ram

def Once (n : ℕ) : Prop := 3 ∣ m n ∧ ¬9 ∣ m n

def key (k : ℕ) : V :=
  ⟨if k/8=0 then 1 else 0,if k/8=0 then 0 else 1,1+↑(k/4%2 : ℕ)⟩

def Along (d : ℤ) (k : ℕ) (v : V) : Prop :=
  ∃ (a : ℤ) (u : V), v = (((key k).scale a).add (u.scale 3)).scale d

theorem recognize {k : ℕ} {v : V} {d a : ℤ}
    (h : (v.sub ((key k).scale (d*a))).divides (3*d)) : Along d k v := by
  obtain ⟨u,hu⟩ := h.out
  refine ⟨a,u,?_⟩
  have e : v = (v.sub ((key k).scale (d*a))).add ((key k).scale (d*a)) := by
    apply V.ext <;> simp only [V.sub,V.add] <;> ring
  rw [e,hu]
  apply V.ext <;> simp only [V.add,V.scale] <;> ring

theorem cover {n : ℕ} (once : Once n) {t : V} (p : Point n t) (i : ℕ) (hi : i<4) :
    ∃ k < 16, k%4=i ∧ Along 1 k t := by
  have h : (t.x%3)*(t.x%3)+(t.y%3)*(t.y%3)+5*(t.z%3)*(t.z%3) ≡ 0 [ZMOD 3] := by
    have eq (u : ℤ) : u%3 ≡ u [ZMOD 3] := Int.emod_emod _ _
    have u := (((eq t.x).mul (eq t.x)).add ((eq t.y).mul (eq t.y))).add (((eq t.z).mul_left 5).mul (eq t.z))
    apply Int.ModEq.trans (show _ ≡ Q t [ZMOD 3] from u)
    rw [p.norm]
    exact Int.modEq_zero_iff_dvd.mpr once.1
  have table : ∀ i : Fin 4, ∀ x y z : Fin 3,
      (x.val*x.val+y.val*y.val+5*z.val*z.val)%3=0 →
      ∃ k : Fin 16, k.val%4=i.val ∧ ∃ a : Fin 3,
        ((V.mk x.val y.val z.val).sub ((key k.val).scale a.val)).vanish 3=true := by decide +kernel
  let X : Fin 3 := ⟨(t.x%3).toNat,by omega⟩
  let Y : Fin 3 := ⟨(t.y%3).toNat,by omega⟩
  let Z : Fin 3 := ⟨(t.z%3).toNat,by omega⟩
  have x : (X.val:ℤ) = t.x%3 := by unfold X; dsimp; omega
  have y : (Y.val:ℤ) = t.y%3 := by unfold Y; dsimp; omega
  have z : (Z.val:ℤ) = t.z%3 := by unfold Z; dsimp; omega
  have h' : (X.val*X.val+Y.val*Y.val+5*Z.val*Z.val)%3=0 := by
    unfold Int.ModEq at h
    rw [← x,← y,← z] at h
    norm_num at h
    apply Nat.mod_eq_zero_of_dvd
    exact_mod_cast h
  obtain ⟨k,b,a,f⟩ := table ⟨i,hi⟩ X Y Z h'
  refine ⟨k.val,k.isLt,b,recognize (a:=a.val) ?_⟩
  rw [vanish_iff] at f
  simp only [V.divides,V.sub,V.scale,x,y,z,mul_one,one_mul] at f ⊢
  omega

def fits (d : ℤ) (k : ℕ) (t : V) : Bool :=
  let a := (if k/8=0 then t.x else t.y)/d
  (t.sub ((key k).scale (d*a))).vanish (3*d)

theorem fits_at {d : ℤ} {k : ℕ} {t : V} (f : fits d k t=true) : Along d k t :=
  recognize (vanish_iff.mp f)

def mapOK (d : ℤ) (k j : ℕ) (A : M) : Bool :=
  fits d j (A.ev (key k)) && fits d j (A.c₁.scale 3) &&
  fits d j (A.c₂.scale 3) && fits d j (A.c₃.scale 3)

theorem mapped {d : ℤ} {k j : ℕ} {A : M} {t : V}
    (h : Along 1 k t) (f : mapOK d k j A=true) : Along d j (A.ev t) := by
  simp only [mapOK,Bool.and_eq_true] at f
  obtain ⟨a,u,rfl⟩ := h
  obtain ⟨b,v,hb⟩ := fits_at f.1.1.1
  obtain ⟨x,r,hx⟩ := fits_at f.1.1.2
  obtain ⟨y,s,hy⟩ := fits_at f.1.2
  obtain ⟨z,w,hz⟩ := fits_at f.2
  refine ⟨a*b+u.x*x+u.y*y+u.z*z, (((v.scale a).add (r.scale u.x)).add (s.scale u.y)).add (w.scale u.z),?_⟩
  have eq (t : V) : A.ev (((t.scale a).add (u.scale 3)).scale 1) =
      ((((A.ev t).scale a).add ((A.c₁.scale 3).scale u.x)).add
        ((A.c₂.scale 3).scale u.y)).add ((A.c₃.scale 3).scale u.z) := by
    apply V.ext <;> simp only [V.add,V.scale,M.ev,M.c₁,M.c₂,M.c₃,V.dot] <;> ring
  rw [eq,hb,hx,hy,hz]
  apply V.ext <;> simp only [V.add,V.scale] <;> ring

theorem Along.divides {d : ℤ} {k : ℕ} {t : V} (h : Along d k t) : t.divides d := by
  obtain ⟨_,_,rfl⟩ := h
  exact div_scale _ _

theorem Along.cancel {d r : ℤ} {k : ℕ} {y : V} (nz : d ≠ 0) (co : IsCoprime r 3)
    (h : Along d k (y.scale (d*r))) : Along 1 k y := by
  obtain ⟨a,u,f⟩ := h
  have w : y.scale r=((key k).scale a).add (u.scale 3) := by
    apply V.ext <;> apply mul_right_cancel₀ nz
    · simpa only [V.scale, mul_assoc,mul_comm r d] using congrArg V.x f
    · simpa only [V.scale, mul_assoc,mul_comm r d] using congrArg V.y f
    · simpa only [V.scale, mul_assoc,mul_comm r d] using congrArg V.z f
  obtain ⟨p,q,e⟩ := co
  refine ⟨p*a,(u.scale p).add (y.scale q),?_⟩
  have g : y = ((y.scale r).scale p).add (y.scale (3*q)) := by
    apply V.ext <;> simp only [V.scale,V.add]
    · linear_combination -y.x*e
    · linear_combination -y.y*e
    · linear_combination -y.z*e
  conv => lhs; rw [g,w]
  apply V.ext <;> simp only [V.scale,V.add] <;> ring

end Coupled.Ram
