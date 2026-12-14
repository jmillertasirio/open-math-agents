import Vectors

/-!
# Short signed representatives modulo 120

These lemmas apply to either of the weighted forms.
-/

namespace Nona

def Signed (x y : ℤ) := x = y ∨ x = -y

theorem Signed.dvd {x y d : ℤ} (h : Signed x y) (e : d ∣ x) : d ∣ y := by
  rcases h with h|h <;> simpa [h] using e

theorem Signed.sq {x y : ℤ} (h : Signed x y) : x^2 = y^2 := by
  rcases h with h|h <;> simp [h]

theorem tiny (x : ℤ) : ∃ y : ℤ, ∃ i : ℕ,
    Signed y x ∧ i ≤ 60 ∧ y ≡ i [ZMOD 120] := by
  by_cases h : x%120 ≤ 60
  · exact ⟨x, (x%120).toNat, Or.inl rfl, by omega, by unfold Int.ModEq; omega⟩
  · exact ⟨-x, (-x%120).toNat, Or.inr rfl, by omega, by unfold Int.ModEq; omega⟩

structure Short (t u : V) (i j k : ℕ) : Prop where
  sx : Signed u.x t.x
  sy : Signed u.y t.y
  sz : Signed u.z t.z
  li : i ≤ 60
  lj : j ≤ 60
  lk : k ≤ 60
  ci : u.x ≡ i [ZMOD 120]
  cj : u.y ≡ j [ZMOD 120]
  ck : u.z ≡ k [ZMOD 120]

theorem shorten (t : V) : ∃ u i j k, Short t u i j k := by
  obtain ⟨x,i,a,b,c⟩ := tiny t.x
  obtain ⟨y,j,d,e,f⟩ := tiny t.y
  obtain ⟨z,k,g,h,l⟩ := tiny t.z
  exact ⟨⟨x,y,z⟩,i,j,k,a,d,g,b,e,h,c,f,l⟩

variable {t u : V} {i j k : ℕ}

theorem Short.prim (h : Short t u i j k) (p : Indep t) : Indep u :=
  fun d a b c => p d (h.sx.dvd a) (h.sy.dvd b) (h.sz.dvd c)

theorem Short.eq (h : Short t u i j k) (w : V) : eval w u = eval w t := by
  simp only [eval,h.sx.sq,h.sy.sq,h.sz.sq]

theorem Short.norm (h : Short t u i j k) (w : V) :
    eval w u ≡ eval w ⟨i,j,k⟩ [ZMOD 120] :=
  (((h.ci.pow 2).mul_left w.x).add ((h.cj.pow 2).mul_left w.y)).add ((h.ck.pow 2).mul_left w.z)

theorem Short.dot (h : Short t u i j k) (r : V) :
    r.dot u ≡ r.dot ⟨i,j,k⟩ [ZMOD 120] :=
  ((h.ci.mul_left r.x).add (h.cj.mul_left r.y)).add (h.ck.mul_left r.z)

theorem Short.natural {n : ℕ} {a b c : ℕ} (h : Short t u i j k)
    (norm : eval ⟨a,b,c⟩ t = 840*(n:ℤ)+599) :
    (a*i*i+b*j*j+c*k*k)%120 = 119 := by
  have e := h.norm ⟨a,b,c⟩
  rw [h.eq,norm] at e
  have f : eval ⟨a,b,c⟩ ⟨i,j,k⟩ = ((a*i*i+b*j*j+c*k*k:ℕ):ℤ) := by
    unfold eval
    push_cast
    ring
  rw [f] at e
  unfold Int.ModEq at e
  omega

theorem Short.out {A : M} (h : Short t u i j k)
    (fa : A.u.dot ⟨i,j,k⟩ % 120 = 0)
    (fb : A.v.dot ⟨i,j,k⟩ % 120 = 0)
    (fc : A.w.dot ⟨i,j,k⟩ % 120 = 0) :
    ∃ v, A.ev u = V.scale v 120 := by
  refine ⟨(A.ev u).quot 120,?_⟩
  have a := Eq.trans (h.dot A.u) fa
  have b := Eq.trans (h.dot A.v) fb
  have c := Eq.trans (h.dot A.w) fc
  apply V.ext <;> simp only [M.ev,V.scale,V.quot] <;> omega

end Nona
