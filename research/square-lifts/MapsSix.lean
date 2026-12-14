import ScaleSix

/-!
# Restoring square divisors for two heptagonal terms

The input is already oriented after scaling by p. Each certificate
uses integral matrices of multiplier p². The tests modulo 5 and 4 on
their rows retain the three orientations on the new triple.
-/

namespace Lifts.Six

def pair (v w : V) := v.x*w.x+v.y*w.y+5*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring


def scales (A : M) (p : ℤ) : Bool :=
  decide (Q A.c₁=p^2) && decide (Q A.c₂=p^2) && decide (Q A.c₃=5*p^2) &&
    decide (pair A.c₁ A.c₂=0) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {p : ℤ} (e : scales A p=true) (t : V) :
    Q (A.ev t)=Q (t.scale p) := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,Qscale,Q]
  ring

def tag (k : ℕ) : V :=
  ⟨1+2*↑(k%2 : ℕ),1+2*↑(k/2 : ℕ),1⟩

def At (p : ℕ) (t : V) (k : ℕ) : Prop :=
  t.x*p%4=(tag k).x ∧ t.y*p%4=(tag k).y

theorem locate {p n : ℕ} {t : V} (h : Seed n p t) : ∃ k ∈ List.range 4, At p t k := by
  have a : t.x*p%10=3 := h.first
  have b : t.y*p%10=3 := h.second
  rcases (show t.x*p%4=1 ∨ t.x*p%4=3 by omega) with f|f <;>
    rcases (show t.y*p%4=1 ∨ t.y*p%4=3 by omega) with g|g
  · exact ⟨0,by decide,f,g⟩
  · exact ⟨2,by decide,f,g⟩
  · exact ⟨1,by decide,f,g⟩
  · exact ⟨3,by decide,f,g⟩

def correct5 (v : V) (p : ℤ) : Bool :=
  decide ((v.x+v.y-p)%5=0) && decide (v.z%5=0)

def legal (p k : ℕ) (A : M) : Bool :=
  scales A p && decide ((p:ℤ)%5≠0) && decide ((p:ℤ)%2=1) &&
    correct5 A.u p && correct5 A.v p && decide ((A.w.dot (tag k)-p)%4=0)

theorem row5 {p n : ℕ} {t u : V} (s : Seed n p t) (nz : (p:ℤ)%5≠0)
    (h : correct5 u p=true) (o : u.dot t%10=3 ∨ u.dot t%10=7) : u.dot t%10=3 := by
  simp only [correct5,Bool.and_eq_true,decide_eq_true_eq] at h
  have x : (t.scale p).x%10=3 := s.first
  have y : (t.scale p).y%10=3 := s.second
  have a : 5 ∣ (u.dot t-3)*p := by
    rw [show (u.dot t-3)*p = u.x*((t.scale p).x-3)+u.y*((t.scale p).y-3)+
      u.z*(t.scale p).z+(u.x+u.y-p)*3 by simp only [V.dot,V.scale];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_left (by omega) _)
  have pr : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases pr.dvd_or_dvd a with g|g <;> omega

theorem row4 {p k n : ℕ} {t u : V} (s : Seed n p t) (atCell : At p t k)
    (odd : (p:ℤ)%2=1) (h : (u.dot (tag k)-p)%4=0) : u.dot t%4=1 := by
  have z : t.z*p%4=1 := s.last
  have x := atCell.1
  have y := atCell.2
  have a : 4 ∣ (u.dot t-1)*p := by
    rw [show (u.dot t-1)*p = u.x*(t.x*p-(tag k).x)+u.y*(t.y*p-(tag k).y)+
      u.z*(t.z*p-1)+(u.dot (tag k)-p) by simp only [V.dot,tag];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_right (by omega) _))
      (Int.dvd_iff_emod_eq_zero.mpr h)
  have pr : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have cp : IsCoprime 4 (p:ℤ) := by
    rw [show (4:ℤ)=2^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ (p:ℤ))).pow_left
  have := cp.dvd_of_dvd_mul_right a
  omega

theorem apply_map {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (e : legal p k A=true) : Point n (A.ev t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨g,nz⟩,odd⟩,u⟩,v⟩,w⟩
  have r := (scales_norm g t).trans s.norm
  obtain ⟨x,y,_⟩ := residues r
  exact ⟨r,row5 s nz u x,row5 s nz v y,row4 s a odd w⟩

def clause (A : M) (side : ℕ) : M := ⟨V.zero,if side=0 then A.u else A.v,A.w⟩

theorem inequality {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (fail : ¬Goal n) (e : legal p k A=true) (side : ℕ) : PairAt t (clause A side) := by
  have h : 1<(A.ev t).z ∨ 3<(A.ev t).x ∧ 3<(A.ev t).y := by
    by_contra! h
    exact fail ⟨_,apply_map s a e,h.1,by omega⟩
  simp only [M.ev] at h
  unfold PairAt
  simp only [clause]
  split <;> omega

end Lifts.Six
