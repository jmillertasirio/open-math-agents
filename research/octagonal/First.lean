import Secant
import Packed

/-! A certificate by pairs of parameters. -/

namespace Oct.Shift.Lattice

structure Refusal where
  A : M
  c : V

structure Sheet where
  keep : List ℕ
  refusal : ℕ → Refusal
  pair : ℕ → ℕ → ℕ × ℕ

def multiple (p : ℤ) (a v : V) (c : ℤ) := (a.sub (v.scale c)).vanish p

def closed (p : ℤ) (H : M) (k i : ℕ) (r : Refusal) : Bool :=
  let l := linear H i
  good r.A p &&
    (decide (r.A.v.y%2=0) || decide ((r.A.ev (lo k)).x%3=0)) &&
    multiple p r.A.u l r.c.x && multiple p r.A.v l r.c.y && multiple p r.A.w l r.c.z

def classify (p : ℕ) (H : M) (k : ℕ) (S : Sheet) :=
  (List.range (p+1)).all fun i => S.keep.contains i || closed p H k i (S.refusal i)

theorem multiple_dot {p c : ℤ} {x a v : V} (m : multiple p a v c=true)
    (h : p∣v.dot x) : p∣a.dot x := by
  have t := vanish_iff.mp m
  have s := dot_of_dvd x t.1 t.2.1 t.2.2
  rw [show x.dot (a.sub (v.scale c))=a.dot x-c*(v.dot x) by
    simp only [V.dot,V.sub,V.scale];ring] at s
  exact (dvd_sub_left (dvd_mul_of_dvd_right h _)).mp s

theorem kept {p d k i : ℕ} {H : M} {x : V} {S : Sheet}
    (b : Bad d p) (r : Ready d x) (lo' : Ray 3 x (lo k))
    (ok : classify p H k S=true) (hi : i≤p) (v : (p:ℤ)∣(linear H i).dot x) :
    i ∈ S.keep := by
  have a := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,List.contains_iff_mem] at a
  rcases a with a|a
  · exact a
  simp only [closed,Bool.and_eq_true,Bool.or_eq_true_iff,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨g,e⟩,u⟩,t⟩,w⟩ := a
  have odd : (p:ℤ)%2=1 := by have := b.odd;omega
  obtain ⟨eq,y,yr,f⟩ := send b r odd g
    ⟨multiple_dot u v,multiple_dot t v,multiple_dot w v⟩
  rcases e with h|h
  · omega
  have cp : IsCoprime (p:ℤ) 3 := (b.cp3 (firstLevel b.prime)).symm
  obtain ⟨j,c,z,q⟩ := lo'
  have h' : 3∣((S.refusal i).A.ev (lo k)).x := Int.dvd_iff_emod_eq_zero.mpr h
  rw [q,right_add,right_scale,right_scale,f] at h'
  change 3 ∣ y.x*p*j+((S.refusal i).A.ev z).x*3 at h'
  exact (yr.unit (cp.symm.dvd_of_dvd_mul_right (c.symm.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_left _ _)).mp h')))).elim

def spot (p : ℕ) (H : M) (k i j : ℕ) (S : Sheet) : Site :=
  let a := (linear H i).cross (linear H j)
  ⟨k,(a.scale (S.pair i j).1).red p⟩

def checkAt (p : ℕ) (H : M) (k : ℕ) (sk : Stage) (S : Sheet) (i : ℕ) : Bool :=
  S.keep.all (fun j => if i<j then offer p p sk (spot p H k i j S) (S.pair i j).2 else true)

def ReadySheet (p : ℕ) (H : M) (k : ℕ) (sk : Stage) (S : Sheet) :=
  classify p H k S=true ∧ S.keep.all (checkAt p H k sk S)=true

theorem use_sheet {d p k : ℕ} {x : V} {H : M} {S : Sheet} {sk : Stage}
    (b : Bad d p) (r : Ready d x) (z : Ray 3 x (lo k))
    (eq : coefficients p H=true) (t : ReadySheet p H k sk S) :
    ∃ c : Site, c.atPoint p x ∧ ∃ data, offer p p sk c data=true := by
  suffices aux : ∀ {i j : ℕ}, i≤p → j≤p → i<j →
      (p:ℤ) ∣ (linear H i).dot x → (p:ℤ) ∣ (linear H j).dot x →
      ∃ c : Site, c.atPoint p x ∧ ∃ data, offer p p sk c data=true by
    obtain ⟨i,j,a,e,f,g,h⟩ := secant b r eq
    rcases lt_or_gt_of_ne f with u|u
    · exact aux a e u g h
    exact aux e a u h g
  intro i j a e u g h
  have i' := kept b r z t.1 a g
  have j' := kept b r z t.1 e h
  have f := List.all_eq_true.mp (List.all_eq_true.mp t.2 i i') j j'
  rw [if_pos u] at f
  refine ⟨spot p H k i j S,⟨z,?_⟩,_,f⟩
  simp only [offer,Bool.and_eq_true] at f
  exact from_cross (firstLevel b.prime) (not_zero b r) f.1.2 (reduced _ (two_rows g h))

theorem secant_cover {d p : ℕ} {H : M} {S T U : Sheet} {sk : Stage}
    (b : Bad d p) (eq : coefficients p H=true)
    (r : ReadySheet p H 0 sk S) (s : ReadySheet p H 1 sk T) (t : ReadySheet p H 2 sk U) :
    Cover d p sk.T := by
  apply winners b (firstLevel b.prime)
  intro x h
  obtain ⟨i,e,k⟩ := low_correct b h
  interval_cases i
  · exact use_sheet b h k eq r
  · exact use_sheet b h k eq s
  · exact use_sheet b h k eq t

def readSheet (p : ℕ) (moves : ℕ → M) (keep : List ℕ)
    (blocks data : ℕ → ℕ) : Sheet :=
  ⟨keep,fun i =>
    let u := blocks i
    ⟨moves (u%(p+1)),⟨(u/(p+1)%p:ℕ),(u/(p+1)/p%p:ℕ),(u/(p+1)/p/p%p:ℕ)⟩⟩,
    fun i j => let v := data (i*(p+1)+j)
               (v%p,v/p)⟩

end Oct.Shift.Lattice
